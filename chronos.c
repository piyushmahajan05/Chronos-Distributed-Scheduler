#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <errno.h>
#include <pthread.h>
#include <sys/ipc.h>
#include <sys/shm.h>
#include <sys/msg.h>
#include <sys/types.h>
#include <limits.h>

#define MAX_TRUCKS 250
#define TRUCK_MAX_CAP 20
#define MAX_NEW_REQUESTS 50
#define MAX_TOTAL_PACKAGES 5000

typedef struct PackageRequest {
    int packageId;
    int pickup_x;
    int pickup_y;
    int dropoff_x;
    int dropoff_y;
    int arrival_turn;
    int expiry_turn;
} PackageRequest;

typedef struct MainSharedMemory {
    char authStrings[MAX_TRUCKS][TRUCK_MAX_CAP + 1];
    char truckMovementInstructions[MAX_TRUCKS];
    int pickUpCommands[MAX_TRUCKS];
    int dropOffCommands[MAX_TRUCKS];
    int truckPositions[MAX_TRUCKS][2];
    int truckPackageCount[MAX_TRUCKS];
    int truckTurnsInToll[MAX_TRUCKS];
    PackageRequest newPackageRequests[MAX_NEW_REQUESTS];
    int packageLocations[MAX_TOTAL_PACKAGES][2];
} MainSharedMemory;

typedef struct TurnChangeResponse {
    long mtype;
    int turnNumber;
    int newPackageRequestCount;
    int errorOccured;
    int finished;
} TurnChangeResponse;

typedef struct TurnReadyRequest {
    long mtype;
} TurnReadyRequest;

typedef struct SolverRequest {
    long mtype;
    int truckNumber;
    char authStringGuess[TRUCK_MAX_CAP + 1];
} SolverRequest;

typedef struct SolverResponse {
    long mtype;
    int guessIsCorrect;
} SolverResponse;

int N, D, S, T, B;
key_t shm_key, main_mq_key;
key_t solver_mq_keys[MAX_TRUCKS];

int shm_id, main_mq_id;
int solver_mq_ids[MAX_TRUCKS];
MainSharedMemory *mainShmPtr;

PackageRequest package_db[MAX_TOTAL_PACKAGES];
int package_status[MAX_TOTAL_PACKAGES];
int truck_target_pkg[MAX_TRUCKS];
int truck_state[MAX_TRUCKS];

typedef struct {
    int truck_id;
    int string_length;
    int solver_id;
} AuthJob;

AuthJob job_queue[MAX_TRUCKS];
int job_count = 0;
int jobs_done_count = 0;
char found_auth_strings[MAX_TRUCKS][TRUCK_MAX_CAP + 1];

pthread_t solver_threads[MAX_TRUCKS];
pthread_mutex_t job_mutex;
pthread_cond_t new_job_cond;
pthread_cond_t all_jobs_done_cond;
volatile int stop_workers = 0;

void die(const char *msg) {
    perror(msg);
    exit(EXIT_FAILURE);
}

int manhattan_dist(int x1, int y1, int x2, int y2) {
    return abs(x1 - x2) + abs(y1 - y2);
}

int recursive_guesser(int mq_id, SolverRequest *req, char *guess, int len, int k, SolverResponse *resp) {
    if (k == len) {
        guess[k] = '\0';
        strcpy(req->authStringGuess, guess);
        if (msgsnd(mq_id, req, sizeof(SolverRequest) - sizeof(long), 0) == -1) return 0;
        if (msgrcv(mq_id, resp, sizeof(SolverResponse) - sizeof(long), 4, 0) == -1) return 0;
        return resp->guessIsCorrect;
    }
    char moves[] = {'u', 'd', 'l', 'r'};
    for (int i = 0; i < 4; i++) {
        guess[k] = moves[i];
        if (recursive_guesser(mq_id, req, guess, len, k + 1, resp)) return 1;
    }
    return 0;
}

int find_auth_string(int solver_mq_id, int truck_id, int len, char *result_string) {
    SolverRequest req;
    SolverResponse resp;
    char guess[TRUCK_MAX_CAP + 1] = {0};
    req.mtype = 2;
    req.truckNumber = truck_id;
    if (msgsnd(solver_mq_id, &req, sizeof(SolverRequest) - sizeof(long), 0) == -1) return 0;
    req.mtype = 3;
    req.truckNumber = truck_id;
    if (recursive_guesser(solver_mq_id, &req, guess, len, 0, &resp)) {
        strcpy(result_string, guess);
        return 1;
    }
    return 0;
}

void *worker_thread(void *arg) {
    long solver_id = (long)arg;
    int my_mq_id = solver_mq_ids[solver_id];
    while (1) {
        pthread_mutex_lock(&job_mutex);
        while (job_count == 0 && !stop_workers) pthread_cond_wait(&new_job_cond, &job_mutex);
        if (stop_workers) {
            pthread_mutex_unlock(&job_mutex);
            break;
        }
        job_count--;
        AuthJob my_job = job_queue[job_count];
        pthread_mutex_unlock(&job_mutex);
        char result[TRUCK_MAX_CAP + 1] = {0};
        int found = find_auth_string(my_mq_id, my_job.truck_id, my_job.string_length, result);
        pthread_mutex_lock(&job_mutex);
        if (found) strcpy(found_auth_strings[my_job.truck_id], result);
        jobs_done_count++;
        pthread_cond_signal(&all_jobs_done_cond);
        pthread_mutex_unlock(&job_mutex);
    }
    return NULL;
}

char get_next_move(int cur_x, int cur_y, int target_x, int target_y) {
    if (cur_x < target_x) return 'r';
    if (cur_x > target_x) return 'l';
    if (cur_y < target_y) return 'd';
    if (cur_y > target_y) return 'u';
    return 's';
}

int find_best_package_for_truck(int truck_id, int current_turn) {
    int best_pkg_id = -1;
    int min_score = INT_MAX;
    int truck_x = mainShmPtr->truckPositions[truck_id][0];
    int truck_y = mainShmPtr->truckPositions[truck_id][1];
    for (int i = 0; i < MAX_TOTAL_PACKAGES; i++) {
        if (package_status[i] == 0) {
            PackageRequest *pkg = &package_db[i];
            int dist_to_pickup = manhattan_dist(truck_x, truck_y, pkg->pickup_x, pkg->pickup_y);
            int turns_left = pkg->expiry_turn - current_turn;
            int score = (turns_left * 2) + dist_to_pickup;
            if (score < min_score) {
                min_score = score;
                best_pkg_id = pkg->packageId;
            }
        }
    }
    return best_pkg_id;
}

void process_turn(int turn, int new_pkg_count) {
    for (int i = 0; i < new_pkg_count; i++) {
        PackageRequest new_pkg = mainShmPtr->newPackageRequests[i];
        int id = new_pkg.packageId;
        package_db[id] = new_pkg;
        package_status[id] = 0;
    }
    memset(mainShmPtr->pickUpCommands, -1, D * sizeof(int));
    memset(mainShmPtr->dropOffCommands, -1, D * sizeof(int));
    memset(mainShmPtr->truckMovementInstructions, 's', D);
    memset(found_auth_strings, 0, sizeof(found_auth_strings));
    AuthJob jobs_to_dispatch[MAX_TRUCKS];
    int num_jobs = 0;
    for (int i = 0; i < D; i++) {
        if (mainShmPtr->truckTurnsInToll[i] > 0) continue;
        int cur_x = mainShmPtr->truckPositions[i][0];
        int cur_y = mainShmPtr->truckPositions[i][1];
        char move = 's';
        if (truck_state[i] == 0) {
            int pkg_id = find_best_package_for_truck(i, turn);
            if (pkg_id != -1) {
                truck_state[i] = 1;
                truck_target_pkg[i] = pkg_id;
                package_status[pkg_id] = 1;
                PackageRequest *pkg = &package_db[pkg_id];
                move = get_next_move(cur_x, cur_y, pkg->pickup_x, pkg->pickup_y);
            }
        } else if (truck_state[i] == 1) {
            int pkg_id = truck_target_pkg[i];
            PackageRequest *pkg = &package_db[pkg_id];
            if (cur_x == pkg->pickup_x && cur_y == pkg->pickup_y) {
                mainShmPtr->pickUpCommands[i] = pkg_id;
                truck_state[i] = 2;
                move = 's';
            } else move = get_next_move(cur_x, cur_y, pkg->pickup_x, pkg->pickup_y);
        } else if (truck_state[i] == 2) {
            int pkg_id = truck_target_pkg[i];
            PackageRequest *pkg = &package_db[pkg_id];
            if (cur_x == pkg->dropoff_x && cur_y == pkg->dropoff_y) {
                mainShmPtr->dropOffCommands[i] = pkg_id;
                truck_state[i] = 0;
                truck_target_pkg[i] = -1;
                package_status[pkg_id] = 2;
                move = 's';
            } else move = get_next_move(cur_x, cur_y, pkg->dropoff_x, pkg->dropoff_y);
        }
        int next_x = cur_x, next_y = cur_y;
        if (move == 'u') next_y -= 1;
        else if (move == 'd') next_y += 1;
        else if (move == 'l') next_x -= 1;
        else if (move == 'r') next_x += 1;
        if (next_x < 0 || next_y < 0 || next_x >= N || next_y >= N) move = 's';
        mainShmPtr->truckMovementInstructions[i] = move;
        int pkg_count = mainShmPtr->truckPackageCount[i];
        if (pkg_count > 0 && move != 's') {
            jobs_to_dispatch[num_jobs].truck_id = i;
            jobs_to_dispatch[num_jobs].string_length = pkg_count;
            num_jobs++;
        }
    }
    if (num_jobs > 0) {
        pthread_mutex_lock(&job_mutex);
        job_count = num_jobs;
        jobs_done_count = 0;
        for (int i = 0; i < num_jobs; i++) {
            jobs_to_dispatch[i].solver_id = i % S;
            job_queue[i] = jobs_to_dispatch[i];
        }
        pthread_cond_broadcast(&new_job_cond);
        while (jobs_done_count < num_jobs) pthread_cond_wait(&all_jobs_done_cond, &job_mutex);
        pthread_mutex_unlock(&job_mutex);
        for (int i = 0; i < num_jobs; i++) {
            int truck_id = jobs_to_dispatch[i].truck_id;
            strcpy(mainShmPtr->authStrings[truck_id], found_auth_strings[truck_id]);
        }
    }
}

void read_input() {
    FILE *f = fopen("input.txt", "r");
    if (!f) die("Failed to open input.txt");
    fscanf(f, "%d", &N);
    fscanf(f, "%d", &D);
    fscanf(f, "%d", &S);
    fscanf(f, "%d", &T);
    fscanf(f, "%d", &B);
    fscanf(f, "%d", &shm_key);
    fscanf(f, "%d", &main_mq_key);
    for (int i = 0; i < S; i++) fscanf(f, "%d", &solver_mq_keys[i]);
    fclose(f);
}

void init_ipc() {
    shm_id = shmget(shm_key, sizeof(MainSharedMemory), 0666);
    if (shm_id == -1) die("shmget");
    mainShmPtr = (MainSharedMemory *)shmat(shm_id, NULL, 0);
    if (mainShmPtr == (void *)-1) die("shmat");
    main_mq_id = msgget(main_mq_key, 0666);
    if (main_mq_id == -1) die("msgget main");
    for (int i = 0; i < S; i++) {
        solver_mq_ids[i] = msgget(solver_mq_keys[i], 0666);
        if (solver_mq_ids[i] == -1) die("msgget solver");
    }
}

void init_state() {
    for (int i = 0; i < MAX_TRUCKS; i++) {
        truck_target_pkg[i] = -1;
        truck_state[i] = 0;
    }
    for (int i = 0; i < MAX_TOTAL_PACKAGES; i++) package_status[i] = -1;
}

int main(void) {
    read_input();
    init_ipc();
    init_state();
    pthread_mutex_init(&job_mutex, NULL);
    pthread_cond_init(&new_job_cond, NULL);
    pthread_cond_init(&all_jobs_done_cond, NULL);
    for (long i = 0; i < S; i++) {
        if (pthread_create(&solver_threads[i], NULL, worker_thread, (void *)i) != 0) die("pthread_create");
    }
    TurnChangeResponse turn_resp;
    TurnReadyRequest ready_req;
    ready_req.mtype = 1;
    while (1) {
        if (msgrcv(main_mq_id, &turn_resp, sizeof(TurnChangeResponse) - sizeof(long), 2, 0) == -1) die("msgrcv main");
        if (turn_resp.finished == 1 || turn_resp.errorOccured == 1) break;
        process_turn(turn_resp.turnNumber, turn_resp.newPackageRequestCount);
        if (msgsnd(main_mq_id, &ready_req, sizeof(TurnReadyRequest) - sizeof(long), 0) == -1) die("msgsnd main");
    }
    stop_workers = 1;
    pthread_cond_broadcast(&new_job_cond);
    for (int i = 0; i < S; i++) pthread_join(solver_threads[i], NULL);
    pthread_mutex_destroy(&job_mutex);
    pthread_cond_destroy(&new_job_cond);
    pthread_cond_destroy(&all_jobs_done_cond);
    shmdt(mainShmPtr);
    return 0;
}