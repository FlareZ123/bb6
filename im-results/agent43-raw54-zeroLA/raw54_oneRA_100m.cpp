#include <bits/stdc++.h>
using namespace std;

struct Move { int write, right, next; };

// Ordering: write in {0,1}, direction in {L,R}, next state in A..F.
static const Move moves[24] = {
  {0,0,0},{0,0,1},{0,0,2},{0,0,3},{0,0,4},{0,0,5},
  {0,1,0},{0,1,1},{0,1,2},{0,1,3},{0,1,4},{0,1,5},
  {1,0,0},{1,0,1},{1,0,2},{1,0,3},{1,0,4},{1,0,5},
  {1,1,0},{1,1,1},{1,1,2},{1,1,3},{1,1,4},{1,1,5}
};
static const int tableA[12] = {19,0,20,10,9,11,15,4,18,0,-1,18};
static const int tableB[12] = {19,0,20,10,9,23,15,4,18,0,-1,1};

static void run(const char* name, const int* p, long long steps) {
  vector<unsigned char> tape(2*steps + 10, 0);
  long long head = steps + 5;
  int state = 0;
  long long f1 = 0;
  for (long long n=0; n<steps; ++n) {
    int symbol = tape[head];
    int code = p[2*state + symbol];
    if (code < 0) {
      cout << name << " HOLE at step " << n << " (F0)\n";
      return;
    }
    if (state == 5 && symbol == 1) ++f1;
    const Move t = moves[code];
    tape[head] = static_cast<unsigned char>(t.write);
    head += t.right ? 1 : -1;
    state = t.next;
  }
  cout << name << " steps=" << steps << " F1_visits=" << f1
       << " F0_reads=0 final_state=" << char('A'+state)
       << " head_offset=" << head-(steps+5) << "\n";
}

int main(int argc, char** argv) {
  long long steps = argc > 1 ? atoll(argv[1]) : 100000000LL;
  run("A", tableA, steps);
  run("B", tableB, steps);
}
