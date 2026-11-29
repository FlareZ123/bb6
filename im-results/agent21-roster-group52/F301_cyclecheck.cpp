#include <cstdlib>
#include <iostream>
#include <unordered_set>
#include <cstdint>

struct Instruction { int write, direction, nextState; bool halt; };
static const Instruction table[6][2] = {
  {{1, +1, 1, false}, {0, -1, 3, false}},
  {{1, +1, 2, false}, {0, +1, 1, false}},
  {{1, -1, 0, false}, {0, +1, 3, false}},
  {{1, -1, 0, false}, {0, +1, 4, false}},
  {{1, +1, 5, false}, {0,  0, 0, true }},
  {{0, -1, 2, false}, {0, -1, 5, false}},
};

static uint64_t splitmix64(uint64_t x) {
  x += 0x9e3779b97f4a7c15ULL;
  x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
  x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
  return x ^ (x >> 31);
}
static uint64_t zobrist1(long long p) {
  return splitmix64(static_cast<uint64_t>(p) ^ 0x123456789abcdef0ULL);
}
static uint64_t zobrist2(long long p) {
  return splitmix64(static_cast<uint64_t>(p) ^ 0xfedcba9876543210ULL);
}

struct State {
  long long head = 0;
  int state = 0;
  std::unordered_set<long long> ones;
  uint64_t hash1 = 0, hash2 = 0;
};

static bool same(const State& a, const State& b) {
  // Hashes reject almost all unequal states cheaply; set equality makes
  // the accepted comparison exact rather than probabilistic.
  return a.head == b.head && a.state == b.state &&
         a.hash1 == b.hash1 && a.hash2 == b.hash2 && a.ones == b.ones;
}

static bool step(State& s) {
  const int read = s.ones.count(s.head) ? 1 : 0;
  const Instruction i = table[s.state][read];
  if (i.halt) return false;
  if (i.write != read) {
    if (i.write) s.ones.insert(s.head);
    else s.ones.erase(s.head);
    s.hash1 ^= zobrist1(s.head);
    s.hash2 ^= zobrist2(s.head);
  }
  s.head += i.direction;
  s.state = i.nextState;
  return true;
}

static State advance(State s, long long n) {
  for (long long i = 0; i < n; ++i) {
    if (!step(s)) {
      std::cerr << "unexpected halt during cycle verification at " << i + 1 << "\n";
      std::exit(3);
    }
  }
  return s;
}

int main(int argc, char** argv) {
  const long long cap = argc > 1 ? std::atoll(argv[1]) : 1000000000LL;
  State tortoise, hare;
  tortoise.ones.reserve(512);
  hare.ones.reserve(512);

  if (!step(hare)) {
    std::cout << "HALT attempt=1\n";
    return 0;
  }
  long long power = 1, lambda = 1, steps = 1;

  while (!same(tortoise, hare) && steps < cap) {
    if (power == lambda) {
      tortoise = hare;
      power *= 2;
      lambda = 0;
    }
    if (!step(hare)) {
      std::cout << "HALT attempt=" << steps + 1
                << " state=" << hare.state << " head=" << hare.head << "\n";
      return 0;
    }
    ++steps;
    ++lambda;
  }

  if (!same(tortoise, hare)) {
    std::cout << "NO CYCLE/HALT through " << steps
              << " state=" << hare.state << " head=" << hare.head
              << " ones=" << hare.ones.size() << "\n";
    return 0;
  }

  long long mu = 0;
  State left, right = advance(State{}, lambda);
  while (!same(left, right)) {
    if (!step(left) || !step(right)) {
      std::cout << "HALT during cycle-start search\n";
      return 0;
    }
    ++mu;
  }
  State start = advance(State{}, mu);
  State end = advance(start, lambda);
  std::cout << "CYCLE mu=" << mu << " lambda=" << lambda
            << " state=" << start.state << " head=" << start.head
            << " ones=" << start.ones.size()
            << " exact_repeat=" << same(start, end) << "\n";
}
