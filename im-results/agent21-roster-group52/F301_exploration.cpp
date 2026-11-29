#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <unordered_set>
#include <vector>

struct Instruction {
  int write;
  int direction;
  int nextState;
  bool halt;
};

// F301 / community group 52 member 0, states A..F and read symbols 0,1.
static const Instruction table[6][2] = {
    {{1, +1, 1, false}, {0, -1, 3, false}}, // A
    {{1, +1, 2, false}, {0, +1, 1, false}}, // B
    {{1, -1, 0, false}, {0, +1, 3, false}}, // C
    {{1, -1, 0, false}, {0, +1, 4, false}}, // D
    {{1, +1, 5, false}, {0,  0, 0, true }}, // E
    {{0, -1, 2, false}, {0, -1, 5, false}}, // F
};

int main(int argc, char** argv) {
  const long long steps = argc > 1 ? std::atoll(argv[1]) : 1000000000LL;
  std::unordered_set<long long> ones;
  ones.reserve(1024);

  int state = 0;       // A
  long long head = 0;  // blank-tape origin
  long long minHead = 0, maxHead = 0;
  long long eVisits = 0, eZero = 0, eOne = 0;
  long long checkpoints = 0, expansions = 0;
  long long checkpointMinIncreases = 0, expansionGapViolations = 0;
  long long previousMin = 0;
  bool firstCheckpoint = true;

  for (long long t = 0; t < steps; ++t) {
    const int read = ones.count(head) ? 1 : 0;

    if (state == 4) {
      ++eVisits;
      if (read == 0) ++eZero;
      else ++eOne;
    }

    // A0 is a convenient macro-checkpoint: state A, head at origin.
    if (state == 0 && head == 0) {
      ++checkpoints;
      long long minOne = 0, maxOne = 0;
      if (!ones.empty()) {
        minOne = *std::min_element(ones.begin(), ones.end());
        maxOne = *std::max_element(ones.begin(), ones.end());
      }

      if (firstCheckpoint) {
        previousMin = minOne;
        firstCheckpoint = false;
      } else if (minOne < previousMin) {
        ++expansions;
        std::vector<long long> negativeOnes;
        for (long long p : ones) if (p < 0) negativeOnes.push_back(p);
        std::sort(negativeOnes.begin(), negativeOnes.end());

        std::vector<long long> gaps;
        for (size_t i = 0; i < negativeOnes.size(); ++i)
          gaps.push_back(i == 0 ? 0 : negativeOnes[i] - negativeOnes[i - 1]);

        bool expectedPattern = gaps.size() >= 2 && gaps[0] == 0 && gaps[1] == 2;
        for (size_t i = 2; i < gaps.size(); ++i)
          if (gaps[i] != (i % 2 == 0 ? 1 : 3)) expectedPattern = false;
        if (!expectedPattern) ++expansionGapViolations;

        std::cout << "frontier t=" << t << " min=" << minOne
                  << " max=" << maxOne << " ones=" << ones.size()
                  << " gaps=";
        for (long long gap : gaps) std::cout << gap << ",";
        std::cout << "\n";
      } else if (minOne > previousMin) {
        ++checkpointMinIncreases;
      }
      previousMin = minOne;
    }

    const Instruction instruction = table[state][read];
    if (instruction.halt) {
      std::cout << "HALT attempt=" << (t + 1)
                << " state=" << state << " head=" << head << "\n";
      return 0;
    }

    if (instruction.write == 1) ones.insert(head);
    else ones.erase(head);

    head += instruction.direction;
    state = instruction.nextState;
    minHead = std::min(minHead, head);
    maxHead = std::max(maxHead, head);
  }

  long long minOne = 0, maxOne = 0;
  if (!ones.empty()) {
    minOne = *std::min_element(ones.begin(), ones.end());
    maxOne = *std::max_element(ones.begin(), ones.end());
  }

  std::cout << "SUMMARY steps=" << steps << " state=" << state
            << " head=" << head << " head_range=[" << minHead << "," << maxHead
            << "] ones=" << ones.size() << " one_range=[" << minOne << "," << maxOne
            << "] E_visits=" << eVisits << " E_zero=" << eZero
            << " E_one=" << eOne << " A0_checkpoints=" << checkpoints
            << " left_expansions=" << expansions
            << " checkpoint_min_increases=" << checkpointMinIncreases
            << " expansion_gap_pattern_violations=" << expansionGapViolations
            << "\n";
}
