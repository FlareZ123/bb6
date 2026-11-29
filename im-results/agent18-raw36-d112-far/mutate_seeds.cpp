// Deterministic one-edge mutations of the frozen D110 FAR seed bank.
// Discovery only: each resulting DFA is embedded in a Lean Audit .far node.
#define main seed_reuse_unused_main
#include "seed_reuse.cpp"
#undef main
#include <chrono>

int main(int argc, char** argv) {
  if (argc != 4) {
    std::cerr << "usage: mutate_seeds REMAINING153 SEEDS OUTPUT\n";
    return 2;
  }
  std::vector<std::string> names;
  std::vector<Table> tables;
  {
    std::ifstream in(argv[1]);
    std::string s;
    while (in >> s) { names.push_back(s); tables.push_back(parse(s)); }
  }
  std::set<std::string> seed_codes;
  {
    std::ifstream in(argv[2]);
    std::string s;
    while (in >> s) seed_codes.insert(s);
  }
  if (tables.size() != 153 || seed_codes.size() != 441) {
    std::cerr << "unexpected frozen inputs: tables=" << tables.size()
              << " seeds=" << seed_codes.size() << "\n";
    return 3;
  }
  std::ofstream out(argv[3]);
  int found = 0;
  std::uint64_t trials = 0;
  auto started = std::chrono::steady_clock::now();
  for (std::size_t i = 0; i < tables.size(); ++i) {
    bool closed = false;
    for (const auto& code : seed_codes) {
      DFA a = decode(code);
      if (!valid(a)) continue;
      for (int edge = 1; edge < 2 * a.d && !closed; ++edge) {
        const int old = a.D[edge];
        for (int destination = 0; destination < a.d; ++destination) {
          if (destination == old) continue;
          a.D[edge] = destination;
          ++trials;
          if (far(tables[i], a)) {
            out << names[i] << "\t" << encode(a) << "\n";
            ++found;
            closed = true;
            break;
          }
        }
        a.D[edge] = old;
      }
      if (closed) break;
    }
    if ((i + 1) % 16 == 0) {
      auto elapsed = std::chrono::duration<double>(
          std::chrono::steady_clock::now() - started).count();
      std::cerr << "tables=" << (i + 1) << " found=" << found
                << " trials=" << trials << " elapsed=" << elapsed << "\n";
    }
  }
  out.close();
  auto elapsed = std::chrono::duration<double>(
      std::chrono::steady_clock::now() - started).count();
  std::cerr << "TOTAL tables=" << tables.size() << " found=" << found
            << " trials=" << trials << " elapsed=" << elapsed << "\n";
  return found == 31 ? 0 : 4;
}
