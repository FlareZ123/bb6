#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

struct Rule { int write; int dir; int next; bool hole; };
struct State {
  std::vector<unsigned char> left;   // far-left to near-head
  std::vector<unsigned char> right;  // far-right to current; current is back()
  int q = 0;
  long long head = 0;
  long long min_head = 0;
  long long max_head = 0;
  std::uint64_t ones = 0;
};

std::vector<Rule> parse_table(const std::string& code) {
  std::string flat;
  for (char c : code) if (c != '_') flat.push_back(c);
  if (flat.size() != 36) throw std::runtime_error("table must contain six three-character rows");
  std::vector<Rule> rules;
  for (int i = 0; i < 36; i += 3) {
    const std::string t = flat.substr(i, 3);
    if (t == "---") { rules.push_back({0, 0, 0, true}); continue; }
    if ((t[0] != '0' && t[0] != '1') || (t[1] != 'L' && t[1] != 'R') || t[2] < 'A' || t[2] > 'F')
      throw std::runtime_error("invalid transition token: " + t);
    rules.push_back({t[0] - '0', t[1] == 'R' ? 1 : -1, t[2] - 'A', false});
  }
  return rules;
}

bool stack_step(const std::vector<Rule>& rules, State& s) {
  const unsigned char old = s.right.empty() ? 0 : s.right.back();
  const Rule& r = rules[2 * s.q + old];
  if (r.hole) return false;
  if (s.right.empty()) s.right.push_back(static_cast<unsigned char>(r.write));
  else s.right.back() = static_cast<unsigned char>(r.write);
  if (old == 0 && r.write == 1) ++s.ones;
  if (old == 1 && r.write == 0) --s.ones;
  if (r.dir == 1) {
    s.left.push_back(static_cast<unsigned char>(r.write));
    s.right.pop_back();
    ++s.head;
  } else {
    const unsigned char new_current = s.left.empty() ? 0 : s.left.back();
    if (!s.left.empty()) s.left.pop_back();
    s.right.push_back(new_current);
    --s.head;
  }
  s.q = r.next;
  s.min_head = std::min(s.min_head, s.head);
  s.max_head = std::max(s.max_head, s.head);
  return true;
}

bool direct_step(const std::vector<Rule>& rules, int& q, long long& head,
                 std::unordered_set<long long>& ones) {
  const int old = ones.count(head) ? 1 : 0;
  const Rule& r = rules[2 * q + old];
  if (r.hole) return false;
  if (r.write) ones.insert(head); else ones.erase(head);
  head += r.dir;
  q = r.next;
  return true;
}

std::unordered_set<long long> materialize(const State& s) {
  std::unordered_set<long long> out;
  for (std::size_t i = 0; i < s.left.size(); ++i)
    if (s.left[i]) out.insert(s.head - static_cast<long long>(s.left.size()) + static_cast<long long>(i));
  for (std::size_t i = 0; i < s.right.size(); ++i)
    if (s.right[s.right.size() - 1 - i]) out.insert(s.head + static_cast<long long>(i));
  return out;
}

void self_test(const std::vector<Rule>& rules, std::uint64_t steps) {
  State stack;
  int q = 0; long long head = 0;
  std::unordered_set<long long> ones;
  std::uint64_t simulated = 0;
  bool halted = false;
  for (std::uint64_t i = 0; i < steps; ++i) {
    const int stack_bit = stack.right.empty() ? 0 : stack.right.back();
    const int direct_bit = ones.count(head) ? 1 : 0;
    if (stack.q != q || stack.head != head || stack_bit != direct_bit)
      throw std::runtime_error("stack/direct mismatch before step " + std::to_string(i));
    const bool a = stack_step(rules, stack);
    const bool b = direct_step(rules, q, head, ones);
    if (a != b) throw std::runtime_error("halt mismatch at step " + std::to_string(i));
    if (!a) { halted = true; simulated = i; break; }
    simulated = i + 1;
  }
  const auto actual = materialize(stack);
  if (actual != ones || stack.q != q || stack.head != head || stack.ones != ones.size())
    throw std::runtime_error("final stack/direct tape mismatch");
  std::cout << "SELF_TEST_OK simulated_steps=" << simulated
            << " halted=" << (halted ? "true" : "false")
            << " state=" << char('A' + stack.q)
            << " head=" << stack.head << " ones=" << stack.ones << "\n";
}

std::vector<std::uint64_t> parse_marks(const std::string& s) {
  std::vector<std::uint64_t> out;
  std::stringstream ss(s); std::string x;
  while (std::getline(ss, x, ',')) if (!x.empty()) out.push_back(std::stoull(x));
  std::sort(out.begin(), out.end());
  return out;
}

void simulate(const std::vector<Rule>& rules, std::uint64_t steps,
              const std::vector<std::uint64_t>& marks, const std::string& event_path = "") {
  std::ofstream events;
  if (!event_path.empty()) { events.open(event_path); events << "step,side,head,state,ones,left,right\n"; }
  State s;
  for (std::uint64_t i = 0; i < steps; ++i) {
    const long long old_min = s.min_head, old_max = s.max_head;
    if (!stack_step(rules, s)) {
      std::cout << "HOLE step=" << i << " state=" << char('A' + s.q)
                << " bit=" << (s.right.empty() ? 0 : int(s.right.back()))
                << " head=" << s.head << " ones=" << s.ones << "\n";
      return;
    }
    const std::uint64_t done = i + 1;
    if (events && s.min_head < old_min)
      events << done << ",L," << s.head << "," << char('A' + s.q) << "," << s.ones << "," << s.left.size() << "," << s.right.size() << "\n";
    if (events && s.max_head > old_max)
      events << done << ",R," << s.head << "," << char('A' + s.q) << "," << s.ones << "," << s.left.size() << "," << s.right.size() << "\n";
    if (std::binary_search(marks.begin(), marks.end(), done)) {
      std::cout << "step=" << done << " state=" << char('A' + s.q)
                << " head=" << s.head << " ones=" << s.ones
                << " left=" << s.left.size() << " right=" << s.right.size()
                << " min_head=" << s.min_head << " max_head=" << s.max_head
                << " span=" << (s.max_head - s.min_head + 1) << "\n";
    }
  }
  std::cout << "CAP step=" << steps << " state=" << char('A' + s.q)
            << " head=" << s.head << " ones=" << s.ones
            << " left=" << s.left.size() << " right=" << s.right.size()
            << " min_head=" << s.min_head << " max_head=" << s.max_head
            << " span=" << (s.max_head - s.min_head + 1) << "\n";
}

int main(int argc, char** argv) {
  try {
    if (argc < 4) {
      std::cerr << "usage: raw0_stack_sim --self-test|--simulate|--events TABLE STEPS [CHECKPOINTS|EVENT_CSV]\n";
      return 2;
    }
    const std::string mode = argv[1], code = argv[2];
    const auto rules = parse_table(code);
    const std::uint64_t steps = std::stoull(argv[3]);
    if (mode == "--self-test") self_test(rules, steps);
    else if (mode == "--simulate") simulate(rules, steps, argc > 4 ? parse_marks(argv[4]) : std::vector<std::uint64_t>{});
    else if (mode == "--events") simulate(rules, steps, {}, argc > 4 ? argv[4] : "events.csv");
    else throw std::runtime_error("unknown mode");
    return 0;
  } catch (const std::exception& e) {
    std::cerr << "raw0_stack_sim: " << e.what() << "\n";
    return 1;
  }
}
