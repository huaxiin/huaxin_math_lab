// At a White turn the goals are the still available minimal transversals.
// White wins by claiming one entire transversal within the budget.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

using Mask = std::uint64_t;
using Family = std::vector<Mask>;
constexpr int cells = 48;
int size(Mask mask) { return __builtin_popcountll(mask); }
int index_of(Mask bit) { return __builtin_ctzll(bit); }
Mask bit(int i) { return Mask(1) << i; }

std::vector<int> order(const std::array<int, cells> &priority) {
  std::vector<int> moves;
  for (int i = 0; i < cells; ++i)
    if (priority[i])
      moves.push_back(i);
  std::stable_sort(moves.begin(), moves.end(),
                   [&](int a, int b) { return priority[a] > priority[b]; });
  return moves;
}

bool white(const Family &, int);

bool black(const Family &family, int left) {
  Mask forced = 0;
  std::array<int, cells> priority{};
  for (Mask f : family) {
    if (!f)
      return true;
    if (size(f) == 1)
      forced |= f;
    for (Mask m = f; m; m &= m - 1)
      priority[index_of(m)] += 1 << (7 - size(f));
  }
  if (!left || family.empty())
    return false;
  if (size(forced) > 1)
    return true;
  if (forced) {
    Family child;
    for (Mask f : family)
      if (!(f & forced))
        child.push_back(f);
    return white(child, left);
  }
  for (int i : order(priority)) {
    Family child;
    for (Mask f : family)
      if (!(f & bit(i)))
        child.push_back(f);
    if (!white(child, left))
      return false;
  }
  return true;
}

bool white(const Family &family, int left) {
  std::array<int, cells> priority{};
  for (Mask f : family) {
    if (!f || (left > 0 && size(f) == 1))
      return true;
    for (Mask m = f; m; m &= m - 1)
      priority[index_of(m)] += 1 << (7 - size(f));
  }
  if (left <= 1)
    return false;
  for (int i : order(priority)) {
    Family child;
    for (Mask f : family) {
      Mask remainder = f & ~bit(i);
      if (!remainder)
        return true;
      if (size(remainder) < left)
        child.push_back(remainder);
    }
    if (!child.empty() && black(child, left - 1))
      return true;
  }
  return false;
}

Family read(const char *path) {
  std::ifstream f(path);
  if (!f)
    throw std::runtime_error("Missing transversal data");
  Family result;
  Mask value;
  while (f >> value)
    result.push_back(value);
  return result;
}
Family initial(const Family &all, Mask black_stones, int left,
               Mask white_stones = 0) {
  Family out;
  for (Mask f : all)
    if (!(f & black_stones) && size(f & ~white_stones) <= left)
      out.push_back(f & ~white_stones);
  return out;
}

Mask canonical(Mask occupied) {
  Mask best = occupied;
  for (int s = 0; s < 4; ++s) {
    Mask transformed = 0;
    for (Mask m = occupied; m; m &= m - 1) {
      int i = index_of(m), r = i / 4, c = i % 4;
      transformed |= bit(4 * ((s & 1) ? 11 - r : r) + ((s & 2) ? 3 - c : c));
    }
    best = std::min(best, transformed);
  }
  return best;
}

int main(int argc, char **argv) {
  if (argc != 3)
    throw std::runtime_error("Usage: solver seam.dat strong.dat");
  auto full = read(argv[1]), strong = read(argv[2]);
  Mask opening = bit(4 * 5 + 1);
  if (!black(initial(full, 0, 5, opening), 5))
    throw std::runtime_error("White-first bound failed");
  std::cout << "White-first bound verified" << std::endl;
  Mask active = 0;
  for (Mask f : strong)
    active |= f;
  std::set<Mask> exceptions;
  for (Mask m = active; m; m &= m - 1)
    for (Mask n = m & (m - 1); n; n &= n - 1) {
      Mask root = (m & -m) | (n & -n);
      if (canonical(root) != root)
        continue;
      if (!white(initial(strong, root, 7), 7))
        exceptions.insert(root);
    }
  if (exceptions.size() != 4)
    throw std::runtime_error("Expected four exceptional starts");
  std::cout << "Strong model unresolved: " << exceptions.size() << std::endl;
  for (Mask root : exceptions) {
    bool won = white(initial(full, root, 7), 7);
    if (!won)
      throw std::runtime_error("Unverified two-black case");
    std::cout << "Full model resolved: " << root << std::endl;
  }
  {
    // A real pair with zero or one black stone in the active area can be
    // enlarged to a successful strengthened-model pair.
    for (Mask m = active; m; m &= m - 1) {
      Mask x = m & -m;
      bool success = false;
      for (Mask n = active ^ x; n; n &= n - 1)
        if (!exceptions.count(canonical(x | (n & -n))))
          success = true;
      if (!success)
        throw std::runtime_error("Missing dominating strengthened pair");
    }
  }
  std::cout << "All two-black starts covered" << std::endl;
}
