// Four single-width columns. Row zero is the lowest white stone; their
// permitted span follows from the seven-consecutive-empty-rows lemma.
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>
using Shape = std::array<int, 5>;
constexpr int n = 41; // from row -6 through row 34
int cell(int c, int r) { return 4 * (r + 6) + c; }
struct UnionFind {
  std::array<int, 4 * n> id;
  UnionFind() {
    for (int i = 0; i < 4 * n; i++)
      id[i] = i;
  }
  int root(int i) {
    while (i != id[i]) {
      id[i] = id[id[i]];
      i = id[i];
    }
    return i;
  }
  void join(int a, int b) { id[root(a)] = root(b); }
};
bool separates(const Shape &shape) {
  int hi = 0;
  std::array<bool, n * 4> white{};
  for (int x : shape) {
    int r = x / 4, c = x % 4;
    white[cell(c, r)] = true;
    hi = std::max(hi, r);
  }
  UnionFind components;
  for (int r = -6; r <= hi + 6; ++r) {
    for (int slope = -1; slope <= 1; ++slope) {
      if (r + 3 * slope < -6 || r + 3 * slope > hi + 6)
        continue;
      bool live = true;
      for (int c = 0; c < 4; ++c)
        live = live && !white[cell(c, r + slope * c)];
      if (live)
        for (int c = 1; c < 4; ++c)
          components.join(cell(0, r), cell(c, r + slope * c));
    }
    if (r + 6 > hi + 6)
      continue;
    for (int c = 0; c < 4; ++c) {
      bool live = true;
      for (int j = 0; j <= 6; ++j)
        live = live && !white[cell(c, r + j)];
      if (live)
        for (int j = 1; j <= 6; ++j)
          components.join(cell(c, r), cell(c, r + j));
    }
  }
  return components.root(cell(0, -6)) != components.root(cell(0, hi + 6));
}
int main() {
  std::set<Shape> barriers, classes;
  for (int twice = 0; twice < 4; ++twice) {
    for (int first = 0; first <= 28; ++first)
      for (int second = first + 1; second <= 28; ++second)
        for (int a = 0; a <= 28; ++a)
          for (int b = 0; b <= 28; ++b)
            for (int c = 0; c <= 28; ++c) {
              std::array<int, 5> rows{first, second, a, b, c};
              auto sorted = rows;
              std::sort(sorted.begin(), sorted.end());
              if (sorted.front() != 0)
                continue;
              bool gap = false;
              for (int i = 1; i < 5; ++i)
                if (sorted[i] - sorted[i - 1] > 7)
                  gap = true;
              if (gap || (a == b && b == c && (a == first || a == second)))
                continue;
              Shape shape{};
              shape[0] = 4 * first + twice;
              shape[1] = 4 * second + twice;
              int j = 2;
              std::array<int, 4> lo{}, hi{};
              for (int col = 0; col < 4; ++col) {
                if (col == twice) {
                  lo[col] = first;
                  hi[col] = second;
                } else {
                  lo[col] = hi[col] = rows[j];
                  shape[j] = 4 * rows[j] + col;
                  ++j;
                }
              }
              bool bridge = false;
              for (int slope = -1; slope <= 1 && !bridge; ++slope) {
                int upper = 100, lower = -100;
                for (int col = 0; col < 4; ++col) {
                  upper = std::min(upper, hi[col] - slope * col);
                  lower = std::max(lower, lo[col] - slope * col);
                }
                for (int t = upper + 1; t < lower; ++t) {
                  bool live = true;
                  for (int x : shape)
                    if (x / 4 == t + slope * (x % 4))
                      live = false;
                  if (live) {
                    bridge = true;
                    break;
                  }
                }
              }
              if (bridge || !separates(shape))
                continue;
              std::sort(shape.begin(), shape.end());
              barriers.insert(shape);
              Shape best = shape;
              bool paired = false;
              for (int x : shape)
                if (std::binary_search(shape.begin(), shape.end(), x ^ 1))
                  paired = true;
              if (!paired)
                throw std::runtime_error("No horizontal counterpair");
              for (int s = 1; s <= 3; ++s) {
                Shape image = shape;
                for (int &x : image)
                  x = 4 * ((s & 1) ? sorted.back() - x / 4 : x / 4) +
                      ((s & 2) ? 3 - x % 4 : x % 4);
                std::sort(image.begin(), image.end());
                best = std::min(best, image);
              }
              classes.insert(best);
            }
  }
  if (barriers.size() != 16 || classes.size() != 4)
    throw std::runtime_error("Classification mismatch");
  for (const auto &s : classes) {
    for (int x : s)
      std::cout << "(" << x % 4 << "," << x / 4 << ") ";
    std::cout << '\n';
  }
}
