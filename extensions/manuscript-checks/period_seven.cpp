// Exact search for White safety in the seven-row periodic tile.
// Each two distinct targets meet at most once, so every live target requires
// two separate free representatives. A successful matching safely terminates a
// branch.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using Mask = std::uint32_t;
constexpr int n = 28;
constexpr Mask board = (Mask(1) << n) - 1;
int idx(Mask p) { return __builtin_ctz(p); }
int pop(Mask x) { return __builtin_popcount(x); }
Mask bit(int c, int r) { return Mask(1) << (4 * ((r + 7) % 7) + c); }

std::vector<Mask> targets;
std::unordered_map<std::uint64_t, bool> memo;
bool augment(int i, const std::vector<Mask> &live, std::array<int, n> &owner,
             Mask &visited) {
  for (Mask m = live[i / 2] & ~visited; m; m &= m - 1) {
    Mask b = m & -m;
    if (visited & b)
      continue;
    visited |= b;
    const int c = idx(b);
    if (owner[c] < 0 || augment(owner[c], live, owner, visited)) {
      owner[c] = i;
      return true;
    }
  }
  return false;
}

bool protects(const std::vector<Mask> &live, Mask available) {
  if (2 * live.size() > static_cast<unsigned>(pop(available)))
    return false;
  std::array<int, n> owner;
  owner.fill(-1);
  for (int i = 0; i < 2 * int(live.size()); i++) {
    Mask visit = 0;
    if (!augment(i, live, owner, visit))
      return false;
  }
  return true;
}

std::vector<Mask> ordered(Mask available, const std::vector<Mask> &lives) {
  std::array<int, n> score{};
  for (Mask g : lives)
    for (Mask m = g; m; m &= m - 1)
      score[idx(m)] += 1 << (7 - pop(g));
  std::vector<Mask> result;
  for (Mask m = available; m; m &= m - 1)
    result.push_back(m & -m);
  std::stable_sort(result.begin(), result.end(), [&](Mask a, Mask b) {
    return score[idx(a)] > score[idx(b)];
  });
  return result;
}

bool safe(Mask black, Mask white) {
  const std::uint64_t key = (std::uint64_t(black) << n) | white;
  auto it = memo.find(key);
  if (it != memo.end())
    return it->second;
  Mask available = board & ~(black | white);
  std::vector<Mask> live;
  for (Mask e : targets)
    if (!(e & white)) {
      Mask g = e & available;
      if (pop(g) < 2)
        return false;
      live.push_back(g);
    }
  if (protects(live, available))
    return true;
  if (pop(available) <= 4)
    return false; // four-vacancy lemma
  for (Mask b : ordered(available, live)) {
    Mask forced = 0;
    std::vector<Mask> rest;
    for (Mask g : live) {
      g &= ~b;
      if (pop(g) == 1)
        forced |= g;
      rest.push_back(g);
    }
    if (pop(forced) > 1) {
      memo[key] = false;
      return false;
    }
    bool answer = false;
    for (Mask w : ordered(forced ? forced : (available ^ b), rest)) {
      if (safe(black | b, white | w)) {
        answer = true;
        break;
      }
    }
    if (!answer) {
      memo[key] = false;
      return false;
    }
  }
  memo[key] = true;
  return true;
}

int main() {
  for (int r = 0; r < 7; r++)
    for (int d : {-1, 0, 1}) {
      Mask m = 0;
      for (int c = 0; c < 4; c++)
        m |= bit(c, r + d * c);
      targets.push_back(m);
    }
  for (int c = 0; c < 4; c++) {
    Mask m = 0;
    for (int r = 0; r < 7; r++)
      m |= bit(c, r);
    targets.push_back(m);
  }
  for (unsigned i = 0; i < targets.size(); i++)
    for (unsigned j = 0; j < i; j++)
      if (pop(targets[i] & targets[j]) > 1)
        throw std::runtime_error("Targets not linear");
  for (auto [b, w] : std::array<std::pair<int, int>, 2>{{{0, 3}, {1, 2}}}) {
    bool ok = safe(bit(b, 0), bit(w, 0));
    std::cout << "First Black column " << b << " reply " << w << ": " << ok
              << "; stored positions " << memo.size() << std::endl;
    if (!ok)
      throw std::runtime_error("Unverified first response");
  }
}
