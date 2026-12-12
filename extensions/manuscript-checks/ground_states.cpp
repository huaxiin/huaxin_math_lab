// Enumerate exact covers of every horizontal, diagonal and vertical window.
// Parallel transitions are intentional: each assigns the four cells of one row.
#include <array>
#include <bitset>
#include <iostream>
#include <stdexcept>
#include <unordered_set>
#include <vector>

namespace {
using States = std::unordered_set<int>;
using Columns = std::array<int, 4>;
constexpr int all = 15;
constexpr int diagonal_bits = 12;

struct Assignment {
    int rising;
    int falling;
    int black;
};

using Options = std::array<std::array<std::vector<Assignment>, 16>, 16>;

int size(int mask) {
    return static_cast<int>(std::bitset<4>(mask).count());
}

Options enumerate_rows() {
    Options result;
    for (int white = 0; white <= all; ++white) {
        if (size(white) > 1) continue;
        for (int free = 0; free <= all; ++free) {
            if (white & free) continue;
            for (int horizontal = 0; horizontal <= all; ++horizontal) {
                if (size(horizontal) != (white ? 0 : 2) || (horizontal & ~free)) continue;
                const int rest = free ^ horizontal;
                for (int up = 0; up <= all; ++up) {
                    if (up & ~rest) continue;
                    for (int down = 0; down <= all; ++down) {
                        if (down & (~rest | up)) continue;
                        result[white][free].push_back({up, down, rest ^ up ^ down});
                    }
                }
            }
        }
    }
    return result;
}

// Three unfinished diagonals in either direction. 0,1,2 count assigned
// endpoints, 3 means one white and no endpoints. During the first three
// rows we impose no conditions on diagonals that started before the input.
int diagonals(int state, int white, Assignment row, int history) {
    int next = 0;
    for (int direction = 0; direction < 2; ++direction) {
        const int assigned = direction ? row.falling : row.rising;
        for (int age = 0; age <= history; ++age) {
            const int bit = 1 << (direction ? 3 - age : age);
            const int shift = 2 * (3 * direction + age);
            int count = age ? (state >> (shift - 2)) & 3 : 0;
            if (white & bit) {
                if (count != 0) return -1;
                count = 3;
            } else if (assigned & bit) {
                if (count >= 2) return -1;
                ++count;
            }
            if (age < 3) next |= count << shift;
            else if (count < 2) return -1;
        }
    }
    return next;
}

template<class Emit>
void successors(int state, int history, Emit emit) {
    static const Options options = enumerate_rows();
    Columns column;
    int white = 0, upper = 0, choice = 0;
    for (int c = 0; c < 4; ++c) {
        column[c] = (state >> (diagonal_bits + 3 * c)) & 7;
        if (column[c] == 6) white |= 1 << c;
        if (column[c] == 7) upper |= 1 << c;
        if (column[c] == 0) choice |= 1 << c;
    }
    if (size(white) > 1) return;
    for (int lower = 0; lower <= all; ++lower) {
        if ((lower & ~choice) || size(choice ^ lower) > 1) continue;
        int next = 0;
        for (int c = 0; c < 4; ++c) {
            int digit = column[c] - 1;
            if (column[c] == 7) digit = 4;
            if (column[c] == 0) digit = (lower & (1 << c)) ? 7 : 6;
            next |= digit << (diagonal_bits + 3 * c);
        }
        const int free = all ^ (white | upper | lower);
        for (Assignment row : options[white][free]) {
            const int pending = diagonals(state, white, row, history);
            if (pending >= 0) emit(next | pending, row.black);
        }
    }
}

States forward(const States& states, int history, bool forbid_black = false) {
    States next;
    for (int source : states) {
        successors(source, history, [&](int target, int black) {
            if (!forbid_black || !black) next.insert(target);
        });
    }
    return next;
}

States prune_sinks(const States& states) {
    States next;
    for (int source : states) {
        successors(source, 3, [&](int target, int) {
            if (states.count(target)) next.insert(source);
        });
    }
    return next;
}
} // namespace

int main() {
    States states;
    for (int vertical = 0; vertical < 4096; ++vertical) states.insert(vertical << diagonal_bits);
    for (int r = 0; r < 3; ++r) states = forward(states, r);
    if (states.size() != 301787) throw std::logic_error("incorrect initial frontier");

    // A black-free segment has length at most 36 after initialization.
    States clean = states;
    for (int r = 0; r < 36; ++r) clean = forward(clean, 3, true);
    if (clean.size() != 12 || !forward(clean, 3, true).empty()) {
        throw std::logic_error("incorrect black-free path bound");
    }
    for (int i = 0; i < 32; ++i) states = forward(states, 3);
    if (states.size() != 21060 || forward(states, 3) != states) {
        throw std::logic_error("forward pruning failed");
    }
    for (int i = 0; i < 22; ++i) states = prune_sinks(states);
    if (states.size() != 880 || prune_sinks(states) != states) {
        throw std::logic_error("backward pruning failed");
    }
    for (int source : states) {
        successors(source, 3, [&](int target, int black) {
            if (states.count(target)) std::cout << source << ' ' << target << ' ' << black << '\n';
        });
    }
}
