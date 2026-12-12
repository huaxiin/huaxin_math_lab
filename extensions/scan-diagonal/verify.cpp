#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
constexpr int column_state_count = 28;
constexpr int diagonal_state_count = 12;
constexpr int row_type_count = 7;
constexpr int vertical_state_count = column_state_count * column_state_count * column_state_count;
constexpr int state_count = vertical_state_count * diagonal_state_count;
constexpr int unreachable = -1000000000;

enum Cell { Black, White, Empty };

struct ScanRow {
    std::array<Cell, 3> first_three;
    bool rightmost_white;
    int weight;
};

struct Edge {
    int destination;
    int weight;
};

struct ColumnMove {
    int destination;
    bool endpoint;
};

using ColumnTransitions = std::array<std::array<std::vector<ColumnMove>, 3>, column_state_count>;
using DiagonalTransitions = std::array<std::array<int, row_type_count>, diagonal_state_count>;
using Graph = std::vector<std::vector<Edge>>;

void require(bool condition, const char* message) {
    if (!condition) {
        throw std::runtime_error(message);
    }
}

ColumnTransitions column_transitions() {
    // age is measured from the row currently being processed. An absent
    // pending endpoint has age -1. State zero is the initial state.
    std::array<std::array<int, 7>, 7> index{};
    std::vector<std::pair<int, int>> states;
    for (int age = 0; age <= 6; ++age) {
        for (int pending = -1; pending < age; ++pending) {
            index[age][pending + 1] = static_cast<int>(states.size());
            states.emplace_back(age, pending);
        }
    }
    require(states.size() == column_state_count, "wrong column state count");
    ColumnTransitions transitions;
    for (int state = 0; state < column_state_count; ++state) {
        const auto [age, pending] = states[state];
        auto& moves = transitions[state];
        moves[White].push_back({0, false});
        if (age < 6) {
            const int next_pending = pending < 0 ? 0 : pending + 2;
            const int skip = index[age + 1][next_pending];
            moves[Black].push_back({skip, false});
            moves[Empty].push_back({skip, false});
            moves[Empty].push_back({index[age + 1][1], true});
        }
        if (pending >= 0) {
            moves[Empty].push_back({index[pending + 1][0], true});
        }
    }
    return transitions;
}

std::vector<ScanRow> possible_rows() {
    std::vector<ScanRow> rows;
    for (int prefix = 0; prefix <= 3; ++prefix) {
        for (int white_mask = 1; white_mask < (1 << (4 - prefix)); ++white_mask) {
            ScanRow row{};
            for (int column = 0; column < 3; ++column) {
                if (column < prefix) {
                    row.first_three[column] = Black;
                } else {
                    row.first_three[column] =
                        (white_mask & (1 << (column - prefix))) ? White : Empty;
                }
            }
            row.rightmost_white = (white_mask >> (3 - prefix)) & 1;
            int white_count = 0;
            for (int mask = white_mask; mask; mask >>= 1) {
                white_count += mask & 1;
            }
            row.weight = prefix - 2 * (white_count - 1);
            rows.push_back(row);
        }
    }
    return rows;
}

// The prefix used for the diagonal filter includes the endpoints reserved
// for vertical pairs. Only actual black stones contribute to the row weight.
int diagonal_type(const ScanRow& row, ColumnMove u, ColumnMove v, ColumnMove w) {
    const std::array<bool, 3> reserved = {u.endpoint, v.endpoint, w.endpoint};
    int blocked = 0;
    while (blocked < 3 && (row.first_three[blocked] == Black || reserved[blocked])) {
        ++blocked;
    }
    // A blocked prefix of length three forces a white stone in the fourth cell.
    return blocked == 3 ? row_type_count - 1 : 2 * blocked + row.rightmost_white;
}

Graph build_graph(const ColumnTransitions& vertical, const DiagonalTransitions& diagonal) {
    const auto rows = possible_rows();
    Graph graph(state_count);
    for (int source = 0; source < vertical_state_count; ++source) {
        const int a = source / (column_state_count * column_state_count);
        const int b = source / column_state_count % column_state_count;
        const int c = source % column_state_count;
        for (const auto& row : rows) {
            const auto [first, second, third] = row.first_three;
            for (auto u : vertical[a][first]) {
                for (auto v : vertical[b][second]) {
                    for (auto w : vertical[c][third]) {
                        const int type = diagonal_type(row, u, v, w);
                        const int target = (u.destination * column_state_count + v.destination) *
                                           column_state_count + w.destination;
                        for (int d = 0; d < diagonal_state_count; ++d) {
                            const int next = diagonal[d][type];
                            if (next >= 0) {
                                graph[d * vertical_state_count + source].push_back(
                                    {next * vertical_state_count + target, row.weight});
                            }
                        }
                    }
                }
            }
        }
    }
    return graph;
}

void verify_potential(const Graph& graph) {
    std::vector<int> potential(state_count, 0);
    // Sixteen relaxations produce a candidate. Its validity is checked on every edge.
    for (int step = 0; step < 16; ++step) {
        auto next = potential;
        for (int source = 0; source < state_count; ++source) {
            for (auto [destination, weight] : graph[source]) {
                next[destination] = std::max(
                    next[destination], potential[source] + weight - 2);
            }
        }
        potential.swap(next);
    }
    require(potential.front() == 0, "initial potential is nonzero");
    require(*std::max_element(potential.begin(), potential.end()) == 6,
            "unexpected maximum potential");
    for (int source = 0; source < state_count; ++source) {
        for (auto [destination, weight] : graph[source]) {
            require(weight - 2 <= potential[destination] - potential[source],
                    "potential inequality failed");
        }
    }
}

void verify_period(const Graph& graph) {
    std::vector<int> current(state_count, unreachable), at_30;
    current.front() = 0;
    std::cout << "0";
    for (int length = 1; length <= 36; ++length) {
        std::vector<int> next(state_count, unreachable);
        for (int source = 0; source < state_count; ++source) {
            if (current[source] == unreachable) {
                continue;
            }
            for (auto [destination, weight] : graph[source]) {
                next[destination] = std::max(next[destination], current[source] + weight);
            }
        }
        current.swap(next);
        std::cout << ' ' << *std::max_element(current.begin(), current.end());
        if (length == 30) {
            at_30 = current;
        }
    }
    // Compare the whole vectors, including equality of their unreachable sets.
    require(std::count(at_30.begin(), at_30.end(), unreachable) == 182205,
            "unexpected number of unreachable states at length 30");
    for (int state = 0; state < state_count; ++state) {
        const int expected = at_30[state] == unreachable ? unreachable : at_30[state] + 12;
        require(current[state] == expected, "v36 differs from v30 + 12");
    }
    std::cout << '\n';
}
}  // namespace

int main() {
    DiagonalTransitions diagonal{};
    for (auto& row : diagonal) {
        for (int& destination : row) {
            require(bool(std::cin >> destination), "missing diagonal transition");
            require(destination >= -1 && destination < diagonal_state_count,
                    "invalid diagonal destination");
        }
    }
    const auto graph = build_graph(column_transitions(), diagonal);
    verify_potential(graph);
    verify_period(graph);
}
