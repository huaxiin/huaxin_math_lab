# Height thirteen

On the ordinary four-column, thirteen-row tile, Black can prevent White from guaranteeing a protective pairing by the end of round six. Thus $d(13) ≥ 7$. The cap construction gives $d(13) ≤ 16$. A round consists of a Black move and its White reply. A protective pairing consists of disjoint pairs of empty cells, with a whole pair in every target that is still free of White stones.

## Reproduction

From this directory, run the following with Python 3.10 or later and a C++17-capable `g++` on the path.

```sh
python -B verify13.py
```

This command runs both six-round checks, checks the specified seven-round first replies, then verifies the cap lower bounds and the deterministic seven-row rule. The six- and seven-row upper-bound certificates are stored once in the parent directory. To replay their joint pairing and hitting deadlines, run the following from this directory.

```sh
python -B ../verify_12_15.py
```

## Ordinary tile

Black opens at $(1,6)$, using zero-based column and row coordinates. The exact checker `verify_lower13.cpp` considers all 51 first White replies at cutoff six. After any complete round, each live horizontal or diagonal target needs its own pair of empty cells. A pair in a fixed column can cover a consecutive group of surviving seven-cell windows, in order of starting row. Any cover can be converted to such groups by assigning the first unassigned window to a pair and then assigning to it all following windows through the last it covers. The checker enumerates the group boundaries and uses bipartite matching to allocate two distinct cells per group or transverse target. This tests for a pairing at every round at which White could stop. The game recursion rules out immediate Black wins and requires White to answer each single-cell threat.

The independent checker `verify_lower13_count.cpp` gives White a more permissive stopping test. It first reserves forced pairs. It then counts the private pairs needed by the remaining transverse targets and the minimum number needed in each column. Even with this relaxation White cannot guarantee stopping by round six.

At cutoff seven the checker eliminates 23 specified first White replies after the same Black opening. Reflection in the central row gives 45 excluded replies. The six remaining cells are $(1,3),(3,4),(2,6),(3,6),(3,8),(1,9)$. This restriction on a possible seven-round policy leaves $d(13) ≥ 7$ as the unconditional lower bound established by these checks.

## Strengthened end blocks

Each cap also protects the four near-seam column segments of length four and three short diagonal segments. The upper certificates give a single local policy on each cap, with persistent pairing and complete-hitting deadlines $(5,10)$ at height six and $(6,11)$ at height seven. The combined ordinary tile can pair by round $\max(5+11,6+10)=16$. The script `verify_cap_lower.py` checks that Black can prevent a four-round guarantee at height six and a five-round guarantee at height seven. This determines the optimal pairing times **on the strengthened caps**, five and six respectively.

The separate strategy in `verify_degree_rule.py` chooses White's reply from the current residual targets, with no precalculated reply table. It discards targets containing smaller ones. When a target contains two cells private to it, it reserves a pair of private cells and removes the target. When a two-cell target has just one private cell, it may reserve that pair and delete the shared cell from every remaining target. The checker rejects a candidate producing intersecting two-cell residuals or a residual of size at most one. Black moves on reserved pairs receive mate replies.

Among the candidate White moves, it first takes an immediate pairing if available. Otherwise it minimizes the number of unmatched slots when each target requests two distinct cells. Ties favor the largest maximum cell degree, then the smallest White cell index. The checker explores all 9,449 active Black choices at 474 nonterminal residual families on the seven-row cap. Its longest path contains five **active** Black moves. A Black move into a previously reserved pair uses a real round without advancing this path.

Two seven-row caps with their strengthened ends at the common seam defend height fourteen. To obtain the qualitative defense at height thirteen, simulate the same cap on the side missing its outermost row. If a prescribed White reply lies in the omitted row or on an extra real White stone, record that reply virtually and play a spare real empty cell. On the retained cells the real White stones then contain all virtual White stones; every surviving target still has protection. The script checks the corresponding target inclusions at both heights.
