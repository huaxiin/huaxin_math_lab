# Seven-in-a-row research supplements

The ordinary four-column boards of heights 12–16 and their Lean and computational certificates are documented in the [finite-strip supplement](finite-strips/README.md).

The December 10 supplements give [updated finite deadlines, endgames and reproducible strategy trees](deadlines-18/README.md), and [asymptotic results for earliest and guaranteed pairing times](pairing-growth/README.md). The [seam supplement](seams/README.md) covers shared pairs at a horizontal cut and four-row bridges in the restricted game. The archived manuscript and its original height 12–16 certificates are cited above.

## Current results and working notes

- [Ordinary strips through height 28](strip28/README.md) and [the one-row gluing criterion](one-row/README.md). The general 29-row problem remains open in this work.
- [Four-column pairing deadlines through height 22](deadlines-22/README.md). Keep [the C10 parts](cap10/README.md) in their original directory.
- [Interval games, endpoint gluing and local response rules](signals/README.md). The upper bound of seven rows applies only to the specified endpoint model.
- [Single-line and two-line rules](two-lines/README.md), [predetermined replies](first-replies/README.md) and [the two-choice obstruction](twochoices-13/README.md).
- [Minimal frames and counting](frames/README.md) and [finite boundary experiments](frontier/README.md).

## Earlier 27-row defense

[Proof with diagrams (Chinese)](strip27/strip27.pdf) · [Replay instructions](strip27/README.md) · [Opening table](strip27/openings.csv) · [Lean theorem](strip27/Witness.lean)

The new defense chooses a cut after the first move in each four-column group. It covers all 108 opening squares and permits arbitrary subsequent play. It independently certifies the thirteen-row end block. The earlier paragraphs below describe a prescribed first response, which need not agree with the new strategy.

## Earlier height-27 calculations and periodic eight-row defenses

These follow-up results concern a four-column Maker–Breaker board. Coordinates are zero-based, with the column first. Black moves first and wins by occupying a horizontal four, a four-cell diagonal spanning the columns, or a vertical seven. White wins a finite board by preventing all these targets and defends an infinite board by preventing them indefinitely. The [Chinese proof notes](proof-zh.txt) give the arguments and the complete list of covered second moves.

On the ordinary board of height 27, fix the opening Black (1,13), White (2,13). The first construction covers 52 of the 106 legal second moves by Black. Allowing the division of crossing targets to vary by column and diagonal direction adds 24, for a total of **76 of 106**. The remaining 30 moves are open in this calculation. The proofs use Czifra et al.'s reported result on the first thirteen columns of the single-ended auxiliary board for initially empty end blocks. The replay checks the occupied blocks and the geometry of each decomposition. [New opening certificates](opening/seams/README.md) · [Czifra et al., section III](https://arxiv.org/html/2107.05363v1#S3)

Under the same end-block assumption, any Black strategy that wins from the empty height-27 board must be able to complete **at least 17 of 23** specified central lines across its possible terminal positions. To see this, consider the seven central lines the strategy would omit if at most sixteen could occur. The earlier 142 pairwise constraints leave just five possible seven-element sets. A four-row defense excludes the all-horizontal set. A seven-row certificate and its reflections exclude the other four. This necessary condition concerns different plays of one strategy. The earlier calculation did not determine the value of the empty board. [Proof and list of lines (Chinese)](proof-zh.txt)

The paragraph following Conjecture III.2 reports the restricted first-thirteen-columns result. The paper gives no proof tree or node count for that instance. The authors' public solver defaults to a four-by-ten board and constructs the two-ended target family. We did not locate a stored single-ended thirteen-column certificate in that repository. The local replays here therefore take the empty end-block defense as an external input. [Board dimensions](https://github.com/dczifra/proving_gobang_public/blob/830df79f2c2f8b64b5a3636371b7b71c68983e0a/include/common.h#L14-L17) · [Target generator](https://github.com/dczifra/proving_gobang_public/blob/830df79f2c2f8b64b5a3636371b7b71c68983e0a/src/heuristic.cpp#L180-L206)

For the infinite four-column board, specify squares that Black may never occupy. For example, forbid column 1 in rows congruent to 0 modulo 8. White can then defend forever, while 31 of every 32 squares remain available to Black. The notes also give the outer-column pattern, the extension to inner-column gaps of length 7 or 8, and the deduction for the plane under the stated restrictions. [Local strategy and certificate reductions (Chinese)](period8/proof-zh.txt)

## Replay

Use Python 3.10 or later and a 64-bit GNU C++ compiler with C++17 support available as `g++` on your path. Run these commands in this directory. Each script builds its checker in a temporary directory. The largest unpacked certificate is about 105 MB.

```sh
python -B opening/verify_opening.py
python -B opening/seams/verify_h27.py
python -B opening/verify_support17.py
python -B period8/verify_period8.py
python -B verify_extensions.py
```

| Script | Expected result |
| --- | --- |
| `opening/verify_opening.py` | 52 second moves, 27 local games, 88,331 proof nodes, and 1,203,326 branches. Also checks both four-row cuts by minimax. |
| `opening/seams/verify_h27.py` | 24 additional second moves, 19 local games, 93,185 proof nodes, and 1,320,198 branches. |
| `opening/verify_support.py` | 142 pairs of exceptions among 23 possible winning lines. Their graph has minimum vertex cover 16. |
| `opening/verify_support17.py` | Replays the 142 pairwise constraints above, classifies the five independent sets of size seven, and checks both additional defenses. The seven-row certificate has 21,030 nodes and 308,936 branches. |
| `period8/verify_period8.py` | Two eight-row strategies with 8,361,222 and 16,102,748 branches respectively. |
| `verify_extensions.py` | All eight adjacent block-length triples for lengths 7 and 8, and 1,310,918 branches for the seven-row block. |

These scripts replay computer-assisted certificates. The mathematical reductions from the original games to the local certificate checks are described in the proof notes. The height-27 and periodic-defense checks described in this section use Python and C++.
