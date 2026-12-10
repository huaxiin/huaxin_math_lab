# Horizontal cuts and local defensive assignments

## Ordinary four-column tiles

In a position that already admits a protective matching, cut between rows $s-1$ and $s$. Assign each live target to the lower side if its original midpoint is below row $s$, and to the upper side otherwise. A pair is *shared* when it is assigned at least one target on each side. There is always an assignment using **at most three shared pairs in total**, with at most one in any column. A legal position on $4\times20$ requires all three even after duplicate and redundant residual goals are discarded. This theorem concerns the matching in a given position and counts pairs used by both sides. A pair dedicated to one side may also have its endpoints near the cut. [中文证明与棋位](shared/proof-zh.txt)

Only vertical sevens can share two cells. In one column a vertical pair protects an interval of possible centre rows, so the extremal intervals can take over all tasks below and above the cut. If all four columns could share a pair, eight consecutive rows would contain no White stone. Seven of those rows already contain fifteen horizontal or diagonal targets; they need thirty distinct endpoints among only twenty-eight cells.

## The four-column game with forbidden squares for Black

For the twelve reflected versions of the archived seven- and eight-row templates, **54 of the 144 ordered two-block interfaces** cover every reachable target using the existing local target families and just the original forbidden squares. The other interfaces leave at least one target outside this direct coverage test. For the two inward-facing forbidden squares in columns 1 or 2, one can insert four rows in which Black may play anywhere. On these four rows the residual local game has an **exact worst-case pairing time of three local rounds for equal forbidden columns, and five for distinct forbidden columns**. The sixteen combinations of outer heights and columns give three distinct central goal families. [中文证明与接缝判据](restricted/proof-zh.txt)

## Reproduction

From the repository root, with Python 3.10 or newer, run

```sh
python -B extensions/seams/verify.py
```

The checker rebuilds the equality examples, compares the cut algorithm with whole-board matching on 5,652 positions derived from the archived height-16 traces, and checks all 16,384 goal-family combinations in a two-port model. It then reconstructs the forbidden-square interfaces and exhausts the four-row bridge games. To also replay the archived component strategy trees, install a C++17-capable `g++` and append `--templates`. On Windows, `py` can be used in place of `python`.

The following Lean files check the interval-extrema lemma, the finite state counts, the eight-row counting obstruction and the height-20 sharpness witness. The general geometric argument is in the proof note. The forbidden-square interface classification and bridge minimax use Python.

```sh
elan run leanprover/lean4:v4.34.0-rc2 lean extensions/seams/shared/ColumnBoundary.lean
elan run leanprover/lean4:v4.34.0-rc2 lean extensions/seams/shared/SharpThree.lean
```
