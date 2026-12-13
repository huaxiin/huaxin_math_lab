# Pairing deadlines on four-column tiles of heights 12–16

Black moves first. One completed round consists of a Black move and a White reply in the tile. A protective pairing uses disjoint pairs of vacant cells. Every horizontal four, diagonal four or vertical seven that has no White stone must contain a pair.

| Height | Earliest attainable round | Bounds from this certificate set | Worst case of the specified two-cap strategy |
| ---: | ---: | :---: | ---: |
| 12 | 4 | 7–15 | 15 |
| 13 | 5 | 7–16 | 16 |
| 14 | 6 | 8–17 | 17 |
| 15 | 6 | 8–20 | 20 |
| 16 | 6 | 10–23 | 23 |

The historical bounds here allow White to choose any safe strategy. Combining the newer certificates gives intervals 7–14, 7–15, 8–17, 8–19 and 10–21 for heights 12 to 16. [Combined bounds](../deadlines-18/README.md) The last column fixes the two-cap strategy described in the paper. Its maximum is attained on an explicit play at every height. See the [archived English paper](https://github.com/huaxiin/huaxin_math_lab/blob/c73ec04d843e0773911908eeae6573dd16de6427/paper/paper-en.pdf) or [中文论文](../../paper/complete-paper-zh.pdf) for the proofs.

## Run the checks

From this directory, use Python 3.10 or newer and a 64-bit GNU C++ compiler with C++17 support available as `g++`. The scripts use the Python standard library. They compile the C++ checkers and unpack the certificates in temporary directories.

```sh
python -B earliest/verify.py
python -B earliest/verify_four_round_count.py
python -B verify_12_15.py
python -B lower-tiles/verify.py
python -B height13/verify13.py
python -B verify16.py
```

- **Earliest pairing.** The five JSON files in `earliest/` give complete legal plays and matchings. The four-White-stone check at height 13 examines all 270,725 sets. The paper also gives a short counting proof.
- **Upper bounds and plays attaining them.** The six-, seven- and eight-row cap certificates have joint deadlines of (5,10), (6,11) and (9,14). The first entry bounds the start of persistent pairability, and the second bounds the time until all targets have been hit. `verify_12_15.py` also runs [the four worst-case trace checks](verify_join_traces.py) and verifies the height-15 opening improvement. `verify16.py` checks both eight-row trees, the three 22-round traces and the opening counts. At height 15 at least 2,744 of 3,480 ordered initial Black move pairs permit a 19-round guarantee. At height 16 at least 3,328 of 3,968 permit a 22-round guarantee.
- **Adversarial lower bounds.** [The checks for heights 12, 14 and 15](lower-tiles/README.md) and [the height-13 checks](height13/README.md) start from a fixed Black opening and consider every legal first White reply. At height 16 the opening is (1,7). The [Black policy](black-policy.tsv) prescribes moves without storing game outcomes. Replaying it checks all 63 first White replies and excludes a nine-round guarantee. An independent run without move hints made 87,895,561 position tests. [Details in Chinese](lower-proof-zh.txt)
- **Sharpness at height 16.** In [the four-goal example](trace22-short.json), four live goals need four separate pairs but have only seven candidate cells at round 22. [The interleaved example](trace22-online.json) also attains the worst case against the specified opening-dependent strategy.

At height 12, a second calculation using an exact matching test without the capacity pruning is available in [verify12_independent.cpp](lower-tiles/verify12_independent.cpp). Its six-round run from (1,5) made 17,871,798 position tests.

## Lean

Use the version pinned in [the original Lean project](../../lean/lean-toolchain). These two files use Lean's bundled library, and can each be checked directly from this directory.

```sh
elan run leanprover/lean4:v4.34.0-rc2 lean StripBounds.lean
elan run leanprover/lean4:v4.34.0-rc2 lean earliest/EarliestBoards.lean
```

[StripBounds.lean](StripBounds.lean) checks the target coverage for all five cuts, proves the arithmetic implication for the two local deadlines, and checks that specified surviving goals in the penultimate positions admit no matching. [EarliestBoards.lean](earliest/EarliestBoards.lean) checks the five favorable histories and their matchings by kernel reduction. The large cap trees, the Black strategies for the minimax lower bounds, and agreement of every move with the fixed strategies in the worst-case plays are checked by the Python and C++ programs above. The full small-height project and its separate replay instructions are in [lean/](../../lean/README.md).
