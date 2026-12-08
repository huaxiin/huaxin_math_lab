# Height 27 after the first two Black moves

Fix Black's first stone at `(1,13)` and White's reply at `(2,13)` on the four-column tile. The coordinates start at zero. The following second moves by Black each admit a White reply and a subsequent defense, conditional on the published one-ended, first-thirteen-columns result used for the empty end blocks. The table gives the Black columns in the lower half. Reflecting both players' later moves by `(x,y) ↦ (x,26−y)` gives twelve more cases, since the first two stones lie on the reflection axis. These 24 cases and the 52 covered by the [original verifier](../verify_opening.py) give 76 of the 106 legal second moves. Thirty remain unclassified by these constructions. [Czifra et al., Section III following Conjecture III.2](https://arxiv.org/html/2107.05363v1#S3)

| Black's second row | Black's second column |
| --- | --- |
| 3 | 1, 2 |
| 4 | 3 |
| 5 | 0, 3 |
| 6 | 0, 1, 2, 3 |
| 7 | 1, 3 |
| 8 | 3 |

## Proof

Rows 0–6, 7–13 and 14–26 form three disjoint blocks. After seeing Black's second move, White makes the reply in [responses.json](responses.json). To each of the 159 original targets we assign a subset lying entirely in a single block. Blocking each assigned subset suffices to block its original target.

1. The initially empty upper block receives ordinary targets and the seven extra targets at its lower end, in the reflected orientation recorded in the file. The published single-ended result supplies a defense there. Any original target containing one of these subsets is already accounted for.
2. For each remaining target, take its intersections with the lower and middle blocks. If just one is nonempty, assign it there. For a vertical seven crossing this boundary, take the lower intersection when its size reaches the threshold for that particular column. Otherwise take the middle intersection. For a diagonal crossing the boundary, take the larger intersection. At a two–two split use the recorded choice for that slope. These decisions may depend on Black's second move. The verifier checks that the assigned subsets are nonempty.
3. On each of the lower and middle blocks, drop targets touching an existing White stone and remove existing Black stones from the surviving targets. The published trees give defensive replies on those residual families. If a lower block contains no Black stone and all its assigned targets contain a one-ended target facing the middle, the verifier uses the same published end-block result instead. This only requires at most thirteen rows in that block. Extra friendly stones can only help.

After the recorded reply, White follows the local defense of the block where Black moves. Each board is simulated separately. A prescribed virtual reply already occupied by an extra real White stone can be recorded and replaced by any vacancy on the real board. A move in cells outside the remaining targets can likewise be answered by a spare real move. Thus all virtual White stones remain covered by real White stones, and every real Black attack on the remaining targets is a legal attack in its local simulation. If Black takes the last vacancy, safety is checked on that move. This proves the stated defense for each opening.

## Replay

From the repository root run both commands with Python 3.10 or later and a C++17 compiler available as `g++`.

```sh
python -B extensions/opening/verify_opening.py
python -B extensions/opening/seams/verify_h27.py
```

The second command reconstructs all assigned subsets from their coordinates, checks disjointness from the original list of 52 moves and replays 19 supplementary local games with the [existing independent C++ checker](../../period8/check_period8.cpp). They have 93,185 proof nodes and 1,320,198 Black branches. The first-thirteen-columns defense for an empty end block enters as an external premise. These files certify the occupied local games and check the geometric reduction.

Each record lists the second Black move, second White move, lower cut, upper cut, orientation of the upper end block, four vertical thresholds in column order, and a two-bit choice for tied diagonals. A set low bit assigns the negative slope to the lower block, and a set high bit assigns the positive slope there.
