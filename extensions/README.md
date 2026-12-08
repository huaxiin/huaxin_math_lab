# Height 27 and periodic eight-row defenses

These follow-up results concern a four-column Maker–Breaker board. Coordinates are zero-based, with the column first. Black moves first and wins by occupying a horizontal four, a four-cell diagonal spanning the columns, or a vertical seven. White wins a finite board by preventing all these targets and defends an infinite board by preventing them indefinitely. The [Chinese proof notes](proof-zh.txt) give the arguments and the complete list of covered second moves.

On the ordinary board of height 27, fix the opening Black (1,13), White (2,13). The certificates give a defense for 52 of the 106 legal second moves by Black. The other 54 are unclassified by this calculation. The argument uses the published single-ended height-13 auxiliary result for initially empty end blocks. The replay independently checks the occupied blocks and the geometry of the decomposition. [Czifra et al., section III](https://arxiv.org/html/2107.05363v1#S3.p15)

For the infinite four-column board, specify squares that Black may never occupy. For example, forbid column 1 in rows congruent to 0 modulo 8. White can then defend forever, while 31 of every 32 squares remain available to Black. The notes also give the outer-column pattern, the extension to inner-column gaps of length 7 or 8, and the deduction for the plane under the stated restrictions. [Local strategy and certificate reductions (Chinese)](period8/proof-zh.txt)

## Replay

Use Python 3.10 or later and a 64-bit GNU C++ compiler with C++17 support available as `g++` on your path. Run these commands in this directory. Each script builds its checker in a temporary directory. The largest unpacked certificate is about 105 MB.

```sh
python -B opening/verify_opening.py
python -B opening/verify_support.py
python -B period8/verify_period8.py
python -B verify_extensions.py
```

| Script | Expected result |
| --- | --- |
| `opening/verify_opening.py` | 52 second moves, 27 local games, 88,331 proof nodes, and 1,203,326 branches. Also checks both four-row cuts by minimax. |
| `opening/verify_support.py` | 142 pairs of exceptions among 23 possible winning lines. Their graph has minimum vertex cover 16. |
| `period8/verify_period8.py` | Two eight-row strategies with 8,361,222 and 16,102,748 branches respectively. |
| `verify_extensions.py` | All eight adjacent block-length triples for lengths 7 and 8, and 1,310,918 branches for the seven-row block. |

These scripts replay computer-assisted certificates. The mathematical reductions from the original games to the local certificate checks are described in the proof notes. The extensions have no Lean formalization in this release.
