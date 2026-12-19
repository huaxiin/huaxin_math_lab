# Seven-in-a-row results and verification

## Full-plane (7,8,7,7) defense

The [Lean 4 theorem](braid/lean/Plane.lean) quantifies over all legal Black moves on the integer plane. The [replay guide](braid/README.md) separates the geometric reduction and policy proof from the 36 large `native_decide` evaluations. Run `python -B extensions/braid/lean/verify.py` from the repository root for both parts. The `--core` option checks just the reduction, geometry and checker soundness.

White can simultaneously prevent a horizontal seven, a vertical eight and a seven in either diagonal direction. The [construction and proof](plane/braid.md) use 34 targets on a 4 × 9 block. Both the [initial search](plane/wedge8a.log) and the [independent replay](plane/braid-second.log) checked all [36 opening replies](plane/braid.csv). The construction leaves 16 vertical classes of ordinary sevens uncovered in each 8 × 9 period.

The [earlier (7,9,7,7) defense](plane/axial.md) uses identical rules in every translated block. The [lower bound of nine](plane/rectangles.md) applies under that restriction at fixed heights up to ten. The new construction reflects the rules in every other band.

Run `python -B extensions/plane/check.py --braid` from the repository root for the geometry and data checks. Run `python -B extensions/plane/braid_cert.py` to verify the 8,120,022-node strategy certificate without repeating the search. [Full replay instructions](plane/braid.md#验证步骤) · [Other plane results](plane/README.md) · [Five-row opening restrictions](five-row/README.md) · [Why boundary rows matter in eight-row strips](eight-row/README.md)

## The 2007 auxiliary game on a 4 × 8 tile

Csernenszky reported in 2010 that Maker wins the local Maker–Breaker game. This [independent strategy and explanation](plane/tile-2007/) gives a win in at most 16 Maker moves. Run `python -B extensions/plane/tile-2007/check_tile.py` to check the 128 geometric classes and replay every legal Breaker response. Completing a local target does not establish a seven on the plane.

## Local commitments after the first move

With the specified local obligations on a four-column, eight-row board, White can promise 11 vertical windows before Black opens or 17 after seeing the opening. The commitment concerns the portion inside the block. The [Lean proofs](contacts/lean/README.md) include both sharp bounds, the two-block capacity criterion, and the exact number of lost internal sevens in the multi-block scoring game. [Research note in Chinese](contacts/note-cn.pdf) · [Model and independent checks](contacts/README.md)

## Four-column boards

The [joint paper](../paper/complete-paper-zh.pdf) treats two questions on a four-column board. The earliest time $e(h)$ allows a favorable sequence of moves. The guaranteed time $d(h)$ requires a White reply to every Black move. The local targets are horizontal fours, both directions of diagonals spanning all four columns, and vertical sevens. A defense on this board gives a blocking strategy on the ordinary strip, where all winning lines have length seven.

## Results and evidence

| Question | Result | Verification |
| --- | --- | --- |
| How high can White defend from the empty board? | Two single-ended 14-row blocks defend the ordinary 28-row strip and all smaller heights. The 20 batches include all 489 earlier entries and 174 additional local games. | [28-row proof and replay](strip28/README.md) · [Lean reduction](strip28/Frontier.lean) |
| How soon can White guarantee pairing? | For heights 15 through 20 the upper bounds are 19, 21, 23, 25, 28 and 30. The lower bound $d(h)\ge h-10$ holds at every height. | [Combined bounds](deadlines-18/README.md) · [End strategies](seven-defense/README.md) · [Ten-row certificate](cap10/README.md) · [Adaptive sweep](pairing-supplement/lower/README.md) |
| What changes at a periodic boundary? | The least eventual height increments for $e$ and $e_{\mathrm{per}}$ are both 76, adding 40 rounds from heights 99 and 232 respectively. At heights 7 and 8 the periodic guaranteed times are 5 and 8. | [Exact formulas and finite games](pairing-supplement/README.md) · [Earlier finite witnesses](earliest-asymptotics/README.md) |
| What do the generating functions count? | The three zero-loss counts distinguish White layouts, occupied positions and positions with a pairing table. The fixed sweep has its own time sequence and a computable lower bound with least affine period 96. | [Orbit products and exact counts](manuscript-checks/README.md) · [Fixed sweep](scan-diagonal/README.md) |
| Can local defenses be repeated? | The four-row test leaves 66 oriented independent seam conditions in 18 symmetry classes. In the model with one transfer point per seam, a $14+1+14$ construction requires a defense of $J_{14}$. The $13+4+13$ bridge requires $W_{13}$. Both inputs remain open. | [Seam classification](strip28/README.md) · [One-row gluing](one-row/README.md) |
| How do the results extend to other boards? | Ordinary rectangular positions have area-dependent counts. The strengthened four-row game has a separate interval criterion and an exact recurrence. | [Rectangles](ordinary-seven/README.md) · [Horizontal intervals](horizontal-series/README.md) |

The [finite-strip certificates](finite-strips/README.md) retain the original strategies at heights 12–16. The [growth arguments](pairing-growth/README.md) include the earlier 36-row attack, and the [unsigned potential](linear-bound/README.md) gives the intermediate lower bound $h-15$. The [restricted seam games](seams/README.md) study shared pairs and four-row bridges. Each directory documents the assumptions and commands needed for its own checks.

## Restricted defenses and boundary constructions

- The [eleven-row certificate](deadlines-22/README.md) completes an independent derivation of upper bounds 38 and 42 for heights 21 and 22. It reads the [ten-row parts](cap10/README.md) from the sibling directory. Adding taller end blocks gives the combined bounds 37 and 39.
- The [interval, endpoint and local response models](signals/README.md) include a seven-row threshold under endpoint sharing. The [line certificates](two-lines/README.md) cover additional local groups and obstructions.
- The [predetermined-reply tests](first-replies/README.md) measure how many sites need different response directions. A [two-choice forecast](twochoices-13/README.md) can be forced to fail in eight rounds in a sufficiently large empty rectangle.
- [Minimal exterior frames](frames/README.md) realize four-column targets as residual seven-in-a-row targets. The [frontier calculations](frontier/README.md) compare boundary conditions up to nine free rows.

## The 27-row strategy and the earlier prescribed reply

The 27-row proof chooses a cut after the first move in each four-column group. It covers all 108 opening squares and certifies the thirteen-row end block. The 28-row construction uses a fixed central cut and reuses the underlying local games. [27-row replay](strip27/README.md) · [Opening table](strip27/openings.csv) · [Lean theorem](strip27/Witness.lean)

The earlier calculation fixes Black $(1,13)$ and White $(2,13)$, with zero-based column and row coordinates. The first construction handles 52 of 106 possible second Black moves. Varying the cut by column and diagonal direction adds 24, bringing the total to **76 of 106** for this reply. The complete strategy answers that same first move with White $(2,12)$ and covers every continuation. [Prescribed opening](opening/seams/README.md) · [Proof and list of second moves](proof-zh.txt)

The earlier deletion certificates also determine a transversal number on 23 central lines. There are 142 removable pairs, with minimum vertex cover 16. Exactly five seven-element sets avoid all these pairs. A four-row defense covers the complement of the all-horizontal set, and a seven-row certificate and its reflections handle the four others. Including these five sets as additional hyperedges gives transversal number **17**. Six horizontal lines form an independent set, and every set of seven now contains a hyperedge. [Deletion proof](proof-zh.txt) · [Verification](opening/verify_support17.py)

The paragraph following Conjecture III.2 in Czifra et al. reports a defense when the attacker is restricted to the first thirteen columns of a single-ended auxiliary board. Their public solver defaults to a four-by-ten board and constructs two-ended targets. The historical opening proofs used the reported single-ended result. The `strip27/` certificates now supply the finite premise independently. [Czifra et al., section III](https://arxiv.org/html/2107.05363v1#S3) · [Board dimensions](https://github.com/dczifra/proving_gobang_public/blob/830df79f2c2f8b64b5a3636371b7b71c68983e0a/include/common.h#L14-L17) · [Target generator](https://github.com/dczifra/proving_gobang_public/blob/830df79f2c2f8b64b5a3636371b7b71c68983e0a/src/heuristic.cpp#L180-L206)

## Periodically forbidden cells

For the infinite four-column board, specify squares that Black may never occupy. For example, forbid column 1 in rows congruent to 0 modulo 8. White can then defend forever, while 31 of every 32 squares remain available to Black. The notes also give the outer-column pattern, the extension to inner-column gaps of length 7 or 8, and the deduction for the plane under the stated restrictions. [Local strategy and certificate reductions (Chinese)](period8/proof-zh.txt)

## Replay the prescribed opening and the restricted games

Use Python 3.10 or later and a 64-bit GNU C++ compiler with C++17 support available as `g++` on your path. Run these commands in this directory. Each script builds its checker in a temporary directory. The largest unpacked certificate in this group is about 105 MB.

```sh
python -B opening/verify_opening.py
python -B opening/seams/verify_h27.py
python -B opening/verify_support.py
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
