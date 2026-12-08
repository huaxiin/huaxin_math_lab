# Pairing deadlines in seven-in-a-row on strips

**Electronic supplementary material 1**

Dunxing Cao  
School of Computer Science and Engineering, School of Software, and School of Artificial Intelligence, Southeast University, Nanjing, China

The archive contains the Lean proofs, ten finite certificates, build and audit files, and a separate Python enumeration. Coordinates in the four-column game use cell number `4*y+x`, with the bottom left cell numbered 0.

## Reproduce the proofs

Install Python 3 and the Lean distribution named in `lean-toolchain`, including its C compiler driver `leanc`. No third-party Python package or Lean library is required. With elan available, the commands from the extracted directory are

```sh
elan toolchain install leanprover/lean4:v4.34.0-rc2
python verify.py
```

If the Python executable is called `python3` on your system, use that name. A local Lean installation can be supplied with `python verify.py --lean /path/to/lean`. The script enforces the pinned version and builds in a fresh temporary directory. Successful completion ends with

```text
Verified 28 stages (all).
```

`build.json` gives the dependency order. The full run includes one shared checker library and 27 Lean modules. The shorter runs `python verify.py --main-only` and `python verify.py --depths` select the strip results and the local deadline results, respectively. A full rebuild was tested on Windows. `build-log.txt` records that run, including the printed axiom dependencies. The local installation path has been removed from its first line.

## Results and entry points

| Article result | Lean declaration or source | Scope |
| --- | --- | --- |
| Strip draw for heights 1 through 11 | `SevenPaper.strip_draw` in `Main.lean` | Weak defensive strategy and non-losing strategies for both seats under the strong rules. |
| Finite rectangles | `SevenPaper.rectangle_defense` in `Main.lean` | Defender's strategy when either side has length at most 11, including exhaustion immediately after an attacking move. |
| Worst-case local deadline | `SevenDepth.allDepths` in `Depths.lean` | The equivalence between feasibility at a given round budget and the computed threshold, for both partial and complete pairings. |
| Earliest local examples | `SevenEarly.earliest7` through `earliest10` in `EarlyLeaves.lean`; `SevenPaper.example_pairing` in `PaperData.lean` | Kernel checks of the explicit witnesses. The four smaller examples include a replay of all moves. The height-eleven theorem checks the final pairing for the displayed position. The paper supplies the general counting lower bound for the earliest attainable time. |
| Three-stone rigidity for height 11 | `SevenRigidity.three_cover_rigid` in `Rigidity11.lean` | A partial protecting pairing with three distinct defensive stones and at most 38 free cells forces one of four defensive masks. The paper obtains realizability of all four by reflection of an explicit witness. |
| Obstruction to a single global pairing | `StripObstruction.legal_sevens`, `distinct_masks`, `intersections_at_most_one_bit`, `capacity` in `StripObstruction.lean` | Kernel checks for the 100 segments and their intersections inside the 196-cell rectangle. Translation to a fresh rectangle in the infinite strip and the pigeonhole argument are given in the paper. |

`UpperDefs.lean` defines the goals and checks an attacker victory before permitting a defender reply. `SevenUpper.run_sound` in `Upper.lean` converts acceptance of an upper certificate to a defensive strategy for the stated deadline. The lower certificates specify one attacking move at each continuing node and range over every legal defensive reply. `LinksLower.lean`, `Adverse.lean` and `HallProbe.lean` justify the counting and replay steps used for these lower bounds. The paper also gives direct proofs for restriction of height and the forced vertical pair in the displayed height-eleven example.

## Auditing the computation

The larger certificate evaluations and the enumeration of defensive triples use Lean's `native_decide`. Consequently the trusted base for those results includes native evaluation and the pinned compiler toolchain. `#print axioms` entries in `build-log.txt` identify the native-evaluation dependencies. The driver checks for unfinished-proof warnings and the `sorryAx` placeholder. The explicit pair witnesses in `EarlyLeaves.lean` and the displayed height-eleven pairing are checked with `decide +kernel`.

`data/h7.dat` through `data/h11.dat` contain the checked upper trees. `data/hall8.txt` and `data/hall9.txt` contain the two lower trees with subset witnesses. `data/simple7.txt`, `simple10.txt`, and `simple11.txt` contain the remaining lower trees. The certificate generators propose witnesses; soundness comes from the Lean checkers.

### Independent count of third-round positions

From the extracted directory run

```sh
python check_three_rounds.py
```

This computation uses Python 3.8 or later and its standard library. It runs separately from the 28 Lean build stages and reads no search tree. The checker constructs the 47 targets directly. It visits all 13,244 three-element Breaker sets, and for each of the four possible supports tests all 10,660 disjoint three-element Maker sets. Once the common pair for the five surviving vertical windows is chosen, bipartite matching assigns two distinct free endpoints to each of the 18 remaining targets.

The run found 9,677 feasible Maker sets for each of the four Breaker supports, hence 38,708 distinct positions. A position records the two sets of occupied cells, ignoring the order of the moves. The script also checks that cells 18 and 26 are the only possible vertical pair in the displayed example. The output is recorded in `enumeration-log.txt`.

### Optional regeneration

The ten proof inputs can also be rebuilt from the supplied smaller tree representations. This optional operation uses Python 3.10 or later and Node.js. Run the following commands from the extracted directory with a fresh `work` subdirectory.

```sh
python tools/normalize.py tools/upper-inputs work/normalized
python tools/prepare_upper.py work/normalized work/data 7 8 9 10 11
python tools/prepare_lower.py tools/lower_moves.json.gz work/data
node tools/make_hall.mjs tools/lower_moves.json.gz work/data
```

`normalize.py` uses the supplied height-nine search and normalizes the four other upper trees. During preparation, all ten regenerated files matched the published contents of `data` byte for byte. `SHA256SUMS.txt` records the SHA-256 digest of every archive entry other than the manifest itself. Systems with GNU coreutils can verify the extracted archive with `sha256sum -c SHA256SUMS.txt` in this directory.
