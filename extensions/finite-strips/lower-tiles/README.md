# Delaying a pairing on the ordinary tiles at heights twelve, fourteen and fifteen

For each opening in the table, every legal first White reply can be refuted at the indicated cutoff. Coordinates are zero-based, column first.

| Ordinary tile height | First Black move | Legal first White replies | Round cutoff excluded | Consequence |
|---:|:---:|---:|---:|:---|
| 12 | $(1,5)$ | 47 | 6 | $d(12) ≥ 7$ |
| 14 | $(1,6)$ | 55 | 7 | $d(14) ≥ 8$ |
| 15 | $(1,7)$ | 59 | 7 | $d(15) ≥ 8$ |

Recompute the three results from this directory using Python and a C++17-capable GNU compiler on the path.

```sh
python -B verify.py
```

The program rebuilds all $7h-30$ ordinary targets from coordinates and checks every first White move. It tries each legal continuation until it has found a delaying Black move against all relevant White replies or a White reply that achieves the stated deadline. A Black win ends the branch immediately. White must occupy the last vacant cell of every immediate Black threat, since such a threat already precludes a pairing.

At a complete round, the checker tests for disjoint protective pairs using the ordered vertical-window groups and bipartite matching described in [the height-thirteen note](../height13/README.md). All earlier opportunities to pair count. A pairing, once reached, survives to the cutoff by extending it to all vacant cells and using mate replies.

The additional pruning rule uses a family of targets in which distinct members share at most one cell. Take every horizontal or diagonal target without White and, in each column, a maximum collection of disjoint seven-cell windows without White. Scanning windows by starting row and always taking the earliest disjoint window finds such a collection. If its total size is $L$, any protective pairing needs at least $L$ distinct pairs. At cutoff $t$ the board contains only $2h-t$ free pairs. Each new White move hits at most four of the selected targets. With $s$ rounds remaining, discard a position if $L>2h-t+4s$. With one or two rounds remaining, one can also try every potential set of future White moves, even allowing cells already occupied by Black. If even that relaxation cannot meet the final capacity test, White cannot force a pairing within the deadline.

Transposition tables save only results computed during the run. The size limits on those tables stop new insertions and place no cutoff on unresolved game branches. To check a particular first White response separately, compile with `-DHEIGHT=12`, `-DHEIGHT=14` or `-DHEIGHT=15` and pass its cell number $4y+x$ as a command-line argument.
