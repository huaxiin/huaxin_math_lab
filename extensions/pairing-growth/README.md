# How the pairing time grows with height

On the ordinary four-column tile $T_h$, Black tries to complete a horizontal four, a diagonal four across the four columns, or a vertical seven. A round consists of a Black move and a White reply. A **protected pairing** is a matching of empty cells such that every target still disjoint from White contains both endpoints of one matched pair.

Let $e(h)$ be the earliest round at which **some legal play** from the empty tile admits a protected pairing. Let $d(h)$ be the earliest round by which **White can force** a protected pairing against every Black continuation. We set $d(h)=+\infty$ when White has no such strategy.

## Favorable play

For every $h\ge 20$,

$$
\left\lceil\frac{10h-54}{19}\right\rceil
\le e(h)\le
\left\lfloor\frac{10h}{19}\right\rfloor .
$$

In particular, $e(h)/h\to 10/19$. A 76-row periodic pattern supplies the upper bound. Each period contains 40 White cells, 112 disjoint pairs and 40 cells available to Black. The lower bound counts the cells needed to cover the transverse and vertical targets, including the loss at the ends of a finite tile. Two subsequences attain explicit values for every $k\ge0$,

$$
e(12+76k)=4+40k,\qquad e(36+76k)=17+40k .
$$

The periodic pattern, finite cropping argument and exact values for heights 17 through 45 are recorded in the [finite and periodic results](period/裁剪与有限值.txt). The [boundary argument](boundary/exact76/七十六周期精确首配与十行端部引理.txt) proves the stronger lower bound and explains the insertion of periods into the 112-row witness.

## Forced defense

The first height at which a favorable history can be faster than a forced defense is eight. In fact $d(h)>e(h)$ for **every** $h\ge8$. At height 36, $e(36)=17$. The two-ended sweep here proves $d(36)\ge22$ and the newer adaptive attack raises this to $d(36)\ge26$. The existence of a defense from the empty $T_{36}$ is open in these results.

For each positive integer $m$, a Black strategy on disjoint 36-row regions gives $d(36m)\ge22m-1$. The certificate handles locally unbalanced move counts when play switches regions. By height monotonicity,

$$
\liminf_{h\to\infty}\frac{d(h)}h\ge\frac{11}{18},
\qquad
\liminf_{h\to\infty}\frac{d(h)-e(h)}h\ge\frac{29}{342}.
$$

The [joint scan bound](../scan-diagonal/README.md) proves $1042/1665$ even for a fixed scan. The [adaptive attack](../pairing-supplement/lower/README.md) gives $d(h)\ge h-10$, hence limit inferior bounds of $1$ and $9/19$ respectively. These inequalities use the extended-real convention for $d$. See the [21-round obstruction](attack/双端扫行的二十一轮排除.txt), [amplification proof](attack/从三十六行放大到任意高度.txt) and [overview of all height ranges](从三十六行到任意高度.txt).

## Generating functions

- $E(z)=\sum_{h\ge1} e(h)z^h$ is rational. The graph of $e$ is definable in Presburger arithmetic using the finite set of possible offsets to a partner. The bounded integer error $\lfloor10h/19\rfloor-e(h)$ is therefore eventually periodic. Sections 7–9 of the [joint paper](../../paper/complete-paper-zh.pdf) give the reduced denominator $(1-z)(1-z^{76})$ and the least shift $e(h+76)=e(h)+40$ starting exactly at $h=99$. For periodic boundaries the least shift is the same and starts at 232. Section 17 classifies all arithmetic subsequences. [Exact formulas and certificates](../pairing-supplement/README.md) · [Proof](period/最早时限母函数有理.txt)
- For a fixed number of rounds $t$, let $a(h,t)$ count distinct initial configurations on $T_h$ with Black next to move, no previously completed Black target, and a White strategy to reach a protected pairing within $t$ rounds. The initial Black and White counts may be arbitrary. Then $A_t(z)=\sum_{h\ge1}a(h,t)z^h$ is rational by a finite-automaton construction. Multiple pairings for one position count only once. [Proof and conventions](period/固定轮数的母函数.txt)

It is open here whether all forced deadlines $d(h)$ are finite. If they are, the rationality of $\sum_{h\ge1}d(h)z^h$ is a further open question.

## Reproduce the finite checks

From this directory, run the following command with Python 3.10 or newer. All Python checks use the standard library. The two 36-row strategy checks enumerate millions of prefixes and take longer than the board certificates.

```sh
python -B verify.py
```

The two finite Lean checks use the repository's Lean 4.34.0-rc2 toolchain.

```sh
lean extremal/Period76.lean
lean prior/AlternatingSweep.lean
```

The Lean files check the finite periodic table and alternating sweep calculations using native evaluation where indicated in their source. The Python scripts recompute finite witnesses and bounds. The passages from these checks to arbitrary heights, and the generating-function arguments, are mathematical proofs in the linked notes. Earlier finite-height inputs are recorded in the [archived paper](https://doi.org/10.5281/zenodo.24989557).
