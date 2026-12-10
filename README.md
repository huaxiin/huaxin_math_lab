# 七子棋条带上的配对防守时限

归档论文 **Pairing deadlines in seven-in-a-row on strips** · 曹敦行（Dunxing Cao） · 东南大学（Southeast University）

[Zenodo 归档论文与附件](https://doi.org/10.5281/zenodo.24989557) · [中文论文](paper/paper-zh.pdf) · [English manuscript](paper/paper-en.pdf) · [arXiv 英文源稿包](paper/arxiv-source.zip) · [高度 1–11 的 Lean 证明](lean/README.md) · [高度 12–16 的 Lean 文件与策略证书](extensions/finite-strips/README.md) · [后续研究](extensions/README.md)

把横向无限的七子棋条带分成若干四列宽的小块。黑方每走一手，白方应一手，合为一轮。白方想尽快取得一张配对表，让每个尚未被白子挡住的局部目标都含有一整对空格。此后黑方占一端，白方就能占另一端。在这样的四列小块上，黑方最久能把配对拖到第几轮？

| 小块高度 | 1–6 | 7 | 8 | 9 | 10 | 11 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 最早有可能取得配对的轮数 $e(h)$ | 0 | 2 | 2 | 3 | 3 | 3 |
| 面对任意黑着都能保证取得配对的轮数 $d(h)$ | 0 | 2 | 3 | 4 | 4 | 5 |

在高度 11 的小块上，白方最快能在第三轮取得配对，黑方也能迫使白方等到第五轮。恰有 38,708 个第三轮末的局面已有保护配对，以双方所占的格子区分局面。正反两族策略证书在 Lean 4 中核验最坏时限，38,708 这个计数由独立的 Python 程序穷举。把各块的防守组合起来，可得高度至多 11 的无限条带和棋。

## 2026 年 12 月 10 日研究补充

普通四列块 $T_h$ 的目标为横四、两向斜四和竖七。以下从空盘计时，$e(h)$ 取所有合法棋谱中的最早轮数，$d(h)$ 取白方应对任意黑着时的最优保证轮数。若白方不能保证配对，则记 $d(h)=+\infty$。表中 $d(h)$ 的两个端点分别来自黑方拖延与白方防守，现有证明在高度 12–18 仍留有间隙。

| 小块高度 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 有利棋谱的精确最早轮数 $e(h)$ | 4 | 5 | 6 | 6 | 6 | 7 | 7 |
| 本项目独立证明的 $d(h)$ 范围 | 7–14 | 7–15 | 8–17 | 8–20 | 10–22 | 10–29 | 10–34 |

归档论文还给出五套指定防守策略。对这些特定策略，黑方在高度 12–16 可以分别把配对拖到 15、16、17、20、23 轮。上表采用后来找到的防守策略更新了最优时限的上界。[原策略及达到时限的棋谱](extensions/finite-strips/README.md)

- **分块防守。** 在同一局部策略下，记 $k$ 为此后每一轮末均可配对的起始轮数，$q$ 为全部目标均已含白子的保证轮数。若两块互不相交，且每个原目标都包含一条局部目标，则整体最迟在 $\max(k_1+q_2,q_1+k_2)$ 轮配对。八行和九行单端块分别给出 $(9,13)$、$(16,18)$。按 $8+9$ 和 $9+9$ 粘合，得到普通块的 $d(17)\le29$、$d(18)\le34$，也给出高度至多 18 的标准无限条带守和证书。19 行的 76 个首黑中已有 14 个获得完整防守。 [逐高度上下界、首着与证书](extensions/deadlines-18/README.md)
- **局部配对与全局配对。** 在有限 $T_h$（$h\ge2$）上，只要空盘可守，白方最迟在第 $2h-2$ 轮即可转入配对。某些合法可达的中局能取到这个尾局界。标准无限条带上，全局配对的高度分界为 6 和 7：高度至多 6 时空盘已有配对；高度至少 7 时，任何有限走子历史之后，整条带仍无一张能保护全部存活七连的配对表。 [有限块与尾局](extensions/deadlines-18/README.md) · [条带定理](paper/article-zh.tex)
- **最早时限的增长。** $e(h)/h\to10/19$。对每个整数 $j\ge0$，有 $e(12+76j)=4+40j$ 和 $e(36+76j)=17+40j$。普通生成函数 $E(z)=\sum_{h\ge1}e(h)z^h$ 有理。 [渐近证明、周期构造与复验](extensions/pairing-growth/README.md)
- **黑方能额外拖延多久。** $d(h)>e(h)$ 对每个 $h\ge8$ 成立，而 $d(7)=e(7)=2$。并且 $\liminf_{h\to\infty}(d(h)-e(h))/h\ge29/342$。特别地，$e(36)=17$，但黑方能排除 21 轮保证，故 $d(36)\ge22$。若普通 $T_{36}$ 可守，才有 $d(36)\le70$；其空盘胜负和 $d(36)$ 的精确值仍待确定。 [黑方策略与线性下界](extensions/pairing-growth/README.md)

**核验范围。** Lean 4 核验了高度 7–11 的最坏时限证书，以及补充研究中的若干有限几何、尾局和周期构造。12–19 行的大型应手树或局部搜索由 Python 和 C++ 程序重放或重算。20 行下界的最后一步采用 OR-Tools CP-SAT 的不可行性判定。两份补充材料分别列出定理使用的程序、依赖和数学推导。

**与前人的关系。** Czifra 等在第 III 节报告了单端辅助局限制黑方只用前 13 列时的防守结果。采用这一文献输入，拼接可以推出高度至多 26 的条带防守；相应的条件数值列在逐高度表中。他们还证明，在两端都有额外目标的辅助局上，长度至多 14 时进攻方必胜。Pluhár 与 Csernenszky 于 2007 年公告整平面普通规则和棋，2025 年文献仍将整平面问题列为开放。[Czifra 等，第 III 节](https://arxiv.org/html/2107.05363v1#S3) · [2007 年会议报告](https://publications.mfo.de/bitstream/handle/mfo/3004/OWR_2007_20.pdf?isAllowed=y&sequence=1#page=25) · [ICALP 2025](https://doi.org/10.4230/LIPIcs.ICALP.2025.89)

Hsu 等用中途出现的配对来判定有限五子棋盘上的搜索局面。Cain 等证明，在三维七阶棋盘上，白方至多经过四轮即可取得配对。本文在四列条带子局上同时求出两种精确时限，并证明黑方能达到表中所列的最坏拖延轮数。[Hsu 等（2020）](https://doi.org/10.1016/j.tcs.2020.02.023) · [Cain 等（2025）](https://arxiv.org/abs/2509.21494)

## English summary of the supplement

On the ordinary four-column tile, the new certificates give worst-case pairing deadlines of at most 14, 15, 17, 20, 22, 29 and 34 rounds at heights 12–18. The nine-row one-ended strategy covers all 36 first moves. The earliest attainable time has limiting slope $10/19$ and a rational generating function. Black can enforce a linear gap between the earliest and guaranteed deadlines. At height 36 the earliest time is exactly 17 and the guaranteed time is at least 22. A finite upper bound there still requires a defense of the ordinary tile. [Deadline proofs and replay](extensions/deadlines-18/README.md) · [Growth and separation](extensions/pairing-growth/README.md)

## Reproduce the archived paper

The local game has four-cell horizontal and diagonal targets and seven-cell vertical targets. The archived paper determines the earliest attainable times through height 16 and the optimal worst-case times through height 11. At heights 12–16 it bounds the optimal worst-case times and determines the exact worst case for five specified strategies. The small-tile Lean proofs are in `lean/`. With Python 3 and the pinned Lean toolchain installed, run from the repository root:

```sh
cd lean
elan toolchain install leanprover/lean4:v4.34.0-rc2
python verify.py
python check_three_rounds.py
```

The first Python command checks 28 build stages, including the strategy certificates. The second independently enumerates the third-round positions. The English and Chinese LaTeX sources are in [paper/](paper/). The supplement documents which claims use native evaluation and which arguments appear in the manuscript. [Verification details](lean/README.md)

For heights 12–16, the supplement contains the strategy trees, the adversarial lower-bound checkers, the move histories witnessing the sharp stopping times of the specified strategies, and the Lean checks of finite geometry, favorable histories and matching obstructions. [Programs and commands](extensions/finite-strips/README.md)

## 后续研究

高度 27 时，指定首轮黑白分别走 $(1,13)$ 和 $(2,13)$，现有构造能防住 106 种合法第二黑着中的 **76 种**。另从空盘出发，如果黑方有强胜策略，它在不同白应下可以完成的胜线至少涵盖指定的 23 条中央线中的 **17 条**。这两项推导均使用 Czifra 等报告的单端首 13 列防守，新增局部证书用 Python 和 C++ 核验。高度 27 空盘的胜负仍待确定。[新增开局与复验](extensions/opening/seams/README.md) · [中文证明](extensions/proof-zh.txt)

在每八行适当设置一个禁黑格后，黑方可用无限四列带中 $31/32$ 的格子，白方仍可永久防守；把四列带平铺也可防住二维平面的四向七连。对于给定的端块模板，可以复核相邻块的接缝，在两侧禁列相同或不同时插入四行无禁格的过渡块。[禁格分布与平面防守](extensions/proof-zh.txt) · [接缝证明与复验](extensions/seams/README.md)
