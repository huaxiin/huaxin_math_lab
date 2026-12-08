# 七子棋条带上的配对防守时限

**Pairing deadlines in seven-in-a-row on strips** · 曹敦行（Dunxing Cao） · 东南大学（Southeast University）

[中文论文](paper/paper-zh.pdf) · [English manuscript](paper/paper-en.pdf) · [arXiv 英文源稿包](paper/arxiv-source.zip) · [高度 1–11 的 Lean 证明](lean/README.md) · [高度 12–16 的 Lean 文件与策略证书](extensions/finite-strips/README.md) · [后续研究](extensions/README.md)

把横向无限的七子棋条带分成若干四列宽的小块。黑方每走一手，白方应一手，合为一轮。白方想尽快取得一张配对表，让每个尚未被白子挡住的局部目标都含有一整对空格。此后黑方占一端，白方就能占另一端。在这样的四列小块上，黑方最久能把配对拖到第几轮？

| 小块高度 | 1–6 | 7 | 8 | 9 | 10 | 11 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 最早有可能取得配对的轮数 $e(h)$ | 0 | 2 | 2 | 3 | 3 | 3 |
| 面对任意黑着都能保证取得配对的轮数 $d(h)$ | 0 | 2 | 3 | 4 | 4 | 5 |

在高度 11 的小块上，白方最快能在第三轮取得配对，黑方也能迫使白方等到第五轮。恰有 38,708 个第三轮末的局面已有保护配对，以双方所占的格子区分局面。正反两族策略证书在 Lean 4 中核验最坏时限，38,708 这个计数由独立的 Python 程序穷举。把各块的防守组合起来，可得高度至多 11 的无限条带和棋。

| 小块高度 | 12 | 13 | 14 | 15 | 16 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 有利棋谱中最早可配对的轮数 $e(h)$ | 4 | 5 | 6 | 6 | 6 |
| 对任意黑着的最优保证 $d(h)$ 的已证范围 | 7–15 | 7–16 | 8–17 | 8–20 | 10–23 |
| 固定本文给出的拼接策略，黑方可达到的最坏轮数 | 15 | 16 | 17 | 20 | 23 |

五个高度都有棋谱达到第三行的最坏轮数。例如在十六行，白方在有利棋谱上第六轮即可配对；黑从 $(1,7)$ 开局，则任意白方策略都无法保证在九轮内取得配对。对本文的拼接策略还有一盘棋，第 22 轮仍有四条目标各需一对，却总共只剩七个候选空格。两端块从第 23 轮保证配对，由此确定该策略的精确最坏值。[证明与复验](extensions/finite-strips/README.md)

Czifra 等证明了在**两端**设有额外短目标的辅助棋盘上，长度至多 14 时进攻方必胜。他们另行报告了**单端**棋盘首 13 列的受限计算。按文中的受限走法解释，把两个这类端块沿加强端拼接，可推出高度至多 26 的定性条带防守。本文独立给出高度至多 16 的条带防守证书，并量化普通四列块的配对轮数。Pluhár 与 Csernenszky 在 2007 年曾公告整平面的普通规则和棋，2025 年的文献仍把该整平面问题列为开放。[Czifra 等，第 III 节](https://arxiv.org/html/2107.05363v1#S3) · [2007 年会议报告](https://publications.mfo.de/bitstream/handle/mfo/3004/OWR_2007_20.pdf?isAllowed=y&sequence=1#page=25) · [ICALP 2025](https://doi.org/10.4230/LIPIcs.ICALP.2025.89)

Hsu 等用中途出现的配对来判定有限五子棋盘上的搜索局面。Cain 等证明，在三维七阶棋盘上，白方至多经过四轮即可取得配对。本文在四列条带子局上同时求出两种精确时限，并证明黑方能达到表中所列的最坏拖延轮数。[Hsu 等（2020）](https://doi.org/10.1016/j.tcs.2020.02.023) · [Cain 等（2025）](https://arxiv.org/abs/2509.21494)

## Reproduce the paper

The local game has four-cell horizontal and diagonal targets and seven-cell vertical targets. The paper determines the earliest attainable times through height 16 and the optimal worst-case times through height 11. At heights 12–16 it bounds the optimal worst-case times and determines the exact worst case for five specified strategies. The small-tile Lean proofs are in `lean/`. With Python 3 and the pinned Lean toolchain installed, run from the repository root:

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

在无限四列带上，每八行适当选择一个禁黑格，则黑方可用全部格子的 $31/32$，白方仍有永久防守。[复验方法](extensions/README.md)
