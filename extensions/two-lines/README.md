# 七子棋防守需要几条棋线？

本地研究笔记，含中文 PDF、XeLaTeX 源码、Lean 4 证明与独立的有限复验。全文讨论黑先、每轮各占一格的 Maker–Breaker 游戏。黑完成一个目标即胜，白的任务是让所有目标始终不全黑。

## 建议阅读

- 先打开 `direct.pdf` 第 23 至 25 页。第 24 页用 16 轮编号图展示两个真七连如何被附加的短目标同时激活。第 25 页证明任删一项后可固定配对。这个反例没有排除允许放弃短目标的策略。
- 第 2 至 11 页研究一个防守不变量所需的最少棋线数。第 6 页给出可数区间族的单线识别与固定配对等价定理。第 11 页的结果针对八连。
- 第 12 至 17 页研究独立小组所需的大小和覆盖率。第 18 至 22 页给出跨组换应和一个六格替换定理。第 26 至 28 页讨论所有同形八格铺法，允许非周期排布。
- 平面上，六格组独立分派的最优覆盖率为 7/8。保留文中指定六格表的短目标而允许跨组时为 8/9。文中八格形状的独立分派上限为 15/16，构造达到。三条结论的约束各不相同。覆盖率计数同一策略能保证的窗口，不是胜率。
- 至少十行时，同一盘中黑可迫使任何防住所有真七连的白方策略反复放弃特定短目标。本文没有证明普通全平面七子棋的胜负，也没有把某个局部结构称为首次发现。

## 运行

在解包目录中使用 64 位 Python 3.10 或更高版本，只需标准库。Windows 可以把 python 换为 py。不要加 -O。

```text
python -B -X utf8 verify.py --hash
python -B -X utf8 verify.py --hash --lean
```

第一条命令校验文件完整性并执行六组独立的有限检查。第二条另从源码重建 Lean 证明。工具链固定为 `leanprover/lean4:v4.34.0-rc2`，在 `lean-toolchain` 中指定。也可用 `python -B build.py /path/to/lean` 单独检查 Lean。只依赖随工具链提供的 Init，不依赖 Mathlib。所有编译产物写入临时目录。重排正文时，用 XeLaTeX 和 Fandol 字体编译 `direct.tex` 两次。

## 形式化范围

`build.py` 在空目录中依次编译 45 个模块，警告视作错误。各主要证明打印公理依赖。未使用 native_decide 或留空证明。

- `Patterns`、`Criterion`、`Seven` 给出有限禁形的合并和全平面可守的条件，包括 `planeIff`。这是等价判据，没有证明全部深度都不会导出矛盾。
- `InfinitePairs` 的 `countableEquivalence` 处理至多可数的有限区间族。`SharpSeven`、`SharpEight` 及 `OctetSharp` 处理七行、八行与平面八连。
- `PortLift` 至 `Substitution` 给出换应和任意指标集上的双向替换定理 `expansionIff`。
- `Group`、`Star`、`StarPlay` 证明八格表的实际防守，包括三种方向上的全部七连以及正斜的六类七连与全部九连。`Forced`、`StarTrap`、`MinimalStar` 验证 35 格目标族及删项后的配对。
- 独立组大小、一般覆盖率上界、任意铺法的分类、反复使用有限反例的推论以正文的数学证明为准。没有把整篇文章都标成已由 Lean 形式化。

## 独立复验

`check.py` 查七行、八行的坐标和局部应手。`eight.py` 逐项检查 144 个平面八连类别及七连缺口。`weights.py` 核对十行估计。`links.py` 检查 729 个局面中的 19 条换应规则、跨组的两类横七与 16 组黑方反制。`star.py` 核对八格首着、实际窗口、5,505 个方窗内的铺法、32 种层符号和 174 种匹配。`fork.py` 按整数坐标检查图中每一步和旋转后的反例，并逐个为 18 种删除情形寻找配对。

`verification.txt` 是本次独立运行合并的结果。`SHA256SUMS` 覆盖其余全部文件。使用了文献中已有的局部游戏，特别是 J. W. H. M. Uiterwijk 的 [Triangle/Line 和 FlatStar/Line](https://arxiv.org/pdf/1703.10678)。完整出处、分工与证据范围见 PDF 末页。

## Verification in English

Read pages 23–25 for the explicit counterexample to imposing the three short targets on every tile. The ordinary plane game remains undecided by these arguments. Use Python 3.10+ and run the second command above with the pinned Lean version. The first command runs just the Python checks and the SHA-256 validation. No external Python packages, build cache or external data files are needed.

