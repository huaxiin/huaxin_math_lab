# 单线识别、双线防守与独立分组

[合著论文](../../paper/complete-paper-zh.pdf)与 [LaTeX 源稿](../../paper/complete-paper-zh.tex)在“单线攻时、端点拼接与双线防守”一节中给出证明、坐标和逐手反例。这里保留 Lean 4 证明与独立的有限核验程序。[上游原稿与证书（818a7e1）](https://github.com/huaxiin/huaxin_math_lab/tree/818a7e12ef9850dcc8e1b02bdecc12ef953ac709/extensions/two-lines)

## 结论和适用范围

- 对至多可数个有限区间目标，异线至多交于一点时，单线识别与固定配对等价。七行、八行的普通七子棋和全平面八子棋都恰需双线识别，独立分组所需的最小组上限都是六格。[端点拼接](../signals/README.md)另有限制。
- 在全平面七子棋中，六格组独立分派的最优窗口覆盖率为 7/8。固定文中六格表并保留短目标，允许跨组换应时为 8/9。文中八格形状的任意铺法在独立分派下至多覆盖 15/16，周期构造达到该值。覆盖率按同一策略能保证的真七连窗口计数。
- 八格铺法的编号图给出 16 轮迫应后同时激活两个真七连的过程。涉及的 35 格、18 个目标中删去任一项，余下目标均有固定配对。至少十行时，任何守住全部真七连的策略都可被迫反复放弃特定短目标。普通全平面七子棋的胜负问题仍待解决。

## 运行

在本目录中使用 64 位 Python 3.10 或更高版本，只需标准库。Windows 可以把 python 换为 py。不要加 -O。

```text
python -B -X utf8 verify.py --hash
python -B -X utf8 verify.py --hash --lean
```

第一条命令校验文件完整性并执行六组独立的有限检查。第二条另从源码重建 Lean 证明。工具链固定为 `leanprover/lean4:v4.34.0-rc2`，在 `lean-toolchain` 中指定。也可用 `python -B build.py /path/to/lean` 单独检查 Lean。只依赖随工具链提供的 Init，不依赖 Mathlib。所有编译产物写入临时目录。

## 形式化范围

`build.py` 在空目录中依次编译 45 个模块，警告视作错误。各主要证明打印公理依赖。未使用 native_decide 或留空证明。

- `Patterns`、`Criterion`、`Seven` 给出有限禁形的合并和全平面可守的条件，包括 `planeIff`。这是等价判据，没有证明全部深度都不会导出矛盾。
- `InfinitePairs` 的 `countableEquivalence` 处理至多可数的有限区间族。`SharpSeven`、`SharpEight` 及 `OctetSharp` 处理七行、八行与平面八连。
- `PortLift` 至 `Substitution` 给出换应和任意指标集上的双向替换定理 `expansionIff`。
- `Group`、`Star`、`StarPlay` 证明八格表的实际防守，包括三种方向上的全部七连以及正斜的六类七连与全部九连。`Forced`、`StarTrap`、`MinimalStar` 验证 35 格目标族及删项后的配对。
- 独立组大小、一般覆盖率上界、任意铺法的分类、反复使用有限反例的推论以正文的数学证明为准。没有把整篇文章都标成已由 Lean 形式化。

## 独立复验

`check.py` 查七行、八行的坐标和局部应手。`eight.py` 逐项检查 144 个平面八连类别及七连缺口。`weights.py` 核对十行估计。`links.py` 检查 729 个局面中的 19 条换应规则、跨组的两类横七与 16 组黑方反制。`star.py` 核对八格首着、实际窗口、5,505 个方窗内的铺法、32 种层符号和 174 种匹配。`fork.py` 按整数坐标检查图中每一步和旋转后的反例，并逐个为 18 种删除情形寻找配对。

[原始运行记录](https://github.com/huaxiin/huaxin_math_lab/blob/818a7e12ef9850dcc8e1b02bdecc12ef953ac709/extensions/two-lines/verification.txt)可供比对。`SHA256SUMS` 覆盖其余全部文件。使用了文献中已有的局部游戏，特别是 J. W. H. M. Uiterwijk 的 [Triangle/Line 和 FlatStar/Line](https://arxiv.org/pdf/1703.10678)。出处与证明范围见合著论文。

## Verification in English

The [joint paper](../../paper/complete-paper-zh.pdf) gives an explicit 35-cell counterexample to imposing three short targets on every copy of the eight-cell tile. The ordinary plane game remains undecided by these arguments. Use Python 3.10+ and run the second command above with the pinned Lean version. The first command runs just the Python checks and the SHA-256 validation. No external Python packages, build cache or external data files are needed.
