# 七子棋能提前约定多少应手？

[合著论文 PDF](../../paper/complete-paper-zh.pdf) · [TeX 源码](../../paper/complete-paper-zh.tex) · [上游固定版本 818a7e1](https://github.com/huaxiin/huaxin_math_lab/tree/818a7e12ef9850dcc8e1b02bdecc12ef953ac709/extensions/first-replies)

合著论文“预定应手、历史依赖与双应点限制”中的“任意确定性防守的多向格与单局换应”考察所有能够阻止真七连的确定性白方策略，给出同一黑着在两局中引出不同应点的实例。坐标均为 (列, 行)，从下往上数行。“独立六格组的辨色代价与覆盖率”研究每组不超过六格、每条真目标分派到一组单独负责的模型。若允许用颜色的组至多占 θ 的格子，真七连覆盖率的上确界为 3/4+θ/8。

本目录提供预定应手部分的 Lean 证明和本地复算材料。全平面七子棋的胜负仍是开放问题。所有全平面上的防守必要条件均为条件命题。白只求阻止黑七连，允许停手，自己的连线没有胜利效果。数学定义以正文和 Lean 命题为准。

## 快速复核

在仓库的 `extensions/first-replies` 目录打开命令行，使用 Python 3.10 或以上版本，不需第三方包。Windows 可将 python 换为 py。请勿使用 -O 或 -OO。

```
python -B -X utf8 verify.py --hash
python -B -X utf8 probes.py --details
python -B -X utf8 verify.py --hash --lean
```

最后一个命令还需安装 leanprover/lean4:v4.34.0-rc2。build.py 优先查看本机 elan 目录，也可显式指定编译器。

```
python -B -X utf8 verify.py --hash --lean-path "/path/to/lean"
```

所有 Lean 模块按依赖顺序从空临时目录用一个线程重编，除标准库不需 mathlib，也不需要现成 .olean。首次验证会持续数分钟，进度逐文件打印。部分小有限表使用 decide +kernel，未采用 native_decide。上游的核验记录和 `#print axioms` 结果见[原始记录](https://github.com/huaxiin/huaxin_math_lab/blob/818a7e12ef9850dcc8e1b02bdecc12ef953ac709/extensions/first-replies/verification.txt)。SHA256SUMS 只用于发现传输或解压后的差异。

`arrows.py` 会读取合著论文 TeX 中的 15 行势函数表，请保留仓库内 `paper/` 与 `extensions/` 的相对位置。复核代码无需 TeX 环境。重排论文时，在 `paper/` 目录用 XeLaTeX 连续编译 `complete-paper-zh.tex` 两遍。

## 从试验到定理

* Player.lean 与 Straight.lean 定义可带完整历史的策略和有序试验。Threats.Test.twoHits 给出每段的两次记录，changed 证明两方向记录对应不同的实际白着。回应落到这八格内才计为命中。查阅 SmallFrame.lean 中的 fourteen 可见 14 列、8 行小框内的两个具体见证均来自本框的试验。允许框外有旧棋子。CountSix.lean 至 ClearBox.lean 还给出仅做顺序试验时 1/9 的有限版本。
* Lead.lean 允许任意指定第一手并略去另一格，之后按剩余下标递增走。SixCharge.lean 的 total 与 FirstCapacity.lean 的 single、genuine、cap 负责每段至少六分、首应方向唯一、多向应点确实不同及逐格上界。Widen.lean 处理边界。Sixth.lean 中的 sixth、half、planeSixth 证明加权试验的任意矩形不等式。第二个定理以每格至多两个实测方向为前提。
* 由 72×6 交叉计数得到的加强式位于 Threats.Density.Strict。Paint.lean 从给定的防守选出主方向。Series.lean、Axes72.lean、Wings72.lean、Cross72.lean、Ends72.lean 给出两个方向的 72×6 交叉计数和 transversalBound。Averages.lean、Bundle.lean、Global72.lean 对所有平移求和并控制矩形边界。ManyDirections.lean 的 manyDirections 直接以全平面空局防守为输入，证明每个矩形满足 147 mn ≤ 881 g + 47947 (m+n)。g 统计这个矩形内的多向格，试验本身可以伸出矩形。令短边趋于无穷即得比例的下极限至少 147/881。
* Forecast.lean 和 OnePlay.lean 位于 Threats.Test.Forecast。choose 不依赖具体防守，从每格一个方向的预报挑出攻击计划。execute 给出第五手内实际沿另一条线出现的白着。repeated 允许预测在每段重新设置，inOnePlay 把段首若马上走此格的白应和段末实战白应作比较。space 只要求棋盘包含连续八行、每次起始局面已占有限格。原先的假想应点在段末可能已经被占。
* Colours.lean 的 Threats.Colours.swap 形式化同一空位集合下的两手分歧。Colours.totals 由各组权重求和之后的三个不等式推出七至九行条带的整数界。ColourCost.lean 的 crossLength 处理四条相交棋线的跨度，countWindow 和 allGroups 在各类局部窗口数上界成立的条件下证明代数估计和求和。分类、周期表的拼接、极限和覆盖率的精确值参看正文，并非整篇均已形式化。
* Race.lean 中 Race S p pure n t q 指黑还有 n 手，白在其中前 t 轮受表约束。East.lean 的 planeFive、stripFive、stripSix 确定七手期限下的精确值。WindowTransfer.lean 的 freshFive 和 RepeatFive.lean 的 many 给出从任意有限历史连续迫出偏离的全平面结论。每次偏离后可以重选表，每段最多五轮。上述名称均位于 Threats.Speed。
* 预定表部分的两种整线条件在 ArrowGame.lean 中分别是 quiet p true（全空）与 quiet p false（无白）。前者还要在承诺集上单射。ArrowOrder.lean 的 Threats.Arrow.schedule，Commitments.lean 的 fillExact，ArrowSeven.lean 的 forceSix 和 FiveMoves.lean 的 Threats.Short.forceFive 分别对应横出点排序、预占、七行六手检验和八行五手检验。
* Threats.Density 命名空间下的 Ninth.lean、Four35.lean、Flex.lean 给出正文三个矩形不等式。相关入口为 segmentNinth、fourThirtyFifths、twoSeventeenths、withIncoming。NoTight.lean 解决两个攻击方向共用一处应点的问题。Parallel.lean 处理斜向删点，Traces.lean 检查四间距条件，GapPrice.lean 核验完整价格表。
* “单应点表、固定配对与禁形不变量”的主要入口为 FirstTable.lean 的 Threats.Program.segmentIff、OneBlack.lean 的 Threats.Lone.unaryIff、Pressure.lean 的 Threats.Lone.doubled 和 Patterns.lean 的 Threats.staticTest。使用的八连平面例子与七连条带例子共享局部规则。28 行防守证书和复核方法见 [strip28](../strip28/README.md)。

## 有限复算

* arrows.py 检查示例、周期表、两个进攻方向和 55 状态 175 转移的势函数表，并核对 TeX 表与 Lean 常数一致。对七点排列的有限枚举只是附加核验，通用排序结论来自证明。
* check.py 独立核验七、八行条带的局部规则、覆盖以及九连的全平面配对。probes.py 使用其中的 reply 做短试验。两次试验的起点是同一状态。程序固定选择第一个可行的回复，不把不同策略的选择合并。八行从列 0 开始，76 次测试看到 19 个多向格，扩为 1140 次后看到 29 个。这个数值只属于该策略和给定的试验集合。
* directions.py 检查六格计分的所有 729 个取值组合、主方向分配、跨越边界的格数、系数和分数。正文给出极限证明、有限矩形的边界误差，以及有限高度和其他连子长度的推广。密度下界的可达性仍待研究。

* probes.py 还会连续进行 72 段试验，每次都沿用上一段结束的真实局面。八行的 264 轮中有 72 个段末应点和段首假设不同，打印的 0 表示这 72 次中原来预期的应点到段末都已被占。“同一空位集合与三种应手”另用同一局部策略检验了两个应点都空的颜色对调例子。
* eight.py 和 mix.py 逐周期核对两张表在每种方向上的覆盖量。colours.py 用整数枚举“条带权重的有限枚举”中的局部几何情况，检查覆盖定额，记录枚举数及最小差值。此步不调用求解器，无需第三方库，也不依赖 Lean 输出。
* 可额外运行 `python -B crosscheck.py`。它复用系数表，改以交点 z 定位五点结构，直接求包含目标的窗口起点区间，检查同一摆法数与最小定额余量。顺序为点对、五点、六点、四条三元线。

相关文献见合著论文“预定应手结果的复核范围”。上游的研究分工说明随固定版本存档。
