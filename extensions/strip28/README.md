# 普通七子棋的二十八行防守与接缝分类

[合著稿第 22 节“二十八行防守与独立接缝的完整分类”](../../paper/complete-paper-zh.pdf) · [原始证明与接缝研究](https://github.com/huaxiin/huaxin_math_lab/tree/bb16f7af9bdecc1a245a7da78c1368272bef5d48/extensions/strip28) · [开局应手表](responses.csv) · [最终有限高度命题](Frontier.lean) · [重复判据](Periodic.lean)

在四列块中，白要同时守住横四、两向斜四和竖七。标准单端块另有四条竖四、两条斜三和一条斜二。本目录给出空盘单端十四行的策略。两个十四行块相对放置，独立应手，得到全部 $1\le h\le28$ 的普通七子棋条带和棋结论。黑可以任意换组、换边。

第 22.2、22.3 节讨论固定分界、各块独立应手的防守。如果两侧采取相同的局部规则，就必须保护标准单端条件或其镜像。两侧采用不同规则时，四行检验把可能的有向条件限制到 66 种。左右反射与交换两端把它们分成 18 类。能否在其中找到一个可重复的双端块，仍待解决。

## 复核

保留两个并列目录 `strip27` 和 `strip28`，在后者运行命令。前者提供 27 行已有工作的基础文件。Windows 可以用 `py` 代替 `python`。以下操作在临时目录编译，无需访问远程仓库。

```sh
python -B check28.py --hash
python -B lean.py --theory
python -B check28.py --hash --lean --smoke
python -B check28.py --hash --lean --full
```

- 第一行需要 Python 3.10 或更高版本，只使用标准库。比对两份摘要、重建开局和切分记录，并独立核对四行局部博弈、黑方攻击树和四行白方应手。它不回放大证书。
- 第二行从源文件构建不依赖 663 个有限前提的 Lean 模块。请使用 Lean 4.34.0-rc2，可按 `../strip27/lean-toolchain` 安装。无需 mathlib。可在 `lean.py` 的参数中另给 Lean 可执行文件路径。
- 第三行额外构建二十七行和二十八行的结构证明，测试两份小证书及错误样本。第四行完整回放二十批证书。两者要用 GNU g++ 或 clang++，支持 C++17。可用环境变量 `CXX` 指定编译器路径。长回放按批串行，可能需要数小时。可用 `python -B check28.py --only set1 last14` 单独重放若干批。
- 完整包有全部二十个 `.gz` 文件。轻量包只保留 `small.gz` 和 `assist.gz`，能运行前三行。它的 SHA-256 清单只覆盖实际附带的文件。运行第四行需要完整包。`*.out` 是比对用的回放记录，不能替代证书本身。

## 数学结论与信任范围

1. [Heights](Heights.lean)、[Seam](Seam.lean) 和 [Physical](Physical.lean) 将兼容的两个单端块拼成普通四列块，再提升到整条带。拼接保留覆盖真实七连所需的目标。它没有为拼完后的外端附加单端保护。
2. [Frontier](Frontier.lean) 内的 `ordinaryUpTo28` 有显式前提 `All components`。基础十三批有 489 个局部条目，新增七批有 174 个。两个 C++ 程序独立回放各条目的所有分支，含支配、配对与复用检查。它们没有被整体移植到 Lean 内核中。二十批合计 201,473,910 个已证决策节点、3,149,067,447 个代表黑着分支。重复条目保留在合计内。
3. [Compact](Compact.lean)、[Limit](Limit.lean)、[HalfLine](HalfLine.lean) 给出紧致性和无界高度判据。任意高的单端块可守足以推出全平面可守。当前只验证了具体有限高度。未由普通全平面可守反推单端块可守。
4. [Faces](Faces.lean)、[Filter](Filter.lean)、[Chain](Chain.lean)、[Series](Series.lean)、[Periodic](Periodic.lean) 给出接缝条件、拼接、对称和重复判据。[Tight](Tight.lean) 验证两侧至少六行时中间块的六至十行排除。[Thin](Thin.lean) 对已经提取的两侧条件分类。[BridgeFour](BridgeFour.lean) 证明唯一的短块例外确实能用。命题 `thirty` 的前提为 `W 13`，尚未解决。三块独立性到外侧可达片段的提取和有限块库的有理母函数另见纸面证明。
5. Lean 的有限表计算使用 `native_decide`，须信任相应的编译器和执行环境。源码中有 `#print axioms` 可查看每个主要结论所需的依赖。以上重复判据和短块结论无需假定 663 个局部条目。

## 数据说明

- [plans14.json](plans14.json) 的 `end14` 有 319 个切分终点，[responses.csv](responses.csv) 记录到达每个终点的黑白着法。格号为 $4t+x$，$t=0$ 是离接缝最近的一行。数组索引从零开始。[extend.py](extend.py) 分别用位运算和坐标集合检查，重建 [cuts14.dat](cuts14.dat)。有限应手记录的格式沿用 [27 行证书](../strip27/README.md)。
- [four.py](four.py) 穷举靠近接缝的四行检验。[smalltrees.py](smalltrees.py) 可重建并比对 [four.dat](four.dat) 的 29 份短黑胜证明。[states.dat](states.dat) 逐行存放四个受保护竖向前缀的长度和一个斜向二格条件编号。
- [middle.py](middle.py) 读取 [support.dat](support.dat)，[tiny.py](tiny.py) 直接枚举跨至多三块的目标，检查 [thin.dat](thin.dat)。树按先序排列，数值低于 128 表示目标下标，否则低七位为黑着格号，高位为子树数。每个节点的子树所需空格集必须没有共同元素。
- [bridge.py](bridge.py) 检查 [fourWhite.dat](fourWhite.dat) 中全部 3,802 行与 27,832 个有效黑着的白应。格号和余项按确切值比较。该策略独立于二十八行的 C++ 证书。

## English summary

Two independently defended fourteen-row ends yield a blocking strategy on the ordinary 28-row strip. The proof has two layers. Lean verifies the structural argument conditional on 663 component games, and separate C++ readers replay their strategies. Section 22 of the joint paper classifies independent seams, identifies 18 symmetry classes, and proves a conditional repetition criterion. No unbounded family of winning ends is asserted.

