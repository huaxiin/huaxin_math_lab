# 七子棋四列块的配对时限

本目录提供[合著稿](../../paper/complete-paper-zh.pdf)第 8 至 17 节及第 24、25 节所用的有限见证和核验程序。开放边界的逐项推导另见[最早配对时限证明](open/README.md)。[原始版本](https://github.com/huaxiin/huaxin_math_lab/tree/74bfed347c54767daf405c0c4d12941070d68233/extensions/pairing-supplement)保存合并前的独立手稿。

## 如何读结果

- `e(h)` 与 `e_per(h)` 是沿某条合法棋谱最早出现保护配对的轮数。前者为开放四列棋块，后者在竖直方向首尾相接。各高度的公式见第 8、9 节，最简分母与边界代价的比较见第 17 节，前 1,000 行内的共同定义域见 `values.csv`。最终平移均为高度加 76、轮数加 40。最早起点分别为 99 与 232。
- `d(h)` 与 `d_per(h)` 要求白方对任意黑着都成功。证明了线性下界 `d(h) ≥ h−10`。`values.csv` 的末列取本目录两个下界的较大值，合著稿第 20 节的逐高度表还采用其他证书。若白不能保证取得配对，约定时限为正无穷。
- 第 25 节给出短周期的精确值。七行周期棋块 P₇ 的两个时限恰为 4、5。Lean 在这一有限模型中检验了最早时限和保证时限。八行周期棋块 P₈ 的两个时限恰为 6、8，用 C++ 独立重放双方策略。
- 第 10 至 13 节分类了周期高度 76m 上第 40m 轮的全部最优白子布局，并精确计数黑白局面和配对表，见 equality/census.csv。三类计数的母函数都是代数函数，次数依次为 7、84、84。任意高度的开放与周期基态有相同的三种逐类熵。黑白局面数的自然对数除以高度，极限约为 0.768182693。
- 第 14 至 16 节给出固定多走 k 轮时的精确增长阶，确定每个固定轮数层的生成函数代数且非有理，并把熵极限推广到整个密度区间。具体接缝构造和余类检查见 equality/bridges.py。
- 四列块的横线、斜线目标长四，竖线长七。普通无限条带只计七连。普通条带的空盘结论见[二十八行证明](../strip28/README.md)。一般高度的 `d(h)` 是否有限仍待研究。

## 复核

采用 64 位环境、Python 3.10 或更高版本及支持 C++17 的 g++。使用 GCC 或 Clang 的位运算内建函数，无需其他程序库，所有 Python 检查须开启断言。编译较大的状态图会用到一定内存，建议留出 3 GB 可用内存。可用环境变量 CXX 指定编译器的路径。

在包根目录执行下列命令。Windows 可以把 python 替换为 py。

```text
python -B check.py
python -B check.py --lean
```

第一条按顺序编译、运行六个 C++ 核验器，然后运行见证检查、公式对照、七行策略重放、局面计数与熵界检查。第二条在这些步骤后追加 Lean。如仅复核 Lean，可单独运行 `python -B lean/verify.py`。编译产物写到临时目录。

Lean 部分使用 leanprover/lean4:v4.34.0-rc2 和同一工具链的 leanc，无需 mathlib。若工具链已安装在自定义位置，可以运行 `python -B lean/verify.py /path/to/lean`。具体的公理依赖由 `#print axioms` 输出。两份有限策略和一个四轮例子的布尔求值用到了 native_decide。SweepArithmetic.lean 用 omega 检查黑方扫描中的计数恒等式、对隐藏白子的估计及从给定不变量到 h−10 的算术推导。完整的开放、周期一般公式及黑方扫描的有限穷举由纸笔论证配合单独的程序检验。

## 逐项入口

| 内容 | 源文件与数据 |
| --- | --- |
| 开放边界的下界 | open/check_lower.cpp |
| 开放边界的上界、算术与最简分母 | open/check_upper.py 和 pairings.txt |
| 周期边界的列不平衡引理 | periodic/check_periodic.cpp |
| 周期边界的上界、算术与最简分母 | periodic/check_words.py 和 block_tables.json |
| 层数、差值、与原稿数据的对照 | compare.py。加 --table 重新生成 values.csv |
| 黑方在两行间选择的势函数 | lower/demand.cpp、signed.cpp 和 scan.txt |
| 七行周期棋块的两棵策略树 | periodic/replay.py、white5.txt 和 black4.txt |
| 八行周期棋块 | eight/verify.cpp、attacks7.txt 和 exceptions8.txt |
| 最低密度布局、计数与熵 | equality/classify.cpp、count.py、profiles.py、entropy.py、bridges.py 和 census.csv |
| 七行周期棋块的 Lean 定义与证明 | lean/CylinderModel.lean、CylinderEarliest.lean、CylinderProof.lean |

[合著稿源文件](../../paper/complete-paper-zh.tex)的 XeLaTeX 排版步骤见[仓库说明](../../README.md)。各子目录说明列出对应的复验命令，`SHA256SUMS` 记录核验材料的文件摘要。
