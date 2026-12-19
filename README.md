# 七子棋条带上的保护配对与防守时限

曹敦行、李治贤合著《一般连珠博弈的保护配对与防守时限》　[中文论文 PDF](paper/complete-paper-zh.pdf) · [LaTeX 源稿](paper/complete-paper-zh.tex) · [验证材料索引](extensions/README.md)

## 全平面上的 (7,8,7,7) 防守

**在无限整数格点平面上，白方后手可以同时阻止横七、竖八和两向斜七。** 四个数字依次对应横、竖、正斜、负斜。与此前的 [(7,9,7,7) 构造](extensions/plane/axial.md)相比，这次把竖向长度从九缩短到八。

每四列为一带，每九行为一块。相邻带错开四行，奇数带上下翻转。每块独立守住 34 个局部目标，黑方可以随时换块。两套求解程序分别验证了全部 36 种首着。对于普通七连，这套构造覆盖每周期 288 类中的 272 类，剩余 16 类全是竖七。普通全平面七子棋的胜负仍未确定。

[Lean 4 主定理](extensions/braid/lean/Plane.lean) · [Lean 复核说明](extensions/braid/README.md) · [构造与证明](extensions/plane/braid.md) · [36 种首着应手表](extensions/plane/braid.csv) · [首次求解](extensions/plane/wedge8a.log) · [独立复算](extensions/plane/braid-second.log) · [策略证书与校验](extensions/plane/braid.md#验证步骤) · [其他平面结果](extensions/plane/README.md)

另见 [2007 年 4×8 辅助局的黑方应手表与核验程序](extensions/plane/tile-2007/)。该分块覆盖所有七连，但黑方能在单块中迫使白方失守至少一个短目标。

## 黑首着之后再选防线

在有指定横斜任务的四列八行块里，先选定要保护的竖七窗口，最多能保证 11 个。看见黑方首着后再选，最多能保证 17 个。这里每个窗口只要求守住它在本块中的部分。多个块允许跨块应手时，另有一个精确的失守数公式，适用于继续计分的局部博弈。

[中文研究笔记](extensions/contacts/note-cn.pdf) · [模型、结论与复算](extensions/contacts/README.md) · [Lean 4 定理及适用范围](extensions/contacts/lean/README.md)

## 普通七子棋的条带防守

**普通七子棋在高度不超过 28 的无限条带上可守和。** 将整数列按四列分组，每条真实七连都包含某组内的横四、跨列斜四或竖七。将每个四列块从中间切开，两个相向的十四行单端块各自处理本地黑着。两端的短目标合起来覆盖所有跨缝胜线。黑方可以在组间、两端间任意换区。[二十八行证明与证书](extensions/strip28/README.md) · [开局应手表](extensions/strip28/responses.csv) · [Lean 结构定理](extensions/strip28/Frontier.lean)

一轮包括一手黑着和一手白应。若所有尚无白子的目标都含有一整对空格，而且各对互不相交，白方即可按表防守。在普通四列棋块 $T_h$ 上，$e(h)$ 取所有合法棋谱中首次取得保护配对的最早轮数，$d(h)$ 取白方面对任意黑着能保证取得配对的最早轮数。高度 11 有 38,708 个三轮成功局面，黑方却能迫使白方等到第五轮。

## 最早轮数和周期

将竖向首尾相接，记对应时限为 $e_{\mathrm{per}}(h)$。论文第 8、9 节给出逐高度取整公式和全部例外。两种边界都满足 $f(h+76)=f(h)+40$，**76 是最小最终平移周期**。开放边界在 98 至 174 行之间只增加 39 轮，周期边界在 231 至 307 行之间也只增加 39 轮，因而下表中的起点都是最早的。[逐高度见证及公式](extensions/pairing-supplement/README.md) · [高度 7 至 1,000 的数值](extensions/pairing-supplement/values.csv)

| 数列 $f$ | 平移起点 | 每 76 行增量 | $\sum_h f(h)x^h$ 的最简分母 | $\sum_h x^hy^{f(h)}$ 的最简分母 |
| --- | ---: | ---: | --- | --- |
| 开放边界 $e$ | 99 | 40 | $(1-x)(1-x^{76})$ | $1-x^{76}y^{40}$ |
| 周期边界 $e_{\mathrm{per}}$ | 232 | 40 | $(1-x)(1-x^{76})/(1+x)$ | $1-x^{76}y^{40}$ |
| 边界代价 $g=e_{\mathrm{per}}-e$ | 232 | 0 | $1-x^{76}$ | $1-x^{76}$ |

对 $h\ge7$，封闭边界会增加 2 至 4 轮。从高度 232 起，每 76 个连续高度中，有 16 个增加两轮，59 个增加三轮，只有 $h\equiv24\pmod{76}$ 增加四轮，平均增加 $213/76$ 轮。第 17 节给出任意等差高度子列的最小平移周期、最早起点和两种最简分母。例如每隔 19 行观察开放时限，仅起始高度模 19 等于 3 或 5 的两类保留四步周期。其余各类最终每步增加十轮。[相位和圆分因子核验](extensions/manuscript-checks/phase_spectrum.py) · [从公式证明最小周期的 Lean 代码](extensions/manuscript-checks/BoundaryPeriods.lean)

### 从本原轨道到有理生成函数

第 7 节把允许的终态接回初态，以 $t$ 标记回边。设 $T$ 为行转移矩阵，$a,b$ 为起、终边界向量。将本原闭路按是否经过回边分组，沿唯一的标记切开，可直接得到开放路径的计数级数

$$
[t]\log\frac{1}{\det(I-xT-tba)}=a(I-xT)^{-1}b.
$$

在行权中记录白数、黑白数差与覆盖损失，取零荷后，再从正系数中取最低可行白数，就得到最早轮数。有限状态和有界损失给出最终周期性，边界闭包与可重复见证决定最小周期。第 17 节还证明，开放、周期两条二元时限级数在 $\mathbb Q(y)$ 上的最小线性表示维数分别为 175 和 308。

第 10 至 16 节讨论构型的重数。零损失图有 880 个状态和 3,878 条边，带表层的谱行列式关于高度变量的次数为 264。黑白等数时，周期棋块只在高度 $76n$ 达到密度 $10/19$。白子集、黑白局面、带表构型三种计数均可写为 $152[z^{6n}]F(z)^n$，对应的中性轨道 Zeta 函数代数次数分别为 7、84、84。[轨道、计数与熵的交叉核验](extensions/manuscript-checks/README.md)

## 面对任意黑着的保证时限

表中单值为精确值，区间给出已证下界和上界。两端联合时限、黑方扫描和局部证书的推导见第 20 至 25 节。

| 高度 $h$ | 1–6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $e(h)$ | 0 | 2 | 2 | 3 | 3 | 3 | 4 | 5 | 6 | 6 | 6 |
| $d(h)$ | 0 | 2 | 3 | 4 | 4 | 5 | 7–14 | 7–15 | 8–17 | 8–19 | 10–21 |

| 高度 $h$ | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $e(h)$ | 7 | 7 | 8 | 9 | 9 | 10 | 10 | 10 | 11 | 12 | 12 | 13 |
| $d(h)$ | 10–23 | 10–25 | 10–28 | 11–30 | 12–37 | 12–39 | 13–41 | 14–44 | 15–48 | 16–50 | 17–52 | 18–54 |

- 两行自适应攻击给出全高度下界 $d(h)\ge h-10$。因此 $\liminf d(h)/h\ge1$ 且 $\liminf (d(h)-e(h))/h\ge9/19$。固定逐行扫描的精细下界 $L(h)$ 从高度 186 起每 96 行增加 60 轮。这一周期属于 $L$。[自适应攻击](extensions/pairing-supplement/lower/README.md) · [固定扫描](extensions/scan-diagonal/README.md)
- 十行单端块在第 12 轮起持续可配对，至迟第 18 轮封完。与九、十行端块拼合后，分别得到 $d(19)\le28$、$d(20)\le30$。上游新增的十一行证书给出 $(20,22)$，仅用七至十一行端块即可得到 $d(21)\le38$ 和 $d(22)\le42$。结合更高端块，高度 21 至 24 的上界进一步取为 37、39、41、44。[十行策略](extensions/cap10/README.md) · [十一行策略](extensions/deadlines-22/README.md) · [时限汇总](extensions/deadlines-18/README.md)
- 高度 27 的策略按首着选切口，高度 28 使用固定切口。下一待判高度是 29。单行拼接路线还需要证明 $J_{14}$ 可守，四行桥通往高度 30 的推论另需 $W_{13}$ 可守。所有高度的 $d(h)$ 是否都有限，仍是开放问题。[二十七行](extensions/strip27/README.md) · [单行拼接](extensions/one-row/README.md) · [接缝和短块](extensions/strip28/README.md)

第 26 至 30 节研究区域替换、有限攻时的空间范围、跨缝换应、普通矩形的面积增长率与四行模型的精确递推。对 $n$ 道不交的空接缝，只计跨缝目标且黑先时，白方封完的最坏时限恰为 $\lceil13n/2\rceil$ 手。[接缝](extensions/seven-defense/README.md) · [普通矩形](extensions/ordinary-seven/README.md) · [四行模型](extensions/horizontal-series/README.md)

## 受限应手与普通矩形的补边

- **单线与端点拼接。** 单线模型中，致胜链的最少组数为 $m$ 时，黑方最快用 $1+\lceil\log_2m\rceil$ 手获胜。若不同组只在指定端点共用格子，普通条带能覆盖的最高高度为七。允许在组内共享更多格子时，防守能力随分派规则改变。[单线、视野与端点模型](extensions/signals/README.md) · [棋线与禁形](extensions/two-lines/README.md)
- **预报应点。** 每个黑着格预先指定至多两个白方应点。任何能够始终阻止黑方成七的策略，在 $13\times631$ 或 $67\times67$ 的空框内都可能被迫在八轮内偏离预报。这一结论衡量防守所需的应手选择。对高度 13 至 28，它与已证的普通条带防守同时成立。[预定应手与换向](extensions/first-replies/README.md) · [双应点下界](extensions/twochoices-13/README.md)
- **补边与中局。** 预置外围棋子后，可以在普通矩形中实现四列目标。高度至少七时最小宽度为十。最优补边摆法数按高度模七最终分片多项式。对普通块，所有最省补边摆法的最早配对轮数之和具有最小最终拟周期 532，最简分母为 $(1-x^7)(1-x^{532})^7$。单格边界实验覆盖高度 4 至 9。[补边与计数](extensions/frames/README.md) · [边界实验](extensions/frontier/README.md)

## 复验与排版

在仓库根目录运行 `python -B extensions/plane/check.py --braid`，可核对 (7,8,7,7) 的 34 个目标、四个方向各 72 个起点、首应表和求解记录。运行 `python -B extensions/plane/braid_cert.py` 可直接验证含 8,120,022 个节点的策略证书，无须重新搜索。[验证步骤](extensions/plane/braid.md#验证步骤)另列出从头求解的命令。旧构造仍可用 `--axial` 核对。

从仓库根目录运行以下命令。主要核验使用 64 位 Python 3.10 或更高版本、支持 C++17 的 `g++` 和 Lean 4.34.0-rc2。保持 Python 断言开启。单行拼接和边界反例的 Lean 构建内存上限为 3,072 MB。另行复算早期二十行下界需要 OR-Tools CP-SAT 9.15.6755。[主证明说明](lean/README.md) · [各模块命令](extensions/README.md)

```sh
elan toolchain install leanprover/lean4:v4.34.0-rc2
python -B lean/verify.py
python -B lean/check_three_rounds.py
python -B extensions/earliest-asymptotics/verify.py
python -B extensions/earliest-asymptotics/count_h11.py
python -B extensions/pairing-supplement/check.py --lean
python -B extensions/manuscript-checks/verify.py
elan run leanprover/lean4:v4.34.0-rc2 lean extensions/manuscript-checks/BoundaryPeriods.lean
python -B extensions/scan-diagonal/verify.py
elan run leanprover/lean4:v4.34.0-rc2 lean extensions/scan-diagonal/ScanBound.lean
python -B extensions/strip28/check28.py --hash --lean --smoke
```

主证明有 28 个构建阶段，扩展目录有 307 个 Lean 源文件，包含各独立验证包共用的模块。`ordinaryUpTo28` 以局部可守性为前提，C++ 回放核验这些前提。二十批含 663 个局部条目、201,473,910 个决策节点和 3,149,067,447 个代表黑着分支。`--smoke` 仅重放两批小证书和反例测试。以下命令包含完整条带回放及其他扩展核验，大规模回放可能需要数小时。

```sh
python -B extensions/strip28/check28.py --hash --lean --full
python -B extensions/one-row/check.py --lean --replay
python -B extensions/seven-defense/check.py --hash --all-black --lean
python -B extensions/cap10/check.py --replay
python -B extensions/deadlines-22/check.py --hash --part caps --height 11
python -B extensions/deadlines-22/check.py --part geometry
python -B extensions/ordinary-seven/check.py --hash --lean
python -B extensions/horizontal-series/check.py --hash --lean
python -B extensions/two-lines/verify.py --hash --lean
python -B extensions/first-replies/verify.py --hash --lean
python -B extensions/twochoices-13/check_bounds.py
python -B extensions/twochoices-13/small.py
python -B extensions/twochoices-13/plane/build.py
python -B extensions/frames/check.py
python -B extensions/frames/leading.py
python -B extensions/frames/lean.py
python -B extensions/frontier/check.py --bits 19 --include-nine-live
python -B extensions/frontier/lean.py
```

论文使用 XeLaTeX、ctex、TikZ 和 latexmk，编译产物写入 `paper/build/`。

```sh
mkdir -p paper/build
latexmk -xelatex -halt-on-error -outdir=paper/build paper/complete-paper-zh.tex
```

## 贡献与版本

曹敦行提出四列块配对防守法、分块拼接和按首着分类的二十七行防守。其后提交了十四行端块与单行拼接、两种边界的逐高度公式、对抗下界、精确计数、普通矩形及接缝研究和配套证书。后续版本还给出十一行端块、棋线与预定应手、最小补边及边界实验。[二十七行构造](https://github.com/huaxiin/huaxin_math_lab/tree/1bec15782b27f6fd12004b31e6faba10d6c818ee/extensions/strip27) · [上游 bb16f7a](https://github.com/huaxiin/huaxin_math_lab/commit/bb16f7af9bdecc1a245a7da78c1368272bef5d48) · [上游 74bfed3](https://github.com/huaxiin/huaxin_math_lab/commit/74bfed347c54767daf405c0c4d12941070d68233) · [上游 818a7e1](https://github.com/huaxiin/huaxin_math_lab/commit/818a7e12ef9850dcc8e1b02bdecc12ef953ac709)

李治贤提出统计物理配分函数、组合反演及 Möbius–Hall 路线，并提出从能谱与 Zeta 函数、区域商与策略提升、周期边界与高度因数分解研究两类时限。沿此路线，合著稿进一步推导了带荷轨道乘积、标记回边、边界相位谱、等差子列判据和补边与时限的联合母函数。论文末节说明双方贡献以及 ChatGPT、OpenAI Codex 在推导、计算、核验和编辑中的辅助角色。[早期归档](https://doi.org/10.5281/zenodo.24989557)

## English summary

On the full integer lattice, White can simultaneously prevent horizontal sevens, vertical eights and sevens along both diagonals. The [**(7,8,7,7) construction**](extensions/plane/braid.md) uses 4 × 9 blocks. Alternate bands are shifted by four rows and reflected vertically. Two solvers verified all [36 opening replies](extensions/plane/braid.csv). The remaining gaps for ordinary seven-in-a-row are all vertical. [First search](extensions/plane/wedge8a.log) · [Independent replay](extensions/plane/braid-second.log) · [Earlier (7,9,7,7) result](extensions/plane/axial.md)

White can prevent a seven-in-a-row win on infinite strips of height at most 28. The earliest achievable pairing times on open and vertically periodic four-column tiles have least eventual shift 76 and increment 40, starting at heights 99 and 232 respectively. The paper derives marked path counts from an Euler product and determines the periods and reduced denominators on every arithmetic progression of heights. Against arbitrary Black play the guaranteed pairing time satisfies $d(h)\ge h-10$. The strip proof combines Lean reductions with independently replayable finite strategies. Additional results quantify restrictions on predetermined replies, characterize endpoint gluing, and count minimal exterior frames. [Paper](paper/complete-paper-zh.pdf) · [Source](paper/complete-paper-zh.tex)
