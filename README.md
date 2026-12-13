# 七子棋条带上的保护配对与防守时限

把横向无限的七子棋条带分成四列宽的小块。每块的局部目标是横四、两个方向的跨列斜四及同列竖七。一轮由黑着及白应组成。当每条尚无白子的目标都包含一对互不冲突的空格时，白方就能按配对表防守。仓库研究两个时限。$e(h)$ 是高度 $h$ 的棋块上最早能配对的轮数，$d(h)$ 是面对任意黑着都能保证配对的轮数。

曹敦行、李治贤合著《一般连珠博弈的保护配对与防守时限》。[论文 PDF](paper/complete-paper-zh.pdf) · [LaTeX 源稿](paper/complete-paper-zh.tex)

本文的有限计算可用[配套核验程序](extensions/manuscript-checks/README.md)复现。旧版归档可通过 [Zenodo](https://doi.org/10.5281/zenodo.24989557) 或 [Git 历史](https://github.com/huaxiin/huaxin_math_lab/tree/c73ec04d843e0773911908eeae6573dd16de6427/paper) 查阅。

## 普通七子棋的空盘防守

**普通七子棋在高度不超过 28 的无限条带上可守和。** [28 行证明与图解](extensions/strip28/strip28.pdf)把两个 14 行单端块相向拼接。黑可以任意换边、换列。C++ 回放有限策略，Lean 4 检验从这些局部结论到无限条带防守的推导。[复核范围与证书](extensions/strip28/README.md) · [接缝分类](extensions/strip28/interfaces.pdf)

28 行是已经达到的高度。普通 29 行及全平面在本仓库仍未解决。[中间加一行的判据](extensions/one-row/README.md)需要带额外格的端块证书。此前的[27 行证明](extensions/strip27/README.md)采用另一种按首着选择切口的策略，另给出 $d(27)\le52$。

## 新增研究与复核入口

| 从这个问题开始 | 研究稿和材料 |
|---|---|
| 为什么两段棋单独都能守，合起来却会输？ | [五格例子与端点拼接](extensions/signals/端点.md) · [七行周期表及八行障碍](extensions/signals/覆盖率.md)。这里限制目标如何共享格子。 |
| 只攻一条线，最快几手能赢？白要看到多远？ | [单线判据](extensions/signals/单线.md) · [视野半径](extensions/signals/视野.md) · [四方向应手与反例](extensions/signals/四个方向.md) · [五篇研究笔记与代码](extensions/signals/README.md) |
| 白能否把每个黑着的应点预先限制在两格？ | [双应点研究稿](extensions/twochoices-13/twochoices-cn.pdf) · [Lean 与复算](extensions/twochoices-13/README.md)。在指定空框内，至多八轮即可迫使防守超出预报。超出预报不等于黑成七。 |
| 怎样刻画防守所需的棋线与临场换应？ | [棋线与禁形](extensions/two-lines/README.md) · [预定应手与换向](extensions/first-replies/README.md) |
| 四列块能否由普通棋盘的中局实现？ | [最小补边与摆法计数](extensions/frames/README.md) · [边界实验与单格反例](extensions/frontier/README.md)。实验表限于列出的高度。 |
| 白最迟何时可以开始固定配对？ | [四列块上界到高度 22](extensions/deadlines-22/README.md) · [配对时限与母函数](extensions/pairing-supplement/README.md) |

以下研究补篇和工作笔记单独列出，保留原合著稿和历史版本。各目录分别说明数学论证、有限计算及 Lean 的核验范围。

## 已证时限

下表中的一轮是单个四列块内的一黑一白。$e(h)$ 为精确值。高度 12 起只列 $d(h)$ 的已证上界。

| 高度 $h$ | 1–6 | 7 | 8 | 9 | 10 | 11 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $e(h)$ | 0 | 2 | 2 | 3 | 3 | 3 |
| $d(h)$ 精确值 | 0 | 2 | 3 | 4 | 4 | 5 |

| 高度 $h$ | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $e(h)$ | 4 | 5 | 6 | 6 | 6 | 7 | 7 | 8 | 9 | 9 | 10 |
| $d(h)$ 上界 | 14 | 15 | 17 | 19 | 21 | 23 | 25 | 28 | 30 | 38 | 42 |

- **高度 11。** 第三轮末恰有 38,708 个局面可配对，按黑白双方各自的占格去重。最坏保证需要五轮。双份 Hall 条件与容斥计算分别给出各白子布局的计数，独立的增广路程序复算总数。[小高度证书](lean/README.md) · [计数与母函数](extensions/earliest-asymptotics/README.md)
- **高度 12–22。** 高度 12、13 沿用[早期策略与区间表](extensions/deadlines-18/README.md)。高度 14 至 22 见[时限补篇](extensions/deadlines-22/deadline.pdf)和[逐项核验说明](extensions/deadlines-22/README.md)。其中 $C_{10}$ 与 $C_{11}$ 的双时限上界为 $(12,18)$ 和 $(20,22)$。它们给出 $d(21)\le38$ 及 $d(22)\le42$。
- **时限增长。** $e(h)/h\to10/19$。对整数 $j\ge0$，$e(12+76j)=4+40j$，$e(36+76j)=17+40j$。普通母函数 $E(z)=\sum_{h\ge1}e(h)z^h$ 为有理函数。[后续补篇](extensions/pairing-supplement/README.md)给出开放四列块从 $h=99$ 起满足 $e(h+76)=e(h)+40$，并证明 $d(h)\ge h-10$。综合稿还核验了高度 41、43、53、56、57、64 的六个精确值。[周期、生成函数与增长](extensions/pairing-growth/README.md)
- **对抗差距。** 对每个 $h\ge8$，$d(h)>e(h)$。高度 36 有 $e(36)=17$ 和 $d(36)\ge22$。若 $T_h$ 可守且 $h\ge2$，则 $d(h)\le2h-2$。普通 $T_{36}$ 的空盘可守性仍待确定。[扫行下界与放大](extensions/pairing-growth/README.md) · [尾局证明](extensions/deadlines-18/endgames/proof-zh.txt)
- **竖斜联合扫描。** 综合稿重建并验证了带 263,424 个状态的扫描自动机，得到 $d(h)\ge\max\{0,\lceil(275h-2745)/443\rceil\}$，从而 $\liminf d(h)/h\ge275/443$、$\liminf(d(h)-e(h))/h\ge795/8417$。精细下界序列从高度 400 起每 443 行增加 275 轮。[模型与复验](extensions/scan-diagonal/README.md)

## 条带、开局与外部输入

标准无限条带上，高度至多 6 的空盘存在全局保护配对。高度至少 7 时，任何有限历史之后，整条带仍无法用一张固定配对表保护全部存活七连。各四列小块可以分别推进自己的防守策略。[条带证明](paper/complete-paper-zh.pdf)

[Czifra 等，第 III 节](https://arxiv.org/html/2107.05363v1#S3) 报告了单端辅助局首 13 列的防守，拼接可得高度至 26 的条带防守。新补篇独立重建了十三行单端证明。早期计算固定黑 $(1,13)$、白 $(2,13)$，覆盖 106 种合法第二黑着中的 76 种。[早期开局与复验](extensions/opening/seams/README.md) 仍按原条件保留。新策略允许另选白首应，解决了从空盘开始的防守问题。

每八行配置一枚禁黑格，可在四列带保留 $31/32$ 的可用格并永久防守。这些四列带可铺成平面。[禁格与平面防守](extensions/proof-zh.txt) · [端块接缝](extensions/seams/README.md)

## 统一表述与后续研究

把存活目标写成超边，空格对写成二聚体。对匹配按未得到保护的目标数加权，零缺陷项计数保护表。按局面去重后得到可配对局面数。对黑着取全称、对白应取存在量词，则得到 $d(h)$ 的判定递推。综合稿用布尔格 Möbius 反演及双份 Hall 条件给出计数，并给出限制在有限缺陷预算内的有理母函数推导。

在周期带上，等黑白约束决定能级间距，76 行构型中可独立变化的 24 个三格组给出可显式求解的子系综。在区域博弈中，论文核验了七行周期棋块的 12 轮上界、四行模块的精确时限，以及真实接缝的时限谱 $(6,7,7)$ 和两道分离接缝的精确联合时限 13。[局部模型的复验步骤](extensions/manuscript-checks/README.md)

## 复验

从仓库根目录运行。Lean 证书使用仓库锁定的 Lean 4.34.0-rc2。较高棋块的大型策略证书由 Python 和 C++ 重放。

```sh
elan toolchain install leanprover/lean4:v4.34.0-rc2
python -B lean/verify.py
python -B lean/check_three_rounds.py
python -B extensions/earliest-asymptotics/verify.py
python -B extensions/earliest-asymptotics/count_h11.py
python -B extensions/scan-diagonal/verify.py
```

综合稿按锁定版本通过主证明全部 28 个构建阶段及扩展目录的 9 个 Lean 模块。从仓库根目录排版中文论文需要 XeLaTeX 和 ctex。连续编译两次可解析交叉引用。

```sh
mkdir -p paper/build
xelatex -halt-on-error -output-directory=paper/build paper/complete-paper-zh.tex
xelatex -halt-on-error -output-directory=paper/build paper/complete-paper-zh.tex
```

[Lean 核验范围](lean/README.md) · [高度 12–16](extensions/finite-strips/README.md) · [高度 17–19](extensions/deadlines-18/README.md) · [其他扩展](extensions/README.md)

## 贡献

曹敦行提出最初的四列小块配对防守方法，发展原项目的研究方案并核查数学论证。李治贤提出统计物理配分函数、组合反演及 Möbius–Hall 路线，并提出结构化计算有理母函数、能谱与 Zeta 函数、区域商和周期覆盖提升等研究问题。合著稿载明双方贡献及 ChatGPT、OpenAI Codex 在推导整理、核验和编辑中的辅助角色。[论文贡献声明](paper/complete-paper-zh.pdf)

## English summary

The [28-row supplement](extensions/strip28/README.md) establishes a blocking draw on ordinary strips of height at most 28. The [deadline update](extensions/deadlines-22/README.md) gives upper bounds through height 22 for the four-column auxiliary game. The [research notes](extensions/signals/README.md) include a sharp height-seven threshold under an endpoint-only restriction. The unrestricted plane game is not settled here. The C++ readers replay finite component strategies. Lean 4 checks the implication from those components to a defense on all integer columns.

The paper develops a single hypergraph model for the earliest attainable pairing time, the number of pairable positions, and the worst-case guaranteed time. Verified results include the asymptotic lower bound $275/443$ for $d(h)/h$ in the limit inferior, the periodic seven-row defense, and the exact two-seam hitting time of 13. [Manuscript](paper/complete-paper-zh.pdf) · [LaTeX source](paper/complete-paper-zh.tex) · [Finite checks](extensions/manuscript-checks/README.md)
