# 七子棋条带上的保护配对与防守时限

把横向无限的七子棋条带分成四列宽的小块。每块的局部目标是横四、两个方向的跨列斜四及同列竖七。一轮由黑着及白应组成。当每条尚无白子的目标都包含一对互不冲突的空格时，白方就能按配对表防守。仓库研究两个时限。$e(h)$ 是高度 $h$ 的棋块上最早能配对的轮数，$d(h)$ 是面对任意黑着都能保证配对的轮数。

曹敦行、李治贤合著《一般连珠博弈的保护配对与防守时限》。[论文 PDF](paper/complete-paper-zh.pdf) · [LaTeX 源稿](paper/complete-paper-zh.tex)

本文的有限计算可用[配套核验程序](extensions/manuscript-checks/README.md)复现。旧版归档可通过 [Zenodo](https://doi.org/10.5281/zenodo.24989557) 或 [Git 历史](https://github.com/huaxiin/huaxin_math_lab/tree/c73ec04d843e0773911908eeae6573dd16de6427/paper) 查阅。

## 二十七行条带的空盘防守

**普通七子棋在 $27\times\mathbb Z$ 条带上可守和。** 把列按四列一组划分。每组在第一次受到进攻时，再从 $14+13$、$15+12$、$16+11$ 中选择切口。108 个首着格归为 28 类，其中一类还要区分黑在受攻端的 54 种下一着。黑可以随时换组、换端。由限制棋盘，所有更矮的条带也可守。

[中文证明与图解](extensions/strip27/strip27.pdf) · [首应表](extensions/strip27/openings.csv) · [独立核验步骤](extensions/strip27/README.md) · [Lean 结论](extensions/strip27/Witness.lean)

这份研究补篇单列于综合稿之后。C++ 逐分支回放 489 个有限游戏条目，Lean 4 证明这些有限结论蕴含普通无限条带上的防守。由余四格的配对论证有 $d(27)\le 52$。这给出上界，精确值仍待研究。

## 已证时限

| 高度 $h$ | 1–6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $e(h)$ | 0 | 2 | 2 | 3 | 3 | 3 | 4 | 5 | 6 | 6 | 6 | 7 | 7 |
| $d(h)$ 的精确值或已证区间 | 0 | 2 | 3 | 4 | 4 | 5 | 7–14 | 7–15 | 8–17 | 8–20 | 10–22 | 10–29 | 10–34 |

- **高度 11。** 第三轮末恰有 38,708 个局面可配对，按黑白双方各自的占格去重。最坏保证需要五轮。双份 Hall 条件与容斥计算分别给出各白子布局的计数，独立的增广路程序复算总数。[小高度证书](lean/README.md) · [计数与母函数](extensions/earliest-asymptotics/README.md)
- **高度 12–19。** 原归档的五套指定策略的最坏轮数为 15、16、17、20、23。表中采用改进策略后的独立上界。八行和九行单端证书分别有持续配对与封完时限 $(9,13)$、$(16,18)$。拼接给出 $d(17)\le29$、$d(18)\le34$ 及高度至 18 的无限条带防守。早期的高度 19 专项计算单独验证了 76 个首黑中的 14 个。上面的 27 行策略经限制可覆盖全部 76 个。[逐高度界与证书](extensions/deadlines-18/README.md) · [原策略与棋谱](extensions/finite-strips/README.md)
- **时限增长。** $e(h)/h\to10/19$。对整数 $j\ge0$，$e(12+76j)=4+40j$，$e(36+76j)=17+40j$。普通母函数 $E(z)=\sum_{h\ge1}e(h)z^h$ 为有理函数。最小最终周期和起始高度待定。综合稿还核验了高度 41、43、53、56、57、64 的六个精确值。[周期、生成函数与增长](extensions/pairing-growth/README.md)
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

本次按锁定版本通过主证明全部 28 个构建阶段及扩展目录的 9 个 Lean 模块。从仓库根目录排版中文论文需要 XeLaTeX 和 ctex。连续编译两次可解析交叉引用。

```sh
mkdir -p paper/build
xelatex -halt-on-error -output-directory=paper/build paper/complete-paper-zh.tex
xelatex -halt-on-error -output-directory=paper/build paper/complete-paper-zh.tex
```

[Lean 核验范围](lean/README.md) · [高度 12–16](extensions/finite-strips/README.md) · [高度 17–19](extensions/deadlines-18/README.md) · [其他扩展](extensions/README.md)

## 贡献

曹敦行提出最初的四列小块配对防守方法，发展原项目的研究方案并核查数学论证。李治贤提出统计物理配分函数、组合反演及 Möbius–Hall 路线，并提出结构化计算有理母函数、能谱与 Zeta 函数、区域商和周期覆盖提升等研究问题。合著稿载明双方贡献及 ChatGPT、OpenAI Codex 在推导整理、核验和编辑中的辅助角色。[论文贡献声明](paper/complete-paper-zh.pdf)

## English summary

The [27-row supplement](extensions/strip27/README.md) gives a blocking defense from the empty board on the ordinary strip of height 27. Its C++ readers replay the finite component strategies. Lean 4 checks the implication from those components to a defense on all integer columns.

The paper develops a single hypergraph model for the earliest attainable pairing time, the number of pairable positions, and the worst-case guaranteed time. Verified results include the asymptotic lower bound $275/443$ for $d(h)/h$ in the limit inferior, the periodic seven-row defense, and the exact two-seam hitting time of 13. [Manuscript](paper/complete-paper-zh.pdf) · [LaTeX source](paper/complete-paper-zh.tex) · [Finite checks](extensions/manuscript-checks/README.md)
