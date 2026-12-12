# 七子棋条带上的保护配对与防守时限

曹敦行、李治贤合著《一般连珠博弈的保护配对与防守时限》　[中文论文 PDF](paper/complete-paper-zh.pdf) · [LaTeX 源稿](paper/complete-paper-zh.tex)

**普通七子棋在高度至 27 的无限条带上可守和。** 把整数列每四列分成一组，组内防住横四、两向跨列斜四和同列竖七。每条真实七连都含有至少一个组内目标。黑首次进入某组后，白依首黑的位置选择切口。不同组可以各自推进，黑可以随时换组或换端。[二十七行证书](extensions/strip27/README.md) · [首应表](extensions/strip27/openings.csv) · [Lean 结论](extensions/strip27/Witness.lean)

一轮由一手黑着和一手白应组成。若每条尚无白子的目标都含有匹配中的一对空格，白方就能按表防守。对普通四列棋块 $T_h$，$e(h)$ 表示有利棋谱中首次出现保护配对的最早轮数，$d(h)$ 表示白方面对任意黑着能保证取得配对的最早轮数。高度 11 有 38,708 个三轮成功局面，黑方却可迫使白方等到第五轮。论文从这个差距出发，把计数、对抗策略和区域拼接放在同一目标超图上研究。

## 普通棋块的已证范围

| 高度 $h$ | 1–6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $e(h)$ | 0 | 2 | 2 | 3 | 3 | 3 | 4 | 5 | 6 | 6 | 6 |
| $d(h)$ | 0 | 2 | 3 | 4 | 4 | 5 | 7–14 | 7–15 | 8–17 | 8–20 | 10–22 |

| 高度 $h$ | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $e(h)$ | 7 | 7 | 8 | 9 | 9 | 10 | 10 | 10 | 11 | 12 | 12 |
| $d(h)$ | 10–29 | 10–31 | 10–33 | 11–35 | 12–37 | 12–42 | 13–44 | 14–46 | 14–48 | 15–50 | 15–52 |

- **高度 17 至 21。** 八行单端块的同一策略保证第九轮起持续可配对、第十三轮前封完。结合新核验的十三行单端防守及其限制，拼接得到 $d(h)\le 2h-5$。高度 22 至 26 用两个至多十三行的端块，结合四空格引理得到 $d(h)\le2h-2$。[局部时限和扫行下界](extensions/deadlines-18/README.md)
- **高度 27。** 108 种首着按反射分为 28 类，采用 $14+13$、$15+12$、$16+11$ 三种切法。一类需要在受攻端再次落黑时区分 54 个后继。C++ 逐分支重放 489 个有限博弈条目，Lean 证明这些结论蕴含无限条带防守。较早的固定白应覆盖 106 种合法第二黑着中的 76 种。新策略可以另选首应。[完整开局与回放](extensions/strip27/README.md) · [早期指定首应](extensions/opening/seams/README.md)
- **高度 28 及以上。** 高度 28 是当前首个待判定的普通棋块。高度 36 已有 $e(36)=17$、$d(36)\ge22$。若 $T_h$ 可守且 $h\ge2$，则 $d(h)\le2h-2$。[尾局证明](extensions/deadlines-18/endgames/proof-zh.txt) · [双端扫描](extensions/pairing-growth/README.md)

## 主要理论结果

### 零损失构型、周期与计数

白子与相邻竖对分别覆盖七个、六个竖窗。逐列铺砌后，把空格分配给仍需保护的横斜线。保留所有选择可计配对表，按读出的黑白格集合合并路径可计不同局面。第 7 节将可反复出现的局部状态压缩到 880 个，给出三种首返生成函数。[零损失图和核验说明](extensions/manuscript-checks/README.md)

- 施加周期边界且黑白等数时，最优密度 $10/19$ 恰在 $H=76n$ 实现。高度 133 和 209 的最早轮数分别为 71 和 111。
- 周期高度 $76n$ 的零能白子集、占格局面、带表构型数分别由 $152[z^{6n}]F(z)^n$ 给出。按行计的对数增长率依次约为 0.037774、0.768183、0.980297。三种计数均考虑行起点。
- 开边界满足 $e(h)/h\to10/19$。第 8 节证明 $h\ge73000$ 时 $e(h+76)=e(h)+40$。最小最终周期缩小到 19、38、76 三个候选值。73,000 是充分起点。[早期有限高度和周期见证](extensions/earliest-asymptotics/README.md)

### 对抗时限与空间尺度

逐行攻击时，竖对预留的端点不能再用于斜线。联合扫描核验了 263,424 个状态的整数势。余下区域中，每连续 52 行至少有一单位覆盖损失。第 12 节据此得到

$$
d(h)\ge\max\left\{0,\left\lceil\frac{5h-51}{8}\right\rceil,\left\lceil\frac{1042h-10702}{1665}\right\rceil\right\},\qquad
\liminf_{h\to\infty}\frac{d(h)}h\ge\frac{1042}{1665}.
$$

计入逐高度整数效应的前缀下界 $L(h)$ 自 186 行起每 96 行增加 60 轮。固定扫描策略的最早防守时限也最终按周期增加。利用 34 行的首返构造，其渐近斜率落在 $[1042/1665,16/25]$ 内。一般对抗时限的全高度有限性仍待解决。[扫描模型与复算](extensions/scan-diagonal/README.md) · [Lean 算术推论](extensions/scan-diagonal/ScanBound.lean)

第 13、14 节从目标责任、共享格和跨区换应研究策略合成。任取至多十一条原目标，即使预置一黑，白仍能在至多一轮取得配对。对一般最大行跨度为 $R$ 的目标族，若黑能在 $t$ 手内保证获胜，极小获胜支撑的行跨度至多 $R2^{t-1}$。这个界可达。对四列块，所有开放高度均可守，等价于黑方在周期块上的保证获胜手数随高度趋于无穷。

## 复验与排版

从仓库根目录运行。有限核验使用 Python 3.10 或更新版本和支持 C++17 的编译器。Lean 锁定版本为 4.34.0-rc2。二十行下界另用 OR-Tools CP-SAT 9.15.6755。[Lean 核验范围](lean/README.md) · [二十七行的分批回放](extensions/strip27/README.md) · [其他扩展](extensions/README.md)

```sh
elan toolchain install leanprover/lean4:v4.34.0-rc2
python -B lean/verify.py
python -B lean/check_three_rounds.py
python -B extensions/earliest-asymptotics/verify.py
python -B extensions/earliest-asymptotics/count_h11.py
python -B extensions/manuscript-checks/verify.py
python -B extensions/scan-diagonal/verify.py
elan run leanprover/lean4:v4.34.0-rc2 lean extensions/scan-diagonal/ScanBound.lean
python -B extensions/strip27/check.py --hash --lean --full
```

主证明共 28 个构建阶段，扩展目录有 17 个 Lean 模块。策略树回放、零损失图和扫描图由独立程序核验，形式化证明使用的具体前提见论文末节。用 XeLaTeX、ctex 和 latexmk 编译合著稿。

```sh
mkdir -p paper/build
latexmk -xelatex -halt-on-error -outdir=paper/build paper/complete-paper-zh.tex
```

## 贡献与版本

曹敦行提出四列棋块配对防守法，发展分块拼接和按首着分类的二十七行防守。李治贤提出统计物理配分函数、组合反演及 Möbius–Hall 路线，并提出结构化计算有理母函数、能谱与 Zeta 函数、区域商和周期覆盖提升等研究问题。合著稿载明双方贡献及 ChatGPT、OpenAI Codex 在推导、计算、核验和编辑中的辅助角色。[二十七行原稿与证书](https://github.com/huaxiin/huaxin_math_lab/tree/1bec15782b27f6fd12004b31e6faba10d6c818ee/extensions/strip27) · [早期归档](https://doi.org/10.5281/zenodo.24989557)

## English summary

The paper gives a blocking defense on ordinary seven-in-a-row strips through height 27. It classifies all neutral zero-loss periods, counts distinct positions and pairing certificates, and proves an eventual 76-row increment for the earliest attainable pairing time. The guaranteed pairing time satisfies $\liminf d(h)/h\ge1042/1665$. The 27-row result combines replayable finite certificates with a Lean proof of the reduction to the infinite strip. [Paper](paper/complete-paper-zh.pdf) · [Source](paper/complete-paper-zh.tex) · [Reproduction guide](extensions/manuscript-checks/README.md)
