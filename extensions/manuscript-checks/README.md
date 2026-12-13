# 周期计数、区域防守与接缝的核验

本目录与同级的 `pairing-supplement/` 共用已证的逐高度公式。请保留两个目录的相对位置。在仓库根目录使用 Python 3.10 或更新版本及支持 C++17 的 g++ 运行下列命令。程序在临时目录编译、生成横截集并重放有限搜索。

```sh
python -B extensions/manuscript-checks/verify.py
```

| 程序 | 核验对象 |
| --- | --- |
| ground_states.cpp、ground_states.py | 逐行生成零损失图，核验 880 个状态与 3,878 条边、首返分式、无黑路径界和开放带的同端点替换。 |
| [orbit_factors.py](orbit_factors.py) | 从行图的迹和删点余子式复算三种首返函数，检查十种无锚相位、布尔关系的重复与谱行列式的 264 次分解。 |
| [spectrum.py](spectrum.py) | 以整数运算检查临界值和结式。中性轨道函数的次数 7、84、84 由第 12 节的单值群论证给出。 |
| [phase_spectrum.py](phase_spectrum.py) | 核对两类边界的四相位损失、最早起点、边界代价、单位根消去和等差高度子列的全部分类。 |
| periodic_examples.py | 34 行的无黑覆盖、周期高度 133、209 的配对见证，辅助周期从三行到六行的覆盖反例及十二格跨区应手。 |
| robustness.py | 任意高度的横斜投影、删两格后的双份 Hall 条件及四行接口的 256 种配置。 |
| seam_checks.py、seam_search.cpp | 30 条跨缝目标的极小横截集、黑方反制和白方应手。单接缝在白先、预置一黑、预置两黑时的封完时限分别为 6、7、7。 |
| seam_capacity.py | 接缝的静态横线容量、中心两行所需的 14 个对子，以及四行端块的封完时限。 |
| period_seven.cpp | 28 格和 25 条目标的七行周期棋块可在 12 轮内保证配对。 |
| barriers.cpp | 五白极小分离屏障的 16 种平移类型与 4 个反射代表。 |
| module_checks.py | 两点边界的反例、可重复四行模块的方向覆盖、配对时限 6 与封完时限 8。 |
| excitations.py、excitation-witness.json | 76 行周期中的白子、对子及 24 个独立三格组。 |

数值所用的博弈规则和证明见[中文论文](../../paper/complete-paper-zh.pdf)。黑方扫描下界另见[竖斜联合扫描](../scan-diagonal/README.md)。

## 首返计数的独立复验

```sh
python -B extensions/manuscript-checks/ground_states.py
python -B extensions/manuscript-checks/spectrum.py
python -B extensions/manuscript-checks/phase_spectrum.py
python -B extensions/manuscript-checks/periodic_examples.py
python -B extensions/manuscript-checks/robustness.py
```

C++ 从四列所有初始竖态开始，依次枚举横向、上斜和下斜端点，输出带黑格掩码的边。Python 按竖态、黑白占格及全部端点选择分别计数。程序按伴随矩阵给出的次数界逐项检验分式恒等式。两个锚点的三组结果必须分别一致。每行熵的小数值用有理二分逼近正根后取自然对数。

高度 76 时共有 152 种白集、209253103220647934237233752 个占格局面、2013046089891602593648016225599488 个带表构型。按不同格点集合统计时行号固定。论文第 10 至 12 节给出推广到任意 $76n$ 的系数公式与 Zeta 函数。第 8、9 节的两个最早时限公式另由[边界闭包与见证](../pairing-supplement/README.md)验证。

## 两条时限公式的形式化推论

[BoundaryPeriods.lean](BoundaryPeriods.lean) 使用第 8、9 节取整公式的右端定义序列。`openShift`、`closedShift`、`gapShift` 证明平移关系，`openExact`、`closedExact`、`gapExact` 证明任意最终平移步长都被 76 整除，也验证首次连续生效的高度为 99、232、232。内核对以 328 行为起点的一整圈检查唯一相位。公式与博弈最优值相等的证明由正文和配对证书给出。在仓库根目录运行

```sh
elan run leanprover/lean4:v4.34.0-rc2 lean extensions/manuscript-checks/BoundaryPeriods.lean
```

## 等差子列与最简分母

第 17 节对 $h=h_0+mn$ 设 $d=\gcd(m,76)$。固定 $d$ 之后，仅需复核 $h_0\bmod d$ 的各类。每个函数共 $1+2+4+19+38+76=140$ 个循环词。程序逐词求最小周期，在整数上用圆分多项式作除法。普通级数检验余量词，二元级数分别检验余量取各值的指示词。以 $h_0\equiv3\pmod{19}$、$m=19$ 的开放时限为例，最小平移周期是四步，而二元最简分母只有三次。

两种边界完整序列的最早平移起点为 99 和 232，最小带权线性表示维数为 175 和 308。边界代价 $e_{\mathrm{per}}-e$ 在一个稳定周期内有 16 项取二、59 项取三、1 项取四。

第 31.7 节在[最小补边计数](../frames/README.md)的基础上，将普通块最优摆法按最早轮数加权。`phase_spectrum.py` 逐项检查七行与七十六行相位的对应及最高次项的非消去。总轮数 $A_{00}(h)e(h)$ 的最简分母为 $(1-x^7)(1-x^{532})^7$。
