# 周期计数、区域防守与接缝的核验

在仓库根目录使用 Python 3.10 或更新版本及支持 C++17 的 g++ 运行下列命令。程序在临时目录编译、生成横截集并重放有限搜索。

```sh
python -B extensions/manuscript-checks/verify.py
```

| 程序 | 核验对象 |
| --- | --- |
| ground_states.cpp、ground_states.py | 逐行生成零损失图，核验 880 个状态与 3,878 条边、首返分式、无黑路径界和开放带的同端点替换。 |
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
python -B extensions/manuscript-checks/periodic_examples.py
python -B extensions/manuscript-checks/robustness.py
```

C++ 从四列所有初始竖态开始，依次枚举横向、上斜和下斜端点，输出带黑格掩码的边。Python 按竖态、黑白占格及全部端点选择分别计数。程序按伴随矩阵给出的次数界逐项检验分式恒等式。两个锚点的三组结果必须分别一致。每行熵的小数值用有理二分逼近正根后取自然对数。

高度 76 时共有 152 种白集、209253103220647934237233752 个占格局面、2013046089891602593648016225599488 个带表构型。按不同格点集合统计时行号固定。论文第 7 节给出推广到任意 $76n$ 的系数公式，第 8 节用同一图证明开放边界的七十六行增量。
