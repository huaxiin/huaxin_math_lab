# 周期棋块、接缝与局部模块的核验

在仓库根目录使用 Python 3.10 或更新版本及支持 C++17 的 g++ 运行下列命令。程序在临时目录编译、生成横截集并重放有限搜索。

```sh
python -B extensions/manuscript-checks/verify.py
```

| 程序 | 核验对象 |
| --- | --- |
| seam_checks.py、seam_search.cpp | 30 条跨缝目标的极小横截集、黑方反制和白方应手。单接缝在白先、预置一黑、预置两黑时的封完时限分别为 6、7、7。 |
| seam_capacity.py | 接缝的静态横线容量、中心两行所需的 14 个对子，以及四行端块的封完时限。 |
| period_seven.cpp | 28 格和 25 条目标的七行周期棋块可在 12 轮内保证配对。 |
| barriers.cpp | 五白极小分离屏障的 16 种平移类型与 4 个反射代表。 |
| module_checks.py | 两点边界的反例、可重复四行模块的方向覆盖、配对时限 6 与封完时限 8。 |
| excitations.py、excitation-witness.json | 76 行周期中的白子、对子及 24 个独立三格组。 |

数值所用的博弈规则和证明见[中文论文](../../paper/complete-paper-zh.pdf)。黑方扫描下界另见[竖斜联合扫描](../scan-diagonal/README.md)。
