# 四行棋块的横向换应与精确计数

[合著稿第 30 节“四行加强模型的区间换应与最简递推”](../../paper/complete-paper-zh.pdf)给出内外行的代表选择、实战应手及计数证明。左对齐横线的三状态母函数见第 28.2 节。普通条带的空盘防守另见[二十八行证明](../strip28/README.md)。

## 结论和范围

每个对齐的四乘四块含指定的十二项竖斜任务。各行另给任意水平区间。
在这个加强模型中，我们给出可守的充分必要条件和按实战黑着逐轮运行的应手。
外行可守所有横十五，内行可守所有横十二。这两个长度在保留指定竖斜任务时最优。
在保留十二项内部任务的同一模型中，只加一条横七也不可守。

按每行允许的起点组数 n 和水平长度上限 L 计数。长度下限为 8。
上限不小于 15 时，整层四行的最小最终递推阶数为 478800。
论文还处理任意层数，证明了以宽度、层数为自变量的一族二元母函数及其全部混合偏导数代数无关。

## 检查

在本目录用 Python 3.10 或更高版本，保持断言开启。第一行不需第三方包。
第二行另需 Lean 4.34.0-rc2 及配套 leanc。通过 elan 安装该版本后可直接使用。
第三行是可选的独立重新生成，另需 g++ 支持 C++17，或把 CXX 环境变量设为兼容编译器路径。

    python -B check.py --hash
    python -B check.py --hash --lean
    python -B reconstruct.py

`--hash` 按 `SHA256SUMS` 核对文件内容，程序还会重新执行数学检查。原稿与先前的复验记录见[原始版本](https://github.com/huaxiin/huaxin_math_lab/tree/74bfed347c54767daf405c0c4d12941070d68233/extensions/horizontal-series)。

* OuterModel.lean 及 OuterProof.lean 用 native_decide 检查五种强制准备、同时换应的局部策略和二十格辅助游戏最优八轮。Lean 仅核验这些有限命题。保留了所依赖公理的输出。
* make_port.py 与 switch.py 生成本地证明数据。--check 只在内存重建后按字节对照四个 .dat 文件。middle.py 提供底层求解器。
* review.py 独立重放换应策略的每个可达分支，以二分图增广路检查终局。
* online.py 提供四行防守程序。direct.py 直接枚举代表和配对。stress.py 比较区间算法并模拟实战。
* outer.py 按外行的链约束生成整数转移矩阵。inner.py 检验内行的闭式及独立分段枚举。
* algebra.py 以整数矩阵恒等式和有限域计算核验 polynomials.json 中的首一多项式。每一列从最高次到常数项排列，不含自由因子。每步将根乘以相应的 2 的幂才能恢复实际计数。
* recover.cpp 仅在 reconstruct.py 中用于寻找候选递推。结论不依赖拟合或某一个模数下的线性复杂度。

## 实战接口

    from online import Game, all_minimum
    g = Game(5, all_minimum(5))
    print(g.play((3, 1)))

第一参数是四列块数。自定义横线列表的每一项为 (行, 左列, 右列)，两端都含在内。
落子坐标为 (列, 行)。行列均从零开始。g.play 返回白应。后续黑着可为任意当前空格。
当起始局面不符合判据时会抛出 ValueError，含第一个发现的短横线或失败链。
