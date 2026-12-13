# 普通七子棋中局的配对时限与二元母函数

[合著稿第 29 节“普通矩形的中局与面积增长率”](../../paper/complete-paper-zh.pdf)从一个 7×7 实盘开始。黑白各有 22 子，逐一考察五种首黑着可以看出白可守而当前没有保护配对。后续小节给出时限公式、面积增长率和二元母函数的代数无关性证明。

这些结果处理普通矩形的中局。白为 Breaker。计数按黑白等子的不同布局，各轮次合在一起，每个布局只取一次。普通条带的空盘防守另见[二十八行证明](../strip28/README.md)。面积估计的常数极小，不宜用来预测小棋盘。

## 核验

在当前目录运行以下命令。需要 Python 3.10 或更新版本，保留断言，不加 -O。Windows 可把 python 换成 py。

```text
python -B -X utf8 check.py --hash
python -B -X utf8 check.py --hash --lean
```

两行任选其一，第二行加上 Lean。Python 脚本只依赖标准库。Lean 使用 leanprover/lean4:v4.34.0-rc2，需安装同版本的 lean 与 leanc，无需 Mathlib。也可以用 python -B lean.py <lean 可执行文件的完整路径> 单独运行。临时编译文件放在系统临时目录。矩形坐标从左上角起算，横向在前。

- board.py 直接读取黑白空布局，枚举真实连续七格，从零生成剩余目标。对小盘做极小极大搜索。grid(f,h) 返回指定棋盘的行，f≥5 且 h=7+4r，B 黑、W 白、英文句点为空。
- gadgets.py 检查隔离排列的三个时限公式所用的有限算例。极小极大检验对 d 与全封手数分别取最优白着，白可跨区应手。仅在子局中对格名作置换以共享状态。所有已无任务的空格仍计入剩余步数。最早时限 e 的普遍证明见正文。
- markers.py 核对插入标记的尺寸、平衡能力、邻域和若干整个矩形内的胜线。它不依赖对局模拟。
- OrdinaryModel.lean 和 OrdinaryProof.lean 检验两张最小局面的坐标、没有当前配对以及所有首黑后的存在白应，并检查最多四空格的有限判据。使用 native_decide。任意尺寸的几何、极限和代数无关性论证见正文。
- `--hash` 按 `SHA256SUMS` 核对文件内容。先前的编译记录和单篇手稿见[原始版本](https://github.com/huaxiin/huaxin_math_lab/tree/74bfed347c54767daf405c0c4d12941070d68233/extensions/ordinary-seven)。

## 计算示例

```text
python -B -c "from board import grid; print(*grid(11,27),sep=chr(10))"
python -B -c "from gadgets import clocks; print(clocks('ABCC'))"
```

第二行的输出为剩余空格数、最早时限、保证时限、全部目标均含白的保证白方手数。排版[合著稿源文件](../../paper/complete-paper-zh.tex)的方法见[仓库说明](../../README.md)。
