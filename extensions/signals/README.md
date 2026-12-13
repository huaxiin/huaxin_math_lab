# 单线攻时、端点拼接与应手视野

[合著论文](../../paper/complete-paper-zh.pdf)与 [LaTeX 源稿](../../paper/complete-paper-zh.tex)在“单线攻时、端点拼接与双线防守”一节中给出五项结果的构造和证明。五格例子说明端点预置的胜负表会遗漏交点处的应手冲突。七行周期表把端点判据用于普通七连的防守。[上游原始专题与证书（818a7e1）](https://github.com/huaxiin/huaxin_math_lab/tree/818a7e12ef9850dcc8e1b02bdecc12ef953ac709/extensions/signals)

| 研究问题 | 结论和适用范围 | 可运行的例子 |
|---|---|---|
| 单条线上，黑最快几手赢 | 取最短致胜链的组数 $m$，所需黑着恰为 $1+\lceil\log_2 m\rceil$。找不到致胜链时白可固定配对。 | [区间比较](intervals.py) |
| 不同目标能否只通过端点相接 | 只在各列端点共用格子的区间目标族，可用图上的圈和附加三格目标判定。 | [小局面比较](ends.py) |
| 这种拼接能守多少行 | 限定上述表示方式，恰为七行。若再要求各组独立，七行所需最大组的最小尺寸为八格。允许在内部共用格子时，[双线证书](../two-lines/README.md)给出七行和八行的六格构造。 | [周期表与窗口权重](pattern.py) |
| 白决定应手时需要看到多远 | 以可守中局为前提，保证接下来 $t$ 手的判定半径为 $6\cdot2^{t-1}$。最坏例子是预先布置的局面。 | [折线构造](zig.py) |
| 空盘上按黑子数选线能守多久 | 指定规则至少守住前 14 手，存在第 17 手击破这一规则的棋谱。尚未判定它最早何时失败。 | [棋谱回放](play.py) |

普通空盘不受端点模型的限制。[28 行防守](../strip28/README.md)仍然适用。普通七子棋全平面的胜负问题仍待解决。

## 复核

在本目录使用 Python 3.10 或更新版本运行。五个程序只依赖标准库。小规模枚举用于检查例子，未代替一般证明。

```sh
python -B intervals.py
python -B ends.py
python -B pattern.py
python -B zig.py
python -B play.py
```

Lean 4.34.0-rc2 仅覆盖部分引理。[Local.lean](Local.lean) 给出视野半径上界。另三个模块针对特定路径局面，涵盖进攻、时限和单端唯一应手。任意区间的逆向推导、端点拼接分类、窗口计分及四方向规则的下界见合著论文中的数学证明。

```sh
lean Local.lean
LEAN_PATH=. lean -o LineGame.olean LineGame.lean
LEAN_PATH=. lean -o Gap.olean Gap.lean
LEAN_PATH=. lean OneEnd.lean
```

PowerShell 下可先执行 `$env:LEAN_PATH = "."`，再去掉各行开头的 `LEAN_PATH=. `。选题沿用曹敦行提出的分块、配对和区间粘合方向。OpenAI Codex 辅助扩展推导、编写程序、核验和整理研究笔记。
