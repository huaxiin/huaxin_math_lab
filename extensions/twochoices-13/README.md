# 七子棋的双应点限制与八轮进攻

[合著论文 PDF](../../paper/complete-paper-zh.pdf) · [TeX 源码](../../paper/complete-paper-zh.tex) · [上游固定版本 818a7e1](https://github.com/huaxiin/huaxin_math_lab/tree/818a7e12ef9850dcc8e1b02bdecc12ef953ac709/extensions/twochoices-13)

合著论文“预定应手、历史依赖与双应点限制”中的“同一空位集合与三种应手”用五格说明为何同一黑点会需要三个应点。“双应点表与八轮进攻”给出普通棋盘的数值反例，并用两种落子次序证明关键引理。“双应点表的覆盖率与同局反复失准”进一步给出密度界和四列局部例子。

## 结论与量词

- 固定一套始终能阻止黑七连的策略。每个黑着格预报最多两个白方应点。白可以看全部历史自由改选、在框外落子或停手。对任意这样的预报，在普通 13 行 631 列或 67 行 67 列的空框内，存在一条至多八轮的走法，在该框中发生某次实际的白应超出预报。
- 高度 13 是本文四向线性计数判据的确切门槛。对于有普通防守的高度，该结论排除双应点策略。它没有给出普通棋盘上黑的必胜策略，也没有断定高度 7 至 12 的双应点可行性。
- 任意有限线性目标族的计数界为 14E ≤ 9V。满足文中的四方向限制时为 8E ≤ 5V。一般线性目标族是任意两条目标至多共一个点，四方向限制见 `Spokes.lean` 中的 `fourDirections`。
- 将所有真七连分六类，得 4W ≤ 15N。对越来越大的方框，受保护的真七连比例至多 15/16。以 Φ = 4W − 15N 迭代得到同一局中的定量结论。一个格子的三种应手是在从同一状态出发的不同分支里比较。一次真实偏离一定是落在框内且不在两项预测中的白着。
- 13 至 28 行普通防守的存在性来自合著论文“二十八行防守与独立接缝的完整分类”。守和证书见 [strip28](../strip28/README.md)。本目录中的双应点下界可独立检验。

## 独立复核

在仓库的 `extensions/twochoices-13` 目录运行这些命令。Windows 上可把 `python` 换成 `py`。Python 3.10 及以上，无需第三方包。

```text
python -B check_bounds.py
python -B small.py
python -B plane/build.py
```

第一条直接生成三个矩形内的坐标目标，逐一核对格对无重复，核验主要数值，并回放五格例。第二条逐手回放 `T7defence.json` 覆盖的 28 种首着和 728 个两轮分支，附两个有限例和 T6 见证。局部 T7 用横四、斜四、竖七，普通矩形反例只用真七连。前两条命令不充当一般定理的证明。

第三条要求 Lean 4.34.0-rc2。可将对应 `lean` 可执行文件路径作为脚本的第一个参数。脚本使用新临时目录，按依赖顺序逐个编译 36 个模块，拒绝未完成证明、原生判定器及新增公理，不依赖 mathlib 或预制的 olean。若通过，末行含 `PASS 36 modules`。原始编译记录见[上游日志](https://github.com/huaxiin/huaxin_math_lab/blob/818a7e12ef9850dcc8e1b02bdecc12ef953ac709/extensions/twochoices-13/lean-pass.log)。

### 形式化入口

- `Circuit.lean` 与 `Dynamics.lean` 定义有限目标、箭头、圈和局部安全条件。策略可以保留任意历史，规范中也允许停手。
- `Bound14.lean` 的 `Flex.Board.linearBound` 和 `Bound16.lean` 的 `Flex.Board.planeBound` 分别证明两种计数界。第二个结论写作 16E ≤ 10V。两者只需前述局部安全条件。
- `Relay.lean` 的 `Side.cut` 是两种落子次序的核心。`Spokes.lean` 的 `Side.unshared` 配合 `Lattice.lean` 的 `grid4` 实现四向加固。
- `PlayTree.lean` 中 `Plan` 的状态类型任意，`Reach` 只追踪实际可达的走法。在框内以回复等于当前黑着编码停手，`can` 要求非停手。对框外的依赖可保存在状态中。
- `Forecast8.lean` 的 `simulation` 证明八轮内所有实际应手都落在预报中时可导出局部安全规则。`Sixteen.lean` 证明十六分之一的计数缺口及 `no13`、`no67`。`Breach.lean` 给出 `eight13`、`eight67`。
- `Density.lean` 的 `manyChoices`、`repeatedErrors` 独立处理同一局的两种结论。无限条带上迭代取新框是正文推论。高度至多 12 的一般障碍见 `Barrier.lean`，一般 k 的上确界由正文推导。
- 形式化验证有限模型中的数学蕴含。将实际规则投影到该模型、解释无穷区域及文献关系仍需阅读正文。

## 文件完整性

`SHA256SUMS.txt` 给出除清单本身外各文件的 SHA-256，路径均相对本目录。在 `paper/` 目录用 XeLaTeX 连续编译 `complete-paper-zh.tex` 两次可重排合著论文。数学图由 TeX 与 TikZ 绘制。

