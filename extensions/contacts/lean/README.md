# 局部协作博弈的 Lean 4 证明

[主要定理](Main.lean) · [八行块坐标](Targets.lean) · [二十四行反例](Band24.lean) · [研究笔记](../note-cn.pdf) · [共用校验器](../../mb-lean/README.md)

[验证摘要](verification.txt)列出通过的模块与各定理的计算依赖。[62 份白方证书的校验值](packets.csv)供复算比对，实际验证从坐标和策略重新进行。

本目录单独验证笔记中的局部博弈。它与[全平面 (7,8,7,7) 定理](../../braid/README.md)共用有限博弈的基础定义和白方校验器，两组证明各自独立。

## 能从定理读出什么

每个八行块有 32 个格，编号为 $4y+x$。基本任务族为 [Targets.lean](Targets.lean) 中的 `core`。内部竖七有 8 条。另一个问题考察 32 个窗口，每列取起始行 $-3$ 到 $4$ 的竖七，并只承诺防守它们与本块的交集。窗口数和内部竖七条数不能混用。

| Lean 定理 | 数学结论 |
|---|---|
| `fixed_windows` | 黑首着之前就选定要守的窗口，最多能保证 11 个 |
| `adaptive_windows` | 看见黑首着后选定并保持承诺，最多能保证 17 个 |
| `internal_choices` | 仅首着 4、8、20、24 有例外。其余 28 种首着后可以指定全部 8 条内部竖七 |
| `class_count` | 对每一种例外首着，256 种内部竖七子集中恰有 160 种可以指定 |
| `one_pair` | 将 `core` 换为 `H ++ [P]` 后，每种首着都可同时保护全部 8 条内部竖七 |
| `loss_budget` | 对任意有限二叉拼接及每块的承诺，给出总失守数的精确最坏值 |
| `Events.splice` | 两个主任务各自可守的独立块，至多一个发生指定失守事件的充要条件是两块的容量之和至少为 2 |
| `band24` | 对含 150 个指定目标的加强型四列二十四行块，黑有至多 18 手的攻击证书 |

四种例外下的条件可以直接计算。设第 0、3 列选中的内部竖七数分别是 $u,v$。当且仅当 $u\le 1$ 且 $u+v\le 2$ 时可守。[Internal.lean](Internal.lean) 把 256 种选择逐一规约到可守证书或反例。[Windows.lean](Windows.lean) 处理任意窗口子集向各端计数的规约。[Bounds.lean](Bounds.lean) 调用 [Sweep.lean](Sweep.lean) 遍历 $5^8$ 种计数向量并证明反例覆盖所需范围。

### 多块为什么能给出精确值

在 [Site.lean](Site.lean) 的模型里，某块第一次被黑进入时，白方必须按该块的名额选定窗口。每轮黑方任选一块落子，白方任选一块应手。模型允许空应，已从相关目标中消失的格视作空着。统计的是继续对局时全黑的内部竖七总条数。

设一共有 $n$ 块，其中 $m$ 块的名额恰为 17。如果有名额超过 17 的块，就无法兑现全部承诺。否则，白方能保证总失守数不超过 $r$ 的充要条件为

$$r\ge\left\lceil\frac{n+m}{2}\right\rceil.$$

[Arena.lean](Arena.lean) 给出白方的可加上界证明，[Pressure.lean](Pressure.lean) 给出黑方的可加下界证明。[Upper.lean](Upper.lean) 和 [Lower.lean](Lower.lean) 分别建立单块所需的性质。[Layout.lean](Layout.lean) 对拼接树归纳，两界相合。[Main.lean](Main.lean) 把局部假设逐一落实到已检查的证书。

[Events.lean](Events.lean) 采用另一种计数方式。每块只记失守与否，同块发生多次失守仍只记一次。其拼接判据只用于文件中定义的双块模型。

## 从空目录复核

在仓库根目录运行以下命令。需要 Python 3.10 或更新版本、支持 C++17 的 GNU g++ 和所列 Lean 工具链。建议至少留 10 GB 临时磁盘空间。

```sh
elan toolchain install leanprover/lean4:v4.34.0-rc2
python -B extensions/contacts/lean/verify.py
```

程序先编译可靠性证明并检查随包提供的黑方证书。接下来从 [flex.cpp](../flex.cpp) 提取 62 个代表性白方局面的策略，生成证书并用 Lean 逐一重放。[Cover.lean](Cover.lean) 和 [Transfer.lean](Transfer.lean) 通过包含关系和上下翻转把代表局面的保证转到所需目标。最后一行应为 `PASS all Lean contact theorems` 加总时间。

* 加 `--core` 跳过白方证书的重新生成和重放，也不编译 `Main.lean`。此时部分结论仍以白方局面表可守为前提。
* 加 `--keep 新目录` 保存该次运行使用的中间文件和生成的 Lean 模块。
* 黑方的二十四行证书可用 [make24.py](make24.py) 生成。其余黑方证书的提取和编码见 [extract.py](extract.py) 和 [collect_attacks.py](collect_attacks.py)。正常复核直接检查随附数据。

Lean 对字节序列验证每一步推理规则。大型有限计算使用 `native_decide`，依赖 Lean 的原生编译器和运行时。证明不以 C++ 程序输出的胜负或现成日志作为公理。

## 哪些结论需要另看

笔记中的其他试验，包括指定准备局面下的四次换应、改变升级时机的统计，仍由原有程序复核。二十四行反例针对固定附加任务，不能推出普通二十四行条带黑胜。以上定理都没有解决普通全平面七子棋。
