# 普通七子棋在二十七行无限条带上可守和

[合著稿中的二十七行证明](../../paper/complete-paper-zh.pdf) · [LaTeX 源稿](../../paper/complete-paper-zh.tex) · [108 种首着的白应](openings.csv) · [Lean 最终命题](Witness.lean) · [核验入口](check.py)

黑先，每次一子，无禁手。白能阻止黑在 $\mathbb Z\times\{0,\ldots,26\}$ 的横、竖、两向斜线上占满连续七格。普通规则下，先手也有不败策略，故博弈值为和。删掉外侧行或限制列数仍可防守。此处保留按首着选择切口的策略。相邻目录的十四行单端证书复用本目录的有限局，将可守范围扩展到高度 28。[二十八行证明与复验](../strip28/README.md)

## 先看两手

每四列为一组，组内列号为 $0$ 至 $3$，行号为 $0$ 至 $26$。黑首次进入一组后，白再确定这组的切口。每条真实七连都含有至少一个组内目标。组内目标为横四、两向斜四及竖七，共 159 项。

- 黑先落 $(0,12)$ 时，白应 $(0,14)$，本组分成 16 行和 11 行。
- 黑先落 $(2,12)$ 时，白应 $(1,13)$，本组分成 14 行和 13 行。下一次黑进入前 14 行时，54 个合法落点都有对应的白应。例如黑下 $(1,8)$，白应 $(2,10)$。
- 黑去别的组，或改攻未受攻的一端，当地防守独立继续。这里没有假设黑会按固定次序访问两个区域。

首着按反射分成 28 类。27 类在首应后可以继续切分，一类使用 54 个第二手分支。未受攻端依靠独立核验的单端十三行证书。受攻端的跨界目标可通过一对虚拟辅助格转移一次白应。合著稿列出了单端十三行应手、全部反射代表、特殊分支次应和跨界换应图。

## 运行检查

进入本目录。只需 Python 3.10 或以上的标准库即可做前三项检查。Windows 上也可以用 `py` 代替 `python`。

```sh
python -B check.py --hash
python -B coverage.py
python -B test_audit.py
```

第一条命令比对本目录的文件摘要，执行两套几何核验，再从开局表重建 Lean 数据并逐字比对。第二条计算这张首应表单独用于各高度时尚未覆盖的开局数。高度 28 的完整防守另用两个十四行单端块。第三条命令在内存中构造七组错误数据，要求程序能发现缺失开局、非法覆写、漏防斜线等问题。

下列检查需装有 GNU g++ 或 clang++ 并支持 C++17。若有多个编译器，可用 `CXX` 指定可执行文件路径。编译在临时目录进行。压缩证书以二进制流解压，程序不会借助网络服务。小样本测试还应拒绝四份刻意破坏的证书。

```sh
python -B check.py --smoke
python -B check.py --only last13
python -B check.py --full
```

完整回放按批串行进行，可能需要数小时。可将以下批名交给 `--only` 分开运行，十三批全部通过才完成有限策略核验。每批只读本批文件，无须重新搜索。

| 核验对象 | 批名 | 根条目数 |
| --- | --- | ---: |
| 单端十三行 | `front13`、`reply13`、`last13` | 398 |
| 首应后直接切分 | `small`、`e5b18`、`two`、`e4b9i0`、`joints`、`low`、`five`、`near` | 33 |
| 特殊首着的第二手 | `bridges`、`hard` | 58 |

按原格号及全部目标相同去重，489 个根条目对应 309 张表。最大子局用到 41 个活格，含辅助格。回放共验证 110,370,258 个决策节点和 1,719,365,870 条代表黑着分支。决策节点和代表黑着分支按检查到的记录计数。

## Lean 4 的复验范围

使用锁定版本，无需 Mathlib。

```sh
elan toolchain install leanprover/lean4:v4.34.0-rc2
python -B check.py --lean
```

若已经安装工具链，可直接运行第二行。也可用 `python -B lean.py /path/to/lean` 指定 Lean 的位置。一次运行全部检查可用 `python -B check.py --hash --lean --full`。

最终命题为 `StripBook.ordinary27 (localGames : All bases) : RealDefense`。它有一个明确前提，十三份目标清单中的所有有限游戏都可守。

- [Relay](Relay.lean) 与 [First](First.lean) 处理一次换应、任意多组同时防守、限制棋盘、实盘补走及首着后局面。
- [Cut](Cut.lean) 和 [Book](Book.lean) 证明切分和开局规则保留可守性。每步只能使用已经得到的结论。
- [StripGeometry](StripGeometry.lean) 与 [Plane](Plane.lean) 把策略作用到整数列与 27 个实际行号。
- [Witness](Witness.lean) 将全部数据代入。以 `native_decide` 检验 388 次切分和 6 张应手表，信任范围包括 Lean 编译器和原生执行。这里未将 C++ 证书回放本身形式化。

## 证书格式和计算边界

`plans.json` 按 `cap13`、`T27` 区分两层开局，`line` 记录一手或两手黑白着法。局部格号为 $4t+x$，$t=0$ 在切口处。下端的原始行号为 $a-1-t$。两个 `pieces` 给出棋块或有限策略的编号、平移和可选反射参数。所有索引从零开始。

- 每行 `.goals` 先给目标数，再以十进制位掩码给出各个目标。编号 $i$ 对应二进制第 $i$ 位。每份 `.gz` 是有限应手记录。`.out` 是期望回放结果，核验器必须重新计算并比对。
- [geometry.py](geometry.py) 按位掩码检查余项。[review.py](review.py) 独立用坐标集合验证 108 种首着展开后的 320 个局部历史，以及平移意义下的 360 种真实七连。[writebook.py](writebook.py) 重建 `cuts.dat`，Lean 自己验证其数学含义。
- [verify.cpp](verify.cpp) 核验十批轨迹。[checkgraph.cpp](checkgraph.cpp) 核验另外三批 `e5b18`、`two`、`e4b9i0`。两者都要求每个代表黑着有合法白应，检查其余黑着确有支配代表，再校验配对端点和完整的重标号目标表。散列仅用来定位。放弃的搜索分支不构成已证节点。
- [encode.cpp](encode.cpp) 和 [finder.cpp](finder.cpp) 是生成应手记录的工具，回放无需运行它们。搜索器的成功标记和任何散列猜测均不能代替回放。输出中的 `k`、`q` 是局部计时，二十七行证明只用可守性。余四格的论证给出 $d(27)\le52$，结合自适应扫描得到 $17\le d(27)\le52$。[下界证书](../pairing-supplement/lower/README.md)

## 研究背景

[Czifra 等，第 III 节](https://arxiv.org/html/2107.05363v1#S3) 在猜想 III.2 之后报告了单端半无限棋盘上进攻方限走前十三列的结果。本目录从有限策略重新建立单端十三行的输入，并给出二十七行策略。双端加强的有限棋盘、普通四列块和无限条带有不同的目标族。[项目综合稿](https://github.com/huaxiin/huaxin_math_lab/blob/218b922e08da1086e6b45b8174a08f735627330f/paper/complete-paper-zh.pdf) 和 [旧指定首应](https://github.com/huaxiin/huaxin_math_lab/blob/218b922e08da1086e6b45b8174a08f735627330f/extensions/opening/seams/README.md) 保留原有研究记录。新策略对同一黑首着可能选择不同的白应。本节源于曹敦行按首着分类推进二十七行防守的研究。合著稿末节列出研究分工和辅助工具。独立稿与原始校验清单可由[原始提交](https://github.com/huaxiin/huaxin_math_lab/tree/1bec15782b27f6fd12004b31e6faba10d6c818ee/extensions/strip27) 查阅。

## English summary

Breaker can prevent every run of seven on the ordinary 27-row strip with columns indexed by the integers. Each four-column group chooses its cut after its first black move. There are 28 reflection classes, with one class requiring a second local reply. The accompanying C++ readers independently replay all 489 component entries. The Lean theorem `StripBook.ordinary27` derives the infinite-strip defense from those component claims. The finite C++ replay remains outside the Lean proof. Use `python -B check.py --hash --lean --full` to check both layers.

