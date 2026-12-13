# 七子棋的跨块防守与可守目标的母函数

[合著稿第 20、28 节](../../paper/complete-paper-zh.pdf)收录联合时限与接缝证明。[原始版本](https://github.com/huaxiin/huaxin_math_lab/tree/818a7e12ef9850dcc8e1b02bdecc12ef953ac709/extensions/deadlines-22)保留独立稿。普通 28 行条带的防守证书见[独立附件](../strip28/README.md)。本包关心能保证在多少轮内取得配对。

## 主要结论

对 n 道不交接缝，每道只有跨缝的 24 条竖七和 6 条斜四。每道预置 0、1 或 2 枚黑子，总数 j。给定每道的枚数后对具体位置取最坏值。黑先全封时限是 6n + ceil((n+j)/2)，白先全封时限是 6n + floor((n+j)/2)。白先时恰有一道预置三黑也适用。公式计数的是白棋手数。正文给出延迟应手的条件、下界策略及三元有理母函数。重叠时另见推论的间距条件。

普通四列块 T_h 的时限指单个局部棋盘上保证取得保护配对的轮数。高度 14 到 22 的上界依次为 17、19、21、23、25、28、30、38、42。高度 15 的 19 轮原来已有本地证书，此处提供另一种更短的分类办法。这组上界仅用七至十一行端块。再加入更高端块时，高度 21、22 的上界可分别取 37、39。[合并时限表](../deadlines-18/README.md)。单端块 C_7、C_8、C_9 的双时限分别精确为 (6,11)、(9,13)、(10,15)。C_10 与 C_11 的双时限保证分别为 (12,18) 与 (20,22)，只证上界。数对的第一项是可转入配对的轮数，第二项是在同一应手策略下全部目标都已有白子的轮数。

## 仓库中的证书

本目录保留五个十一行证书分片，十行证书复用同级 [cap10](../cap10/README.md) 的四个分片。保留原目录结构即可，程序自动按顺序读取，不需要手工合并。这里核验的是单端块 $C_{11}$，和带额外格的 $J_{11}$ 是不同问题。

只检查仓库文件的 SHA-256 及两份大证书解压后的长度和散列，可以运行 `python -B check.py --part integrity`。只核对切分和时限相加，可以运行 `python -B check.py --hash --part geometry`。`geometry` 先按本包的证书验证高度 14 至 22，再以十四行单端防守和余四格引理为前提，逐首着检查高度 21 至 28 的合并上界。局部策略的逐分支检验另由回放器完成。完整回放方法见下。

## 核验

需要 64 位 Python 3.10 或更新版本和支持 C++17 的 g++。仅用标准库。Windows 可把 python 换成 py。CXX 环境变量可以指定 g++ 的路径。请勿使用 Python 的 -O 开关。所有命令均在解包目录运行。

```text
python -B check.py --hash
python -B check.py --part seam --all-black
python -B check.py --part openings
python -B check.py --part caps --height 9
python -B check.py --part opponents
python -B check.py --part geometry
python -B lean.py
```

第一行会跑完全套 Python 与 C++ 复验，先按 SHA256SUMS 检查完整性。第二行会逐一尝试接缝普通递推中的所有相关黑着。其余各行可按兴趣单独运行。完整检查可能用时较长，十行和十一行端块分别要重放 588,720,972 和 2,047,066,281 条代表黑着。完整检查在一般桌面电脑上可能需要数小时。程序将编译产物放在临时目录中，用完清理。证书不会被解压到原目录。几何及钟数相加的检查读入的是既定端块时限，仅运行这一项不能复核端块时限本身。

完整检查如要同时复验 Lean，可运行

```text
python -B -X utf8 check.py --hash --all-black --lean
```

Lean 版本固定为 `leanprover/lean4:v4.34.0-rc2`。先用 elan 安装该工具链，或直接以 `python -B lean.py <lean程序的完整路径>` 指定对应的可执行文件。该检查也需要同一版本的 leanc。无需 Mathlib。源文件使用 UTF-8。[合著稿源文件](../../paper/complete-paper-zh.tex)由 XeLaTeX 编译。

## 哪一项由什么验证

- `interface.py` 检查若干有限规模下的等级公式，`middle.py` 和 `horizontal.py` 核对中央局和横向计数。一般乘积定理、区间规约、无穷局面的论证和拼接证明见正文。
- `PortModel.lean` 定义二十格棋局、配对判据和证书语义。由 `PortProof.lean` 验证六轮的精确时限及准备策略。两个 dat 文件仅作建议应手。`make_port.py --check` 可核对它们的生成。
- `StripGeometry.lean` 验证从端块经四列棋块到任意整数列的目标包含关系。它的前提是端块的防守不变量。
- `SeamModel.lean` 证明短横截集的递归覆盖检验可靠，`SeamProof.lean` 验证四个包含断言、坐标以及计时恒等式。`seam_lower.py` 另行枚举极小横截集，检查反制配对并核对母函数前九个长度的系数。
- `seam.cpp` 独立生成接缝的 30 条目标，对 48 个格子的 1128 个预置双黑位置按轴反射归为 300 类，检验每类在黑步之后可否延期应手。另含截到中间六行和删除一行的检验。
- `replay.cpp` 独立检查所有白方证书。每个 cap 文件覆盖全部开局。first 文件只证明 `join.py` 明列的首黑与首白，镜像和切口由该脚本在完整棋盘上应用。replay 的输入是解压后的字节流。核验器从几何重新建图，校验实际落子、全部黑着的代表关系、配对表、时限和每次局面复用，没有把散列相等当作局面相等。
- `lower.cpp` 检查黑方证书。由白方每一手合法应对反推无解，配对失败时逐对枚举。lower 文件名的两个预算是已排除的 (K,Q)。
- Lean 有限算例使用 native_decide，依赖原生编译过程。大规模 C++ 复验和正文中的一般策略合成没有被写成 Lean 定理。

## 重建有限证书

发布包中的检验器和生成器是两个不同的程序。仅做复验时无需重建。若需重建，请另设工作目录，避免覆盖原证书。以下命令示范怎样按同样的预算另做搜索，编译时不要定义 NDEBUG。搜索受启发式和缓存规模影响，未要求重建的策略和证书逐字节相同。以独立核验通过为准。

```text
g++ -O3 -march=native -std=c++17 generate.cpp -o generate
g++ -O3 -march=native -std=c++17 adverse.cpp -o adverse
g++ -O3 -march=native -std=c++17 roots.cpp -o roots
./generate 7 6 11 19 17 out7.bin group
./generate 8 9 13 20 18 out8.bin light
./generate 9 10 15 22 20 out9.bin group
./generate 10 12 18 22 20 out10.bin group
./generate 11 20 22 23 21 out11.bin
./roots 8 8 13 20 18 first8.bin 0 1 1 4 4 1 5 1 8 4 9 1 12 4 13 1 16 4 17 1 20 4 21 1 24 4 25 1 28 4 29 1
./roots 9 9 14 21 19 first9.bin 0 1 2 1
./adverse 7 5 14 19 black7.dat
```

未压缩的白方建议文件首字节包含缓存规模和化简模式。其余字节按深度优先顺序存放复用标志、策略分支、白方落点或叶子的配对表。带选择的落点 0 表示用核验器可直接重算的优先着，其余按格号加一记录。黑方建议文件由指定黑着和标记 64 组成。检验器要求完整消费文件，损坏、截断或多出内容都会拒绝。

## 数据完整性

工作区早期一份十一行端块文件在偏移 981,434,368 后缺少 4,096 字节，原样回放时被拒绝。根据生成过程重算缺段后，核对后续 2,000,000 字节的衔接，又分别对完整的未压缩文件和本包中的压缩流从第一步到最后一步独立重放。这里给出通过核验的解压后字节信息，便于识别不同副本。

| 文件 | 解压后字节 | 解压后 SHA-256 |
|---|---:|---|
| cap10-12-18.gz | 1,361,989,990 | `2cbdc9c6d01c2491c5c8019803fa808a59b1d115891453cde3abd6634ba091cb` |
| cap11-20-22.gz | 2,534,989,031 | `6f6ebe450f97dc5afc174cb0eff2dd334c58eca30f6d7d0ec02b077f18aa022f` |

SHA256SUMS 记录本包其余文件的精确字节，包括本目录的压缩分片。十行分片在 cap10 的清单中，两份完整解压流的散列另由 check.py 核对。

## Verification in English

Keep the sibling `cap10` directory. The verifier reads both split gzip streams directly. Run `python -B -X utf8 check.py --hash --all-black --lean` with Python 3.10+, g++ for C++17, Lean 4.34.0-rc2 and its C compiler. To check just the geometric joins and the sums using the given deadlines, run `python -B -X utf8 check.py --hash --part geometry`. The finite cap strategies are verified in C++. The finite Lean checks in this archive use native compilation. The upper bounds for T14 to T22 concern a single four-column game, not a global deadline for the infinite strip.

