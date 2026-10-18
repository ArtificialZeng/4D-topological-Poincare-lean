# M0：DET 是否能补上四维局部吞并

日期：2026-10-17。范围：只读 GUIDANCE-v2、实际 Newman 接口及主文献；本报告没有新增 Lean 定理、公理或假设结构，没有修改 canonical/reference/guidance。当前 corner 研究保持暂停，状态见 `research/whitney_boundary_realization/PROGRESS.json`。

## 判决

**不能把“P 可缩，因此 π₁(P)=1 是 good group”当作路线 E 的前提已经闭合。** 它只解决选定工作流形本身的群性质；不提供障碍补空间群、代数对偶球、规定边界的圆盘问题或紧支撑吞并同胚。

还存在一个先于 DET 的接口错误：**现有 `localSkeletalAttachmentAt M 4 2 q` 是空泛真命题**，因为它把 `2+3≤4` 作为输入。`relativeNewmanAt M 4 2 q` 同样量化含不可能字段的 `NewmanProblem`。证明这两个字面目标，不能作为四维判决实验成功。

本报告给出若干“自动满足”推论的明确反例，**没有给出删除 codimension 后完整局部吞并命题的反例，也没有证明该新命题**。路线 E 的有意义版本仍未决，不能据此认定其余深节点均已消失。

## 1. 实际接口：目标必须先改成非空泛命题

以下路径均在 `stable435/differential-geometry/DifferentialGeometry/Topology/Engulfing/` 下。

| 已读位置 | 实际内容 | 对 M0 的影响 |
|---|---|---|
| `Newman/Membrane/NewmanLocalAttachment.lean:10–29` | 全称局部附着条件中第16行仍为 `p+3≤n → ...`；结论含全域 `g'`、`G:M≃ₜM`、固定 L、ε 逼近、吞并及紧支撑 | n4/p2 时不需要产生任何几何对象即可由矛盾得结论 |
| `Newman/Induction/NewmanProblem.lean:82–101` | 第99行 `codimension : p+3≤n` 是结构字段 | n4/p2 无 `NewmanProblem` 实例 |
| 同文件 `:112–128` | relative/single-simplex 谓词量化该结构 | 原谓词的四维“实例化成功”仍然空泛 |
| `NewmanTheorem.lean:31–36` | `relative_newman_at` 本来就对任意 n,p,q 已证明 | 它没有绕过维数限制；限制位于量化问题的数据中 |
| `Newman/Membrane/NewmanLocalAttachment.lean:50–52` | consumer 显式传 `P.codimension` | 不能只替换顶端名字、保留原结构而获得四维结论 |
| `Newman/Step/NewmanPreparedAttachment.lean:16–37` | `exists_conclusion` 继续要求 hp，并传入 `inner.exists_engulfing` | 顶层删字段后还必须处理真实内部消费 |
| `Newman/Inner/NewmanInnerIteration.lean:14–25,61` | 递归局部步显式传 hp | 不是一个无关、未用参数 |
| `Newman/Inner/NewmanInnerStep.lean:68,108–111` | hp 用于 exceptional columns 和 protected simplex step | 真正替代必须保留这些输出所需的避障/相对控制 |
| `Newman/Inner/NewmanInnerGeneralPosition.lean:29–36,88–90` | hp 进入一般位置 exceptional-column 构造 | 这里有实质余维几何，不是仅修外层类型 |

这不是要求重写整棵树，而是要求先定义不含 `5≤4` 的问题数据及相应附着结论，并核实旧递归的实际消费接口。另一个并行审计分支负责全反向消费链；上表只记录本分支直接读到的节点。

## 2. 已有局部数据究竟给了什么

`Newman/Data/NewmanLocalData.lean:64–104` 的确只给拓扑开图，无全局 smooth/PL 结构要求。这个指导判断正确。

但其障碍规格仅为有限单纯复形及每个 face 的 `card≤p+1`，包含 chart 中的 `X∩core`。p2 允许一般有限二维多面体、相交片及奇点；它不是已给出的 framed proper disk family。`fixed_affine` 与 `fixed_injective` 也不是代数对偶或补空间条件。

`NewmanConnectivity`（`Newman/Induction/NewmanProblem.lean:13–18`）在 p2 给环境球面映射至多二阶零伦、U 内至多一阶零伦。它**没有量化任何障碍补空间**，也没有 meridian、相交数、对偶球或给定边界 framing 数据。

已全文读 `Local/Obstacle/LocalObstacleAttachmentPreparation.lean`、`LocalObstacleInnerGeometry.lean`、`LocalObstacleInnerModel.lean`。第一源的准备构造只要求 `p+1≤n`（n4/p2 时成立）；后两源确实构造仿射一般位置、pullback、局部保护区等真实数据。但它们没有构造以下 DET 输入：工作四维流形/exterior、proper framed disks、代数对偶球、群环相交式或补空间 π₁ 同构。

## 3. 主文献的真实前提

本节是文献核对，不把纸面定理当作新的 Lean 公理。

[Powell–Ray–Teichner, *The disc embedding theorem and dual spheres*](https://people.mpim-bonn.mpg.de/teichner/Math/ewExternalFiles/DET-and-homotopic-transverse-spheres.pdf)，Theorem A（PDF pp.2–3）要求 good 工作群、局部平坦的规定边界，以及代数对偶球和相应零相交数据，输出同边界的局部平坦圆盘及几何对偶球。§8 的 regular-homotopy 版本把零相交条件放在原圆盘上，仍要求 framed algebraic duals。§7（PDF p.27）在进入圆盘 exterior 前，先用 punctured geometric duals 杀掉 meridians，**证明** exterior→ambient 的 π₁ 同构，再使用 goodness。该文同时说明非交换自由群的 goodness 尚未知；这里不把未知写成“非 good”。

[Freedman–Quinn, *Topology of 4-Manifolds*, Quinn 2013 reformat](https://archive.mpim-bonn.mpg.de/id/eprint/4789/2/FreedmanQuinn-TopologyOf4Manifolds-Reformatted2013.pdf)，§1.8.2 定义 negligible 为实际补空间 inclusion 的 π₁ 同构；§5.2/§5.4 分别保留 transverse spheres / π₁-null transverse capped surfaces 等输入。§10.6–10.7 的 codimension-zero embedding 还含 triad 连通性、有限余链上同调及相交式条件；不只是 ambient group good。该重排版与出版版定理编号不同，不能把它的“5.2”误写作出版版“5.1A”。

**不要再加一个反向误读：** 标准 DET 不总是把“原圆盘族已 π₁-negligible”列作独立先决条件。某些版本正是由代数对偶输入构造几何对偶，再得到 negligibility。缺口是当前 Newman 数据没有该构造的输入；不能把其结论先当成可缩环境的自动事实。

## 4. 三个可直接核算的反例：哪些“自动”推论为假

以下是本报告的初等数学推导，不宣称已 Lean 形式化，也不宣称它们反驳完整的新吞并命题。

### 4.1 环境单连通不推出障碍 negligible

取 P=ℂ×ℂ，S=ℂ×{0}。则

`P\S = ℂ×(ℂ\{0}) ≃ S¹`，故 π₁(P\S)=ℤ，而 π₁(P)=1。

这是标准光滑/局部平坦平面，无 wild embedding。meridian 在 P 中由法向圆盘填充，在 P\S 中不零伦。每个有界 chart core 内的平面片可包含于一个有限二维仿射方形复形，故“图内有限 PL 障碍”不能排除此局部现象。

紧 proper 模型同样明确：B⁴≅D²×D²，D=D²×{0}；补空间是 `D²×(D²\{0})`，群仍为ℤ。

### 4.2 环境 good 不会自动给出避障工作群的 goodness 证明

取两条平行平面 `S=ℂ×{a,b}`，a≠b。则

`P\S = ℂ×(ℂ\{a,b})`，π₁(P\S)=F₂。

紧 proper 模型是 D²×D² 中两个平行 proper disks，补群也为 F₂。这里 ambient 群是 trivial，工作补群却可为非交换自由群；good 群关于子群/商的闭包性质不能使用，因为该补群到 ambient 群的映射不是单射。

这**不证明 F₂ 非 good，更不证明其 goodness 不可证**；它精确说明“P 可缩，所以补群已由已知 trivial-good 结果解决”是无效推理。若不进入补空间，而在整个 P 中使用 DET，则还没有得到避开受保护障碍的结论。若通过 enlargement 使用 good image 条件，也必须证明扩大后仍保留同一相对避障/支撑结论，不能无条件逃回 P。

### 4.3 环境可缩不产生代数对偶球

在 proper 模型 `(B⁴,∂B⁴)` 中，任何闭球面代表 H₂(B⁴)=0。它与 proper 相对圆盘的代数交配由绝对×相对同调交配给出，因此为0，不能等于1。

所以即使标准 proper disk 已嵌入，ambient 可缩仍不提供 λ(D,g)=1 的闭 algebraic dual sphere。可缩性给出的 π₂=0 也不是对偶球存在性。必须在另一个实际工作空间中产生正确的双曲/dual 数据，或证明一种无需该输入的替代定理；当前 adapted chart/连接性记录没有做到。

这个反例只是说明某一 DET 版本无法从这些输入直接实例化；标准 disk 已存在恰说明缺 dual 不等于所有 disk embedding 均不存在。

## 5. 与局部吞并结论之间仍缺的确切消费者

要检验路线 E，而不是把目标包装成字段，至少必须给出以下真实链条：

1. 从具体 Newman membrane、有限 PL 障碍及保护集，构造指定四维 manifold pair 中的 proper framed disk/Whitney disk 问题；说明哪部分必须保持及工作空间究竟是全图还是 exterior。
2. 在**同一个工作空间**证明适用 DET 的完整代数几何前提：dual/capped data、相交与 framing 条件；若靠 exterior goodness，实际证明 meridian 零伦或 inclusion π₁ 同构。ambient π₁(P)=1 只能解决其中一项群性质。
3. 从所获圆盘/handles 构造真实相对推送：全域 g' 固定 L、全点 ε 逼近、同一个 G 紧支撑，并给出整个目标并集进入 G''U 的包含式。这不是 DET 原结论本身。
4. 让这个真实输出消费到非空泛 Newman 递归，保留 protected columns、全局 fixed set 与每步累计控制。不能继续向原 `P.codimension` 传一个不可能证明，也不能仅引入 `attach : desiredConclusion` 结构字段作为完成。

现有 `core_reembedding` 的局部 regular moves / finite clearing 可以成为第2步的构造部件；它们本身没有完成上述四步。此审计没有证明必须回到某一既定路线，也没有证明图内纯拓扑路线不可能；它否定的是“目前接口 + P 可缩已经使 DET 自动适用”的判断。

## 6. 保存状态与下一最小判决项

- 已编译 corner 五源及其 hash 完整保存在 `research/whitney_boundary_realization/PROGRESS.json`；第六源 `PairedCornerMovingChart.lean` 仍未通过，不能计作完成。无 live compile；本次没有启动新编译。
- 本次只新增本报告及只读来源 hash 清单。未改任何 Lean、canonical、reference、guidance 或既有研究文件。
- 下一最小数学判决项应是：**对实际 exceptional-column 失效处写出一个非空泛、带明确 working pair 的 disk problem，并从该实际 PL 输入构造 dual/π₁-null caps 与相对推送。** 在这个具体消费者前，不能将“DET 足够”认定为 M0 通过。
- 当前 M0 状态：**字面目标 vacuous 已确诊；自动前提推论已反例否定；有意义的四维相对吞并替代命题仍未证，也未被本审计反驳。**
