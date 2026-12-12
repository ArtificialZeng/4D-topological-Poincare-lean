> **归档说明（2026-12-08 — 已被 `poincare4d_modern/` 完整证明取代，`ROOT READY`）**：本目录属于 2026 年 10 月第一代探索阶段的历史快照，完整保留以供溯源。**原题 `poincare_4d_topological` 已于 2026-12-08 在第二代现代 BKKPR 架构 [`poincare4d_modern/`](../poincare4d_modern/) 中 100% 无条件证明完成并通过独立净室根闸门（`4,608` 文件、`151,778` 内核常量、仅标准三公理）**，详见仓库根目录 [`README_zh-CN.md`](../README_zh-CN.md) 与 [`STATUS.md`](../STATUS.md)。以下保留本子目录当时的历史说明。

# 四维拓扑庞加莱形式化：当前已验证部分

**尚未完成 `poincare_4d_topological` 的完整 Lean 形式化，没有提交到网站。** 用户接受的备用路径是
在 Lean 4.35.0-rc3 或更新版本验证完整原目标；当前部分结果不满足这一完成条件。
精确原目标见上级目录 `problem.md`。

## 最新验收要求

用户已明确，目标是已有数学证明的完整 Lean 形式化，并在最新 Lean 编译
通过。官方 Latest 当前为 v4.35.0；本目录的 rc3 结果仅保留作可复现阶段
快照。正式版工程已在 `../stable435/formal` 完成现有 133 模块的统一编译和公理核验。
本目录保留 rc3 快照；完整原题未形式化完毕前不宣称完成。

## 版本与复现

- Lean：`4.35.0-rc3`，官方发行包已按官方 SHA-256 校验。
- 参考库：`../differential-geometry`，commit
  `fd2f07fba4c6c102ba626c59153ad98da8f0d442`；受控源文件未改动。
- Mathlib：`c55e6e786f49471c72fbddbec5415808896aec1e`。
- `lake-manifest.json` 固定依赖，`autoImplicit=false`。

在本目录运行：

```sh
export PATH="$PWD/../toolchains/lean-4.35.0-rc3-darwin_aarch64/bin:$PATH"
lake build
lake env lean -DautoImplicit=false ../research/AxiomAudit435.lean
```

也可在工程上级目录运行 `python3 research/build435/verify-current.py`，重新生成
统一构建、公理查询和源码校验记录。该脚本的成功不表示原目标已经证明。

当前实际统一构建 **133 个本地模块**，4462 jobs，退出 0、无警告。
**2499 项公理查询**的传递公理查询全部成功，只出现 `propext`、`Classical.choice`、
`Quot.sound`；源码扫描无 `sorry`、`admit` 或新增 `axiom`。
`../research/build435/main-verification.json` 保存命令、退出码、版本、源码哈希，
以及明确为 false 的 `full_original_theorem_proved` 和 `submitted`。

本机已取得所需缓存并构建所需参考库闭包，没有认证整个参考库。
新机器应按参考库说明取得固定版本依赖和缓存。针对性更新时可设置
`MATHLIB_NO_CACHE_ON_UPDATE=1`，避免自动下载全部 Mathlib 缓存。

## 已验证内容

| 模块或模块组 | 实际结论 |
|---|---|
| `BasicTopology`、`EndNeighborhoods` | 从原题假设推出紧性、第二可数性、单连通性、任意去点空间的整系数无环性和单连通性，以及无穷远处单连通性 |
| `Endpoints`、`Reduction` | 原题精确目标与存在欧氏去点同胚等价；紧性在证明内推导 |
| `FiniteShrinking` | 已经是标准 S⁴ 的源、靶之间，有限奇异值连续满射可由同胚一致逼近；纤维 cellularity 在证明中建立 |
| `RelationDefs`、`ClosedRelation`、`RelationLimit` | 真实闭关系的邻域构造，以及双向非空、双向纤维直径趋零的嵌套闭关系极限同胚 |
| `HomeomorphismSpace`、`SingularFiltration` | 同胚及逆映射的完备 Baire 模型；奇异值按大纤维的紧过滤 |
| `CellMoves`、`CellNeighborhoodBasis` | 实际紧支撑径向压缩、重叠图卡有限避让、不交区域组装；紧零维集的有限小不交开区域覆盖 |
| `FlatCellBasis`、`FlatNeighborhoodOperations` | 显式平坦胞腔邻域向逐紧片胞腔基的桥梁，以及同胚输运、互分离并集的稳定性 |
| `AvoidanceBaire`、`TameAvoidance`、`FlatAvoidance` | 从实际局部移动到 σ紧障碍避让；支撑区域只需包含被移动集，无需包含整个障碍或被移动集的闭包 |
| `MutualSeparation`、`PerturbationMargins` | 真正的双向闭包互分离扰动；保持紧集位于新像胞腔内部的条件 |
| `FiberRectangles`、`FlatCellSelection` | 从紧性与正则纤维推出小胞腔矩形控制，构造闭正则集的实际逆像同胚和边界提升 |
| `LocalReplacement`、`LocalReplacementSingular` | 从明确列出的实际胞腔映射构造局部替换；证明闭性、连续满射、双投影、直径界、奇异值精确公式及受保护区域的实际同胚 |
| `CellBoundaryExtension` | 从实际闭胞腔参数化和规定边界映射构造 Alexander 内部延拓，并证明边界逐点一致 |
| `FlatCellHeightCollar`、`FlatCellNarrowCollar` | 从实际欧氏开嵌入构造全局连续高度函数、精确层集和任意充分小宽度的实际球面 collar |
| `RegularCollarPreimage`、`FlatCellPreimage` | 边界避开奇异值闭包时，自动选窄正规 collar，并由 Schoenflies 构造整个逆像四维闭胞腔及其边界 |
| `RetainedExpansion` | 在同一完整图中的同心胞腔情形，实际构造固定内核、把给定紧集和旧胞腔包进新胞腔内部的伸展同胚 |
| `FlatCellTopology`、`InnerFlatCell` | 识别实际胞腔内部和边界；构造保持外胞腔及整图范围、与后续径向扩张兼容的内胞腔 |
| `FlatSphereStraightening`、`StretchingGeometry` | 从任意给定平坦外胞腔构造匹配的全局穿孔图，并实际产生内胞腔、伸展映射和所需奇异部分互分离 |
| `EuclideanCubeCharts`、`CubicalGrid`、`ScaledCubicalGrid`、`FiniteFlatCellCover`、`CubicalFlatCellCover`、`QuantitativeCubicalCover` | 具体立方网格、两次避让与向内收缩，构造任意细且细化给定开覆盖的真实有限不交平坦闭胞腔 |
| `FlatReplacementCellMap`、`GeometricLocalReplacement` | 内部构造逆像胞腔映射和规定边界等式，并接入实际关系替换 |
| `LocalReplacementAdmissibility`、`LocalReplacementCommonGraph` | 三个新奇异部分的全部正则性与互分离；实际拼接公共同胚并证明其精确关系图 |
| `AdmissibleDiagram`、`AdmissibleTopology`、`AdmissibleCellCover` | 原始 admissible 数据与实际初始图；推导大纤维紧集及邻域矩形覆盖，并实际选择替换胞腔 |
| `AdmissibleLocalReplacement`、`AutomaticSingleCell` | 无需预设 U、i、j 的完整实际单胞腔 admissible 更新，含核心清除及保护区域保持 |
| `AdmissibleDiameter`、`AdmissibleTranspose`、`ProtectedFibers`、`LocalizedReplacement` | 最终大纤维清除直径判据、实际转置、有限拼接所需保护纤维及奇异闭包控制、局部直径估计 |
| `FiniteAdmissibleShrinking` | 实际有限次替换，保护剩余胞腔的正规性和完整逆像，清除全部大纤维值，得到任意正尺度的全局右纤维直径界 |
| `AlternatingShrinking` | 实际交替转置、有限收缩、闭邻域和递归嵌套极限，证明显式 flat 奇异值条件下标准 S⁴ 自满射的 NearHomeomorphism 结论 |
| `NearHomeomorphismFibers` | 紧源到欧氏流形靶的近同胚每个纤维都具有任意小实际胞腔邻域；由完整球面收缩实际推出纤维 cellularity |
| `PunctureLowHomotopy` | 从原题精确假设推出任意穿孔空间的 π₂、π₃ 消失，以及任意 S²、S³ 映射零伦；没有声称全局可缩性 |
| `RelativeFiniteShrinking`、`RelativeSphereShrinking` | 实际构造避开闭正规目标集的胞腔替换，保留固定图，得到在完整受保护逆像上精确等于原映射的同胚逼近 |
| `RelativeShrinkingComplements` | 证明整个受保护逆像相等，并把上述实际同胚限制到补集和单点纤维情形的去点空间；界使用原球面度量 |
| `ExplicitKinkCore`、`ExplicitKinkDifferential` | 实际多项式球面浸入具有唯一横截双点；选出的闭盘核心保留精确双点纤维和边界单射性，盘参数化只证明连续性 |
| `KinkNormalCrossingChart` | 以显式光滑逆映射构造实际双分支的环境交叉坐标；证明完整球面核心在目标开柱中恰为两坐标轴的像，没有额外分支 |
| `KinkyGeneratorFilling`、`ActualKinkLoop`、`KinkCoreCircle`、`NextCoreRetraction` | 实际奇异盘像中指定双点环路给出圈的强形变收缩；沿该环路粘入另一个实际奇异盘像，保留新的双点，整个旧核心映射零伦，实际粘接空间强形变收缩到子核心 |
| `FiniteKinkCoreTower` | 递归构造任意有限深度的单双点二维核心塔；每层强形变收缩到实际末端核心，后继映射消去上一层所有基本群元素 |
| `KinkyPlumbing`、`GlobalSelfPlumbing`、`GlobalPlumbingCollar` | 从带符号的实际坐标粘接构造紧 Hausdorff 商空间和外标记；实际外乘积领圈的像包含标记的整个开邻域。整个紧商的带边界流形结构及上述核心塔的正则邻域识别仍未完成 |
| `GlobalPlumbingCore` | 在上述全局商空间内，以三个实际闭片拼接出连续芯盘，证明唯一双纤维、外圈与标记一致，以及像恰为外部零截面与局部坐标轴的并 |
| `LocalPlumbingRetraction`、`GlobalPlumbingRetraction` | 实际局部强形变收缩在左右带符号端口都精确缩小法向坐标，因此下降成全局商空间到实际芯盘像的强形变收缩 |
| `PinchedConvexCore`、`GlobalPlumbingCoreCircle`、`GlobalPlumbingCircle` | 对紧凸源的实际双点商构造标记圈强形变收缩，再接入真实全局芯盘和全局收缩，证明整个紧商空间与实际标记圈同伦等价，并给出实际标记圈填充推出整空间映射零伦的判据 |
| `PlumbingCrossingChart` | 将整个实际紧局部 plumbing 闭嵌入已构造的光滑环境交叉坐标，证明完整范围、左右实际核心分支及端口的精确坐标公式 |
| `GlobalPlumbingFilling` | 以实际半径三芯盘构造闭胞腔参数化，边界逐点等于真实外标记；因此任意沿该外标记的实际粘接都得到具体盘填充、零伦和附着圈基本群类的消去 |
| `TowerLimitConnectivity` | 对真正由开嵌入组成的顺序系统，证明极限单连通性与有限阶段环路最终可填充等价；此定理尚未应用于独立的紧二维核心塔 |
| `GlobalPlumbingInterior` | 用两侧端口精确相容的实际不等式定义开放内部；计算完整商逆像证明开性，证明原全局同伦保留内部，并实际强形变收缩到其内部核心 |
| `GlobalPlumbingSeam`、`GlobalPlumbingSeamOpen` | 在每条真实接缝两侧闭片拼接实际坐标映射，证明单射与端口覆盖；通过任意开源子集的完整商逆像，证明它确为开嵌入 |
| `GlobalPlumbingInteriorCharts`、`GlobalPlumbingInteriorAtlas` | 两类非缝开图和两张实际接缝图覆盖整个指定内部，构造其原子空间拓扑上的实际 `ChartedSpace ℝ⁴`；没有声称光滑图过渡兼容或边界框架 |
| `PinchedConvexQuotient`、`GlobalPlumbingOpenCore` | 在显式商映射条件下去掉紧源要求；由紧核心商映射的开目标限制证明真实开放核心的商拓扑，进而证明实际开放四维内部与其实际标记圈同伦等价，逆映射逐点等于该圈 |
| `GlobalPlumbingBoundaryDefs`、`GlobalPlumbingBoundarySeam` | 实际开放内部补集的两片商拓扑，以及新法向圆源给出的开环带乘圆的边界开嵌入；开性使用两个整片的完整商逆像 |
| `LocalPlumbingBoundary` | 实际局部侧边界与开区间乘两个圆的显式同胚，包含凹角；映入整个实际边界是开嵌入 |
| `GlobalPlumbingBoundaryLoop` | 实际局部径向与相位路径和外部路径组成边界闭环，证明其圆参数化是闭嵌入，以及区间中仅首尾被识别 |
| `GlobalPlumbingCircleCoordinate`、`GlobalPlumbingBoundaryGenerator` | 构造整个紧空间上的显式圈坐标，证明其在整个局部块上为零及外部精确公式；由与实际边界圆复合的同伦计算，证明边界圆映入紧空间是同伦等价，并导出填充它使整个空间映射零伦 |
| `BoundaryPhaseCoordinates` | 实际单位相位圆与正半径圆的同胚、任意中心的短实角窗口开嵌入，以及只在实际窗口像上使用的连续逆角公式 |
| `BoundaryLocalFlowbox`、`BoundaryPortFlowbox`、`BoundaryOutsideFlowbox` | 实际局部剪切、两端接缝折角和外部中段的三维开嵌入，保留完整横向公式；零截面精确接入原路径，局部路径内部覆盖及外部紧中段统一正宽度矩形均已证明 |
| `BoundaryGeneratorNeighborhood` | 四类实际开图的像组成原边界中的开放邻域，包含整个实际生成圆，并在原子空间拓扑上构造真实 `ChartedSpace ℝ³`；没有声称邻域已是实心环面 |
| `BoundaryLocalTransition`、`BoundaryOutsideTransition` | 接缝严格低侧到局部边界的实际带符号全横向开转换、精确像与逆读数，以及严格高侧到外部图的实际交叠同胚、双向公式和边界映射/像相等 |
| `ParametricCirclePasting`、`BoundaryPeriodicLocal`、`BoundaryPeriodicOutside`、`BoundaryPeriodicFamily` | 任意横向参数的联合连续圆下降；真实局部三维同胚和实际 Bézier 横向条带在整个两端面相等，拼成实际边界中的联合周期族 |
| `BoundaryPeriodicCore`、`BoundaryPeriodicGenerator` | 同一周期族的实际核心圆是闭嵌入；其映入整个紧粘接空间是同伦等价，生成性由坐标计算导出 |
| `BoundaryPeriodicLocalInverse`、`BoundaryPeriodicOutsideInverse`、`BoundaryPeriodicInteriorInjectivity` | 实际物理坐标开逆、实际非退化导数及逆函数图，给出两开放弧段上的同一周期族开嵌入邻域，保留全横向参数 |
| `BoundaryPeriodicPortInverse`、`BoundaryPeriodicSeamSource`、`BoundaryPeriodicSeamInjectivity` | 整个横向端面的真实一阶导数匹配和连续导数场给出跨缝实际逆函数图；真实圆参数源图与全部物理公式比较补齐两个接缝，无新增局部单射前提 |
| `CompactCoreTube`、`BoundaryPeriodicDiskRestriction`、`BoundaryPeriodicTube` | 从已证全部中心点局部逆、实际核心单射和紧性，构造统一正半径的实际闭盘管；整个实心环面闭嵌入，开放内部开嵌入，中心精确等于已证生成圆，最终结论不再带局部逆前提 |

`HasFlatCellNeighborhoods` 明确要求完整欧氏图、单位闭胞腔和避开障碍的单位
球面。没有把它无证明地认定为所有文献约定下的 tame-zero 条件。
对非闭 σ紧障碍，最终避让定理不假设整个障碍具有紧的局部迹；它只在逐个
紧片上导出所需胞腔基。整个障碍的紧迹假设更强，会强迫局部紧性。

## 未完成的核心

有限 Lemma 9.2 和无限球面收缩已经接成真实证明：有限次实际局部替换保持
剩余胞腔的正规性与完整逆像，最后清除大纤维值；交替转置的双向直径控制及
实际闭关系极限给出同胚。相对版本还在指定闭正规目标集的完整逆像上保持原映射，并构造
实际补集同胚。这里使用的是代码中明确写出的
`HasFlatCellNeighborhoods`，没有另外宣称它与所有文献 tameness 定义等价。

逆像闭胞腔识别定理的源空间**已经与标准 S⁴ 同胚**，用于收缩图中是合法的，
不能拿它反过来证明原题的一般同伦球面已经标准。它需要边界避开奇异值的
**闭包**，不只是避开奇异值本身；窄 collar 的正则性在证明中实际建立。

仍未形式化真正的 Casson handle 无限塔、design/gap 商空间及相对标准性、
proper h-cobordism 或从原题输入得到 `M \ {p} ≃ₜ ℝ⁴` 的四维识别核心。
紧四维坐标粘接商空间已实际强形变收缩到其实际奇异芯盘，再与标记圈同伦
等价。这解决了单个原始商空间的核心比较，仍未把先前的二维有限核心塔
识别为四维厚化塔。单个开放内部的实际四维图册与圈同伦等价现已证明；
实际边界中新的嵌入生成圆及其统一正半径实心环面现已构造，开放圆盘内部
是实际开嵌入，并包含整个中心圆。指定零框架比较、完整边界三维图册及
兼容的真实四维开阶段嵌入仍未完成。旧转换可能混合纵向和横向参数；本轮
另行构造实际联合周期族，逐点证明两弧段和两接缝的全参数局部逆后提取管。
二维核心的闭嵌入不能代替四维厚化内部的开嵌入；强形变收缩也不能代替
可逆的环境压缩、手柄消去或相对标准性。
穿孔空间的可缩性也仍需一般 Hurewicz/Whitehead 或适用的有限维支配与延拓理论；
π₂、π₃ 消失不能代替这些。缺口没有被换成公理或额外前提后冒充原目标。

数学路线及语义审计见 `../research/freedman-blueprint.md`、
`../research/new_geometry_semantic_audit.md`、
`../research/flat-cell-recognition-semantic-audit.md`、
`../research/admissible_geometry_semantic_audit.md`、
`../research/admissible-single-cell-semantic-audit.md`、
`../research/sphere-shrinking-semantic-audit.md`、
`../research/relative-sphere-shrinking-semantic-audit.md`。
本轮实际交叉坐标、全局粘接及核心塔的独立审阅见
`../research/kink-normal-chart-semantic-audit.md`、
`../research/global-plumbing-semantic-audit.md`、
`../research/finite-kink-core-tower-semantic-audit.md`；
各构造的直接内核核验、构建与公理日志也保存在 `../research/`。
实际全局核心、全局强形变收缩、局部坐标比较和最终全空间圈结论的独立审阅见
`../research/global-plumbing-core-semantic-audit.md`、
`../research/global-plumbing-retraction-semantic-audit.md`、
`../research/plumbing-crossing-chart-semantic-audit.md`、
`../research/global-plumbing-circle-semantic-audit.md`。
实际开放内部和完整图册的独立审阅见
`../research/global-plumbing-interior-semantic-audit.md`、
`../research/global-plumbing-seam-semantic-audit.md`、
`../research/global-plumbing-seam-open-semantic-audit.md`、
`../research/global-plumbing-interior-charts-semantic-audit.md`、
`../research/global-plumbing-interior-atlas-semantic-audit.md`、
`../research/pinched-convex-quotient-semantic-audit.md`、
`../research/global-plumbing-open-core-semantic-audit.md`。
实际边界商、边界接缝和局部凹角，以及嵌入生成圆的独立审阅见
`../research/global-plumbing-boundary-seam-semantic-audit.md`、
`../research/local-plumbing-boundary-semantic-audit.md`、
`../research/global-plumbing-boundary-loop-semantic-audit.md`、
`../research/global-plumbing-circle-coordinate-semantic-audit.md`、
`../research/global-plumbing-boundary-generator-semantic-audit.md`。
角窗口、局部/接缝/外部坐标、三维邻域及完整横向转换的独立审阅见
`../research/boundary-phase-coordinates-semantic-audit.md`、
`../research/boundary-local-flowbox-semantic-audit.md`、
`../research/boundary-port-flowbox-semantic-audit.md`、
`../research/boundary-outside-flowbox-semantic-audit.md`、
`../research/boundary-generator-neighborhood-semantic-audit.md`、
`../research/boundary-local-transition-semantic-audit.md`、
`../research/boundary-outside-transition-semantic-audit.md`。
本轮直接周期构造已完成，实际全端面导数及参数接线见
`../research/periodic-boundary-direct-assembly.md`；最终实际闭盘管的独立审阅见
`../research/boundary-periodic-tube-semantic-audit.md`。历史替代路线见
`../research/periodic-boundary-tube-assembly-gap.md`，不表示当前闭盘管仍未完成。
实际四维附着、父侧领口和零框架比较的下一步义务见
`../research/after-periodic-tube-next-gap.md`。
局部装配范围及下一步见 `../research/local-patch-assembly.md`。
参考库的 Apache-2.0 许可见 `../differential-geometry/LICENSE`。
