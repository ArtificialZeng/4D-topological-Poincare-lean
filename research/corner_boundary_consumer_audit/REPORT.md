# 有角 Whitney 边界：现有 band 与 consultation-004 的消费者审计

2026-10-17。只读数学合同审查；未改 Lean、参考库或配置，未启动编译。范围为 `whitney_boundary_realization/PROGRESS.json` 列出的全部 22 源、Claude004，以及下述直接消费者。本文不是这 22 源的新增全公开声明 kernel 审计。

## 结论

**现有 22 模块已真正构造两条有角源边界的全邻域扩展及完整 stationary-range 逆像方程；它们没有从任意 Whitney 圈构造初始盘，也没有产出完整 `BoundaryData`。** 终端输入是已给的全局光滑参数化 `δ, χ, S : ℂ → ℂ²`，以及实际 clean 切向、两端符号、原曲面整条弧的完整纤维等条件。它不是仅对一个期望 collar 作包装。

**Claude004 对“光滑圆周源”的角点障碍判断有用，但不能据此判定本批 band 模型无实例。** 本批源边界是直径与上半圆，源自身已有角；光滑浸入的二维面限制到这条分段光滑边界，完全可以有两个真实角。当前未闭合的是这个模型与实际初始填充、圆盘清盘流水线及 `BoundaryData` 的带标记连接。

Claude004 的候选终端还必须修正：`E=Z`/角点外整盘单射过强；局部 `InjOn` 不等于整盘纤维唯一；仅角点处 germ 不给整条边界 collar；角点 germ 固定不推出现有混合三重交的 `hprotected`。

## 1. 核查状态和确切源码

本目录及以下源码根目录均为：

`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/`

已重算 `PROGRESS.json:3–25` 的 22 个 SHA，**22/22 与记录相同**。终端 SHA：

`ActualBoundaryBands.lean = e5cc42f50844b781ff8b27dea6db570108d7ef57f9fdf6fc493d88469a156764`。

Claude004 SHA：`9c75c7faacab15cd6e388b3dcf0d29a8a3dbcce2f6a90dea764c9abfcdda6c5e`。

`PROGRESS.json:28–36` 明确仅查询七个选定终端，并非所有 public；`BoundaryTerminalAxioms.lean:2–8` 与日志确为这七项，均只有 `propext / Classical.choice / Quot.sound`。所列五份最新整源日志目前均为空。`PROGRESS.json:39` 自己明确 `boundary_data_complete:false`。本次确认记录及源版本，没有将作者旧检查冒充新的独立编译。

已完整审读的 22 源，按实际用途分组如下：

| 源 | 实际作用与范围 |
|---|---|
| `MovingBoundaryChart`, `LocalWhitneyCorner` | 用真实三列切向构造第四方向、移动带，以及三张参数面包含排除公式；局部逆由实际导数建立。 |
| `CornerNormalGauge`, `RelativeCornerPatch`, `BothCornerMovingChart`, `PairedCornerMovingChart` | 从两交点相反实际行列式符号选择共同法向符号；用已证明保持可逆的分支作两端 cutoff。没有把任意 chart 的凸平均当可逆。 |
| `UpperArcCoordinates`, `StationaryBoundaryChart` | 构造实际上半圆/radial 参数、整条 stationary 弧的图和法向四分之一转。 |
| `StationaryRemoteExclusion`, `WholeStationaryChartClean` | 用原 stationary map 的闭映射性及**整条弧的所有原像**排除远端 sheet，得到整图 source 的 range iff。 |
| `RelativeSmoothGerm`, `CircularCornerMap`, `StationaryCornerGauge`, `BothBoundaryPatches` | 将实际角点 germ 光滑延拓、保整个参数超平面，并校准圆周坐标的符号。 |
| `CircularMovingBand`, `NativeCornerJet`, `CircularStationaryBand` | 两带的四维角点 germ 真正相同，包含全部横向参数，不仅零截面/一阶 jet 相同。 |
| `OpenBandGluing`, `InverseCornerBand`, `BoundaryBandCore`, `CleanOpenBandMap`, `ActualBoundaryBands` | 通过实际逆 radial chart 与精确开覆盖粘合，得到全边界邻域连续映射及 stationary 逆像方程。 |

上述文件均位于 `research/whitney_boundary_realization/`。没有重扫全库。

## 2. 现有源到底是什么“有角边界”

`BoundaryBandCore.lean:13–23` 的两个紧零截面是

```text
movingZero     = { ((t:ℂ),0) : -1 ≤ t ≤ 1 }
stationaryZero = { (circle(t),0) : -1 ≤ t ≤ 1 }
交集          = {((-1:ℂ),0), ((1:ℂ),0)}.
```

其中 `UpperArcCoordinates.lean:15–17`：

```text
circle(t) = 2t/(1+t²) + i(1−t²)/(1+t²),
radial(z) = (1+Im z) · circle(Re z).
```

这是上半闭单位盘 `H = {z : ‖z‖≤1 ∧ 0≤Im z}` 的**直径＋上半圆**。两端源切向确不同：`CircularStationaryBand.lean:27–34` 计算左端 circle 方向为 `i`、右端为 `−i`，而直径方向为 `1`。因此一个在 ℂ 上光滑、边界处导数单射的 `δ` 限制到该边界，仍会产生角。

直接消费者也不是以整条光滑圆周为 Whitney move 的基模型：`BoundaryWhitneyMove.lean:15–18` 定义 `Base η = closedBall 0 (1+η) ∩ {Im z≥−η}`，`fixedArc` 为 `normSq=1`，`movingArc` 为 `Im=0`。`η>0` 时模型还包含两弧的少量延续；不能直接把 `movingZero∪stationaryZero` 的覆盖写成所有 `boundaryRegion η` 的覆盖，需要真实缩小 η。

这与清盘模块的参数源不同：`ActualFamilyRegularHomotopy.lean:21–27` 使用闭单位盘和单位圆。这两个源之间目前没有由本批定理提供的整边界带标记转换。

## 3. `exists_actual_boundary_band_map` 真正已构造的内容

其完整合同在 `ActualBoundaryBands.lean:16–37`。

**实际输入：**

1. `δ,χ,S` 全局 `ContDiff ℝ ∞`，以及两弧上三列 `boundaryColumns` 独立（22–24）。这仅直接强制 δ 在相关边界弧处是浸入；**该终端并未要求 δ 在整个填充内部浸入**。
2. 两端真实法向行列式正性（25–26）。已有 `StationaryCornerGauge.lean:17–39` 可从正确切向方向及相反交点符号选择共同符号，但终端并未自行识别实际配对点并调用此桥。
3. 原 stationary map `f` 是闭映射；存在真实 source chart `a`，`S` 在 `a.target` 上等于 `f ∘ a.symm`（19–28）。
4. stationary 弧在开参数区间 J 上与 δ 逐点相同；**每个** `f x=δ(circle t)` 的原像都在 `a.source` 且参数为 t（29–31）。这是完整纤维合同，远强于“存在这张局部 sheet”。
5. 开直径与整 `range f` 不交（32）。

**输出：**开集 U,V 覆盖整个两弧零截面，连续 `F : U∪V → ℂ²`，以及

```text
F(z,0) = δ z,
F(p) ∈ range f ↔ normSq(p.first)=1 ∧ Re(p.normal)=0,
F(p) = movingBoundaryMap δ χ p   （p∈U 且 Im(p.normal)=0）.
```

其中移动面公式是实际非线性参数化（`MovingBoundaryChart.lean:38–51`）：

```text
movingBoundaryMap(δ,χ)(z,w)
 = δ(z) + χ(Re z+i Re w) − χ(Re z) + Im(w)·fourthDirection(Re z).
```

所以，若另已识别 `χ(t)=δ(t)` 和原 moving source 参数，整个 moving sheet 的匹配可以消费，不仅中心弧匹配。但 **`χ(t)=δ(t)` 并不是该最后定理的输入或推论**；`movingBoundaryMap_sheet` 明确需要它。

证明没有偷用期望的全邻域干净性：`WholeStationaryChartClean.lean:54–78` 先用 `hfull` 与闭映射构造排除远处 sheet 的开邻域，再于 89–122 证明全 source 的 iff；`InverseCornerBand.lean:42–85` 保四维 germ；`OpenBandGluing.lean:15–27,29–56` 真正缩开集，使剩余 overlap 全在相等区。

**没有输出：**U∪V 上的全局 injectivity、openEmbedding、PartialDiffeomorph，或初始 δ 的存在。移动分支中间有各点 local diffeomorphism，stationary 分支有实际 chart，但最终结论只保留连续 F。终端也未假设移动中心弧单射；从其合同不能把 F 称为整边界的嵌入式 tubular neighborhood。不过当前 `BoundaryData` 本身只要连续 normal map，不要求 collar 全局嵌入，所以这不是该消费者必需补强。

## 4. 能否直接消费“cornered initial filling”

**不能直接把仅连续、在圆周两个点不光滑的 δ 塞进这个终端的 `hδ`。但也没有必要因此弃掉 22 模块。** 最短区分是：

- 若真实盘以**有角源 H** 参数化，δ 在 H 的边界附近是光滑二维面参数化，则这些源角与全局光滑延拓相容。可只把实际边界 germ 延拓为一个全局光滑 `σ`，用 σ 构造 band；盘内部仍保留原连续填充。最终 `BoundaryWhitneyMove` 的 disk 本来只要求连续。需要真的证明 σ 与该填充在整边界邻域相同，不能更换整盘后称保留原填充。
- 若固定以**光滑圆周为源边界**且地图在两点折角，则需一份实际、带两弧参数的有角源转换，或局部于有限角点之外的 band 版本。任意拓扑同胚不自动保光滑 germ、法向参数和 `hboundary`。目前 22 源没有这份转换。

为了构造初始盘而不是仅接受它，尚需从原两条实际 Whitney 弧与横截配对点构造以下数据：整条边界的正常相遇二维 germ、真实两端方向/相反符号识别、与原曲面 source chart 的完整参数对应，以及无远端原像的边界纤维陈述。某个标准平面角的例子不能替代对这些原对象的构造。

此外，**盘 collar 内局部嵌入**与**collar 点在整个盘内没有远端原像**不同。要把圆盘清盘入口的 `hδunique` 从输入变为结论，还必须对远端填充作真实相对一般位置/边界像避让，并把实际有限 self-pair 投影并入 E；不能由本批 stationary-range iff 自动取得。

## 5. Claude004 应采纳和必须修正的内容

| Claude004 位置 | 审计判决 |
|---|---|
| 14–25、67–84：圆周源角点与光滑浸入冲突 | 对**固定光滑圆周源及真实非共线单侧切线**成立；不适用于已有直径＋上半圆源。因而“任何光滑浸入闭盘的边界都不可能”须限定源边界光滑，`E` 必含角点也取决于该源选择。`S=closedBall 0 1` 且开 `U⊆S` 时，角点本来不能属于 U；其第二种放置不是此特例的可选实例。 |
| 107、113–116、231–232：角点 germ 固定 ⇒ `hprotected` | 只推出角点 germ 固定。实际 `MixedTriplePosition.lean:265–266` 的 hprotected 是“一源在 W 外时，不存在 δz=δw=f_i(u)”的混合三重交否定；`FiniteWhitneySelfPosition` 也另有原 protected-pair 一般位置要求。相等 germ 不会排除已存在的 coincidence。 |
| 120–133：光滑角点外＋固定角点 germ 不保证有限自交 | 这是正确风险；该段是构造反例的纸面轮廓，不是本库已编译反例。真实正常边界构造或相对一般位置必须排除积聚。 |
| 169–170 对比 233–235：局部 InjOn ⇒ 对整个盘纤维唯一 | 不成立。字段只量化一个小 cap 中的两点；另一个远处 w 完全不受约束。远处盘点可有相同像。应另构造“边界像没有远端原像”，而非改读字段的量词。 |
| 221、236：E 可取 Z | 一般不成立。有限横截自双点依然需要放入 E。草案在角点外要求整盘纤维唯一，实际已要求把所有这些自双点消掉，超出一般位置。下面给出其原样陈述的直接反例。 |
| 213、237–239：仅每个 z₀∈Z 有 germ ⇒ 整条边界 collar | 不成立。两个角点的小 cap 不覆盖两弧中段；需要每个边界点的相容正常 germ 和紧致有限覆盖。现 22 模块在已给的光滑参数化条件下确已处理**两条完整弧及 overlap**，不应遗漏。 |
| 184–196：第一象限见证搬到闭单位盘 | 可说明一个角的局部非空性，但整个非紧第一象限不能同胚于紧闭盘。须用实际有界扇形/半盘，并给完整边界及两角参数，才能成为本消费者见证；现有 H 正是自然候选。 |
| 250–266：从横截 sheets/弧造真实正常边界 | 正确核心方向，但“只改填充层就全闭合”尚无依据。还需原对象的完整纤维、两弧参数、远端填充避让及最终 BoundaryData 组装。 |

**候选 3.3 原样陈述的纸面反例（不是新 Lean 定理）。** 取空 Z、空曲面族、`U=N=K=∅`、`S=closedBall 0 1`，令

```text
δ(z) = (z², z³ − z/4) : ℂ → ℂ².
```

它全局光滑且是实浸入：复导数列 `(2z, 3z²−1/4)` 永不同时为零。但 `δ(1/2)=δ(−1/2)=(1/4,0)`。所有原样列出的输入均满足（corner-germ 条件空泛）。输出紧 C⊆U 强制 C=∅，外部 germ 固定强制 g=δ；221 的整盘单射因此矛盾。即使后续强制 Z 恰为两角，也不能通过固定 germ 消除保护区内一个远离角的原自双点。正确目标须输出某个真实有限 E⊇Z，而非指定 E=Z。

## 6. 最小真实消费者下一目标

建议直接关闭一条 **`exists_boundaryData_of_clean_halfDisk_filling`**，而非再引入 `NormalBoundaryGerm` 结构后把所求填入字段。它是尚未实现的目标，不是本文声称已有的 theorem。

**具体输入应来自原几何/清盘输出：**

1. 同一个原有角半盘 H 的连续填充 d，及从真实两条弧构造的光滑二维边界 germ σ；σ=d 于一个包含整个 Γ=∂H 的开邻域。χ 是原待移动曲面的实际 source chart 参数，a/S 是清盘后另一曲面的实际 source chart 参数；整弧等式、clean 切向、两端方向/相反符号、stationary 完整纤维均由这些实际对象验证。
2. 清盘后 stationary 曲面的整像避开 `d '' interior H`。**正确角色**是 Freedman 已清走 `f(S)∩int Δ` 后，将 `f(S)` 作该 stationary set，弱 Whitney 操作移动 x。这样不必错误地再要求 `Δ` 避开 x；原文允许 `int Δ∩x`。
3. 原 moving source chart 在整条 moving 弧周围是实际开放参数化，并与 χ 完全相同；不能以已造好的 collar 或期望 hmatch 作输入。

**必须真实输出并立刻消费：**某个 η>0 的 `FiniteWhitneyCancellation.BoundaryData (range stationary) moving`，其 disk 在原 H 上就是 d，moving patch 保持原弧/完整法向参数；继而调用 `BoundaryData.exists_move`。至少完成下面四项，而不是只返回 band F：

- 用 `ActualBoundaryBands` 的 U∪V 和 Γ 紧致性，选择小 η 及**基点开集×统一法向小球**，真正包含 `Base η` 的整个 `boundaryRegion η`（含两端延续）；
- 限制 F 得 Φ，证明 `zero`、整个 source 的 `stationary`；
- 用实际清盘结论与 σ=d 的 collar，把 `interior` 导出；需要的延伸细带也真实缩入已有干净区；
- 由原 moving chart 的逆限制构造 `patch`、`open_patch`，用 `movingBoundaryMap_sheet` 和实际 `χ(t)=d(t)` 证明**完整参数**的 `moving`。

`BoundaryData` 的确切义务见 `FiniteWhitneyCancellation.lean:18–33`，消费见 35–42；弱 Whitney move 见 `BoundaryWhitneyMove.lean:92–107`。本任务的下一步验收应是这份原对象的 `BoundaryData` 及实际移动终端，而非“任意 collar 若已存在则可消费”的新 wrapper。

在此之前，若要继续使用圆盘清盘入口而非 H 源，则只增一份必要的**全两弧带标记源转换**，并证明它把有限异常集和 BoundaryAgreement 真正运输；不要把普通 `D²≃H` 当完整 smooth/normal marked comparison。其源参数选择也决定 Claude 所说的“角点必须异常”是否成立。

## 7. 整体判决

22 模块不是有角初始填充存在性定理，也不是已完成的整 Whitney collar 消费者；它们确已解决在真实 clean 参数化条件下的两完整弧、两端四维相等与远 stationary sheet 排除。Claude004 正确指出边界正常相遇不能由任意连续填充自动得到，但其草案没有保留必要量词和有限自交范围。应继续利用现有 band，集中完成上节原半盘—原曲面—BoundaryData 的真实连接，同时明确圆周清盘入口尚需的带角源桥。
