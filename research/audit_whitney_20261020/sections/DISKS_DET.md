# Whitney disks、几何对偶与 DET：只读语义审计

本节是 `/root/claude_outer_induction_packet` 的独立子任务审计，审阅者与原作者可属同一模型；不冒充人类数学专家确认。截点依据根审计的 `HEADS.json`，补读 Claude `ActualSignedCoface.lean` 见收据中的当前 SHA。未修改任何数学源码、架构、任务分配或完成度；本节及 probes 尚未暂存。

**结论：库中有真正的局部 Whitney 几何、真实正则同伦与有限 Casson 标记对。它们不能合并计成任意 framed immersed disk 的 DET，或任意原 Casson handle 的相对标准性。** 最明显的缺失不是已经证明的 π₁ 软推论，而是从一般代数对偶/实际任意原塔提供那些消费者所要求的几何数据。以下精确区分“构造了输出”“正确的条件消费者”“仅定义了待证命题”。

## 验证范围与限制

- 复用根任务 `inventory.json` 的去重发现清单，没有另建不兼容索引：603 份不同内容、3424 路径别名及 5728 个候选声明是 **DISCOVERY**，并非 5728 条语义验收。
- 本节按实际源码读取关键消费者/生产者，保留有限模型、原空间及全参数的区别。**没有重编任何既有库/研究源码**；只对现成编译对象运行新的 `#check @...`、`#print axioms` 和定义/结构打印。
- 官方 Lean 4.35.0；Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679`。实际工具、命令、搜索路径、源码/对象 SHA 和失败后恢复的探针记录在 [verification.json](../probes/disks_det/verification.json)。21 个历史关键源在 C 与对象库对应源逐字相同，已保存哈希；这不声称对所有传递依赖源码进行重新编译。
- 所有选取声明的**完整声明级隐式参数、宇宙、类型类及实际 Lean 类型**见 [EXACT_TYPES.md](../probes/disks_det/EXACT_TYPES.md)。不以本节文字摘要代替精确签名；`BoundaryData.mk` 另有完整构造子检查，避免结构打印省略 subtype 证明造成误读。
- “没有找到一般 DET”是对本次发现范围及所读消费者的结论，不声称全网不存在形式化。原数学定理的已知性不受本次库内缺口影响。

## 一、真实的局部 Whitney 生产者

| 实际声明 / 源定位 | 真正输入与输出 | 语义裁定 |
|---|---|---|
| `Poincare4D.CoreReembedding.ConnectedWhitneyMove.exists_actual_whitney_move`，`research/core_reembedding/ConnectedWhitneyMove.lean:220` | 只需 `0 < s`；为显式 `ConnectedFinger.map (s²)` 构造光滑 ambient diffeomorphism 族，正逆联合光滑、紧支撑、初末时间固定，并使两整条指定 strips 分离。 | **真实局部生产者**。固定 sheet 不被同时移动；同时搬动两 sheet 会保留交点，代码并无此偷换。量词限于此显式模型。 |
| `...ConnectedWhitneyMove.exists_whole_connected_whitney_move`，同源 `:253` | 只需 `0 < s`；构造同一 connected source plane 的 `G : ℝ → Plane → Ambient`，联合 `ContDiff`、每一时刻 `Manifold.IsImmersionAt`、紧源外不变、`IsClosedEmbedding (G 1)`。 | **真实正则同伦到闭嵌入**。不是“预先给所需 Whitney disk 的假设化结论”。但不是任意原流形/原浸入的圆盘嵌入定理。 |
| `...ActualFingerWhitneyDisk.isClosedEmbedding_fromUnitDiskActual`，`ActualFingerWhitneyDisk.lean:130`；`actualDisk_meets_sheets_iff_frontier :110`；`isOpenEmbedding_actualNeighborhood :145` | 任意 `Fin n → Bool` 及 `0 < s ≤ 1/128`，在**原** `FiniteKinkPlumbing.Space sign` 构造闭单位盘；整盘与两 actual sheet 图像相交恰为整边界，内部避开；整盘有实际开环境法向邻域，零截面公式已证。 | **真实原模型几何**。不能因为它局部就抹去；也不能把 finger-born 的特殊 pair 改读成任意 opposite double pair。文件明确未由此声称任意盘、全局 cancellation 或 framing。 |
| `Poincare4D.CoreWhitneyFraming.bijective_ambientFrame`，`research/core_whitney_framing/ConnectedWhitneyFraming.lean:142`，及 `left_upper_tangent :151`、`right_lower_tangent :159`、`right_upper_normal :167`、`left_lower_normal :175`、`frame_at_corners :185` | 显式 normal-frame 在**实际 connected disk**上延拓；与 disk derivative 合成的 ambient frame 行列式为 16。两 Whitney arcs 上精确匹配原 sheet 的真实导数，corner 值相合。 | **真实 sheet-prescribed framing 扩张**，不是任意给一个独立平凡 frame。此 framing 在 connected polynomial disk 上；上行 `ActualFingerWhitneyDisk` 则在原 finite plumbing 中。两条分别为真，并未由这两个签名自动证明 framing 已在整盘上运输到原 finite plumbing。它并未证明一般 framed-Whitney-disk 归约/搬运到任意给定 immersion。 |
| `...WhitneyChartTransport.exists_move`，`WhitneyChartTransport.lean:18` | 给双向 `ContDiffOn` 的**整 Whitney 邻域** chart 以及 `whitneyDom 4 η ⊆ source`，输出真实紧支撑 diffeomorphism 分离标准 sheets 的 chart 像。 | **正确有力的条件消费者**。一般 immersion 的所需整 clean framed neighborhood 必须另产；此签名不是从 algebraic intersection 自动造邻域。 |

`WhitneyWholeImmersion` 的五条 adapter 也已 fresh 检查：光滑性/浸入需 closed support、支持外恒等和 seam 避开；最终 injectivity 还需 `hpos/hneg/hcross/hdisj` 控制**整两个半平面**。`ConnectedWhitneyMove` 实际逐项构造这些输入，因此它那个显式消费者是真的闭合；不能在别的 immersion 上不填写它们。

## 二、一般位置是真证明，但目标仍是 immersed filling

`RelativeWhitneyImmersion.exists_relative_immersion`（`RelativeWhitneyImmersion.lean:91`）从初始光滑 `δ : ℂ → ℂ×ℂ`、紧支撑 cutoff、protected 区原有浸入及 plateau 条件，构造任意小 affine-cutoff 扰动，使指定 closed set 上导数单射，保护区外 germ 不变。它不假设 core 本已浸入。

`RelativeWhitneyFilling.exists_relative_patch_filling`（`RelativeWhitneyFilling.lean:98`，以精确声明索引为准）和 `SimultaneousWhitneyPosition.exists_relative_simultaneous_filling`（`SimultaneousWhitneyPosition.lean:111`）进一步从连续初始 filling、保护区光滑/浸入、有限 proper 外部曲面等输入，构造光滑浸入，实际证明有限 transverse self-pairs、有限 transverse 外部交点，且原边界 germ 受保护。

**正面裁定：**这里确有导数、横截性（difference map 的 fderiv 为 bijective）、有限交点、相对光滑逼近；“全部只是连续 square”不正确。

**边界：**输出允许 self-intersections 与外部交点，未输出 disjoint locally flat embedded disks。输入中已有一张连续 `δ`；它不从抽象 algebraic pairing 单独构造任意 Whitney circle 的零伦、整盘 framing 或清掉全部交点。有限横截性不等于 Whitney trick 已全局执行。

## 三、weak Whitney 与几何对偶 π₁：正确的消费者，不能升级为 DET

### `FiniteWhitneyCancellation` 的真实字段

`BoundaryData`（`FiniteWhitneyCancellation.lean:18`）只用 `[TopologicalSpace M]`，字段有：正宽度、base 的开 collar 域、`disk : C(Base η,M)`、`collar : C(U × ball ... ,M)`、collar 零截面/与 stationary surface 相交的精确 iff、其余 disk 内部避开、source patch 的 `IsOpenEmbedding`、原 map 在 moving patch 上的全参数公式。**它不要求 disk/collar 是 immersion、embedding、generic transverse disk，亦不包含一般法丛 framing 结构。** 这不使定理错：文件有意是 singular/weak 版本，允许不同 disk 的环境像相交。

- `BoundaryData.exists_move :35`：从上述几何数据产生实际连续 `G : C(ℝ × X,M)` 和紧源支撑，endpoint 从该 source patch 移除与 `S` 的相交。
- `exists_finite_moves :44`：额外给有限多个**源** patches 两两不交，构造其连续拼接；没有假设/结论说 disk 的环境像两两不交。
- `exists_single_intersection :117`：另给 `hlast`（未触及部分恰保留指定一点）及 protected set 与 patches 不交，输出连续新 `g`、`HomotopyRel`、单交点 iff 与保护区不变。**不输出 immersion/embedding/local-flat disk。**

它们是实际 weak operations，不是“把 wanted homotopy 作为 input”；但 supplied cleared-disk/collar 数据，以及 `hlast`，确实是未被任意 algebraic dual 自动满足的实质输入。

### 连续几何对偶足够支撑这些点集/π₁结果

| 声明 / 定位 | 真正仍需的输入 | 真正已证明输出 |
|---|---|---|
| `Poincare4D.CoreReembedding.GeometricDualMeridian.loop_nullhomotopic`，`GeometricDualMeridian.lean:44` | `f : C(S²,M)` 及全局几何单交点 `∀x, f x ∈ S ↔ x=p` | 由穿刺球实际可缩，构造 complement 中基点零伦。 |
| 同 namespace `chartMeridian_class_eq_one`，`:157`；`tubeMeridian_last_kills :195` | 连续单交点 dual、注入的整 normal disk patch、与实际 normal chart/normal tube 的逐点公式；并非先给 meridian 零伦 | 字面 normal-circle generator 被杀及 tube 另一端 meridian 全群被杀。 |
| `Poincare4D.ComplementMeridians.NormalImmersionComplement.complement_bijective_of_geometric_dual`，`research/core_complement_meridians/NormalImmersionComplement.lean:169` | 闭连通 normal-crossing image；有限 exceptional source set；whole normal atlas；一个 regular point 的完整 normal patch；一个**连续** sphere dual 满足全局单交点 | 实际 complement inclusion 的 π₁ map 为 bijective。无 global kernel/surjectivity 被当 input。 |
| 同系列 `WeakWhitneyComplement.complement_bijective_of_cleared_whitney_disks`，`WeakWhitneyComplement.lean:21` | 同上 normal-image 条件；原 continuous dual、cleared `BoundaryData` 族、source disjointness、`hlast`、protected whole normal disk patch | 先造新的 continuous 单交点 dual，再推出实际 complement inclusion 的 π₁ bijection。 |
| `Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement.complement_bijective_of_differential_geometric_dual`，`DifferentialNormalComplement.lean:83` | proper map；regular/double 的完整中心纤维与 coordinate derivative 数据；连续单交点 dual 和 full normal patch | whole normal atlas 被实际 inverse-function/closed-image 论证产出，再给 π₁ bijection。 |
| `...TransverseDualSeed.complement_bijective_of_transverse_dual`，`TransverseDualSeed.lean:109` | 同上 regular/double differential data；dual 唯一交点，以及该处 actual coordinate derivatives 横截 | 实际构造 normal disk patch，不把该 patch 当 input，然后给 π₁ bijection。dual 其他地方可以 singular。 |

`RegularDifferentialData` 和 `DoubleDifferentialData` 的完整定义已打印。后者有两条真实 source charts、共同 ambient chart、**全中心纤维至多这两点**、两个 `ContDiffAt`，以及两导数 coprod 的 bijectivity；不是仅用名字宣称 normal crossing。

**关键缺口准确位置：**在这些 statement 中，代数对偶并没有被等同为几何对偶；实际单交点 `hdual` 是 input，或由已供应的 cleared weak Whitney disk 数据推出。审计范围未找到从一般 algebraic-dual hypotheses 产出这些 cleared data 或 PRT 所需 framed generically immersed geometric-dual family 的闭合 producer。不能倒过来因输出 dual 仅 continuous 就否定这些较弱而正确的 π₁定理。

按根任务对 Powell–Ray–Teichner 2025 正式版 Theorem A 的 primary-source 核对，所需几何对偶输出是 **generically immersed framed** spheres，并不要求 spheres 全部 embedded 或彼此 disjoint；本节不会凭空加这个更强要求。本节没有独立重审该论文证明，源语义对照由根任务承担。

## 四、有限 Casson 对、无限塔与标准性定义不能混账

1. `Poincare4D.CassonFiniteStandardPair.exists_actual_finite_marked_pair`（canonical `Freedman/Casson/FiniteCancellation/ActualFiniteMarkedPair.lean:33`）是**真生产者**：输入仅原 `Fin 1 → Bool`，输出原 `FiniteSingleCancellation.Filled sign` 到原半径的闭双盘同胚，并保留整个 `OuterTorus 1` 的原 base 与全闭 normal-disk 参数。这里没有 wanted standardness/framing certificate 当额外输入。
2. `Poincare4D.CassonMarkedFamily.Arbitrary.exists_two_level_finite_marked_pair`（`TreeRealization/ArbitraryChildReplacement.lean:184`）保留任意有限 parent signs、child counts 及所有 child signs，给出原 `CappedChildrenSource` 的 full marked pair。它是真任意有限 two-level 结果；不是只构造一个无标记 B⁴。**旧 `CandidateFiniteCancellation` 注释说 finite cancellation 尚缺已经过时，不能用来扣掉这些现有成果。** 审计没有据此证明旧候选对所有不同 marking 约定逐字等价。
3. `InfiniteBranchingPlumbingTower.system`（`InfiniteBranchingTower.lean:71`）确实来自一般 `LevelTree`，不是只 explicit binary model。结构有 `width/kinkCount/sign/children`，已打印全字段；还证明真实 open-stage direct limit、whole compact-stage inclusion、每紧集落入有限 stage，以及实际物理边界内侧的四维 chart/`IsManifold ... 0`。**局部四维 manifold 不等于整个空间同胚标准 open handle。**
4. `CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph`（`InfiniteCorrectedBlockQuotient.lean:77`）的精确目标是 `BlockUnion T ≃ₜ Complement T`，即同一构造的 block adjunction 与实际 complement 识别。它不是 `CandidateCassonSpace T ≃ₜ D² × int D²`。
5. `CoreCassonTarget.CandidatePairStandard` / `CandidateMarkedStandard` / `candidate_cassonHandle_standard`（`research/core_casson_target/CandidateTargets.lean:75,81,88`）都是 **`def ... : Prop`**。后者的值为 `∀T, NoTerminalVertices T → CandidatePairStandard T`。`#check` 返回 `: Prop`，**不是该命题的 proof term**；`#print axioms` 只审计定义所用常量，绝不把它变成 theorem。本次实际 `#print` 已保留此区分。

当前 Claude 原 coface 的更新也不能遗忘：`coface_boundary_checkpoint` 已给整个原 child coface 的真实 boundary 定位和 parent attaching-face 避开；`finitePair_childPoint_mem_boundary_iff` 给 child normal-boundary iff。`framedFaceStatement_witness_iff` 是不同 finite-pair witness 下 statement 的等价归约；`CorrectedSignedFramedCheckpoint` 仍是 **Prop 定义/修正提案**，不是已经构造出任意 signed/ramified Casson design 的 theorem。当前 longitude/framing 争议由根任务和 Claude 处理，本审计不改变 contract。

现有 Claude `DesignTree` 拥有 sign/branching 的具体 prototype 与 shrinkability 生产者，但 `DesignAmbientEquivalence.lean` 自己明确不声称“arbitrary Casson handle identification / remaining Thm8.1 / DET”。与上面原 finite filling 的 full attachment/framing 桥，不能由抽象 transport 自动补出；本节不把任何 prototype theorem 改名算一般 CH 标准性。

## 五、canonical “DiskEmbeddingRetraction” 不是 Freedman 的 DET

`Poincare4D.PunctureCoreRetraction.exists_retraction_of_disk_filling`（`Poincare4D/DiskEmbeddingRetraction.lean:30`）输入本来已有 `d : Disk 4 → M` 的 `IsClosedEmbedding`、其内部像 open，并已给 `F : C(Disk 4, diskOutside d)` 及整 S³ boundary 的指定一致；输出 `M → diskOutside d` 的 retraction。

`exists_retraction_of_diskSphere_nullhomotopic`（`:79`）把 supplied filling 替成其 boundary map 的 Nullhomotopic，利用既有 disk extension 再拼接。两条是正确、可复用的闭覆盖/延拓证明。这里是**已嵌入的四维盘**，没有从任意 immersed 二维盘消去交点、没有 algebraic-dual/framing/locally-flat 结论。文件名中的 “DiskEmbedding” 不能作为 DET 覆盖证据。

## 六、静态依赖缺口结论

| 路径上的数学形状 | 本次代码证据 |
|---|---|
| 显式 finger-born clean disk、真实 sheet boundary arcs 和 extended framing | 已构造；fresh statement/axiom probes 通过。 |
| 对该显式模型实际 Whitney regular homotopy 到 embedding | 已构造；完整immersion、compact source support、endpoint closed embedding 均在类型中。 |
| 给原始/连续 filling 做相对浸入和 finite transverse self-position | 已构造；输出仍允许有限交点。 |
| 已有 geometric single-intersection sphere 或 cleared weak Whitney data → actual complement π₁同构 | 已证明条件消费者；full normal charts 可进一步由 differential data 构造。 |
| 一般 algebraic-dual / framed immersion hypotheses → cleared Whitney/capped tower/geometric-dual data | 本审计未找到闭合 producer；不能从上一行逆推。 |
| 原有限 signed filled pair 标准化 | 有实质已证结果，包含全参数 attachment；不当作无限极限定理。 |
| 一般原 Casson handle 的正确零标架、signed/ramified design 比较及全 pair 标准性 | 现有一般塔与目标定义不关闭它；当前 coface 定位是进展，framing/design 识别仍须实证。 |
| 一般 framed immersed disk family → disjoint locally flat embedded disks（DET） | 本节未找到满足该量词/输入/输出的完成 Lean theorem；不把弱连续 cancellation、有限模型或 Prop 定义作替代。 |

这是一份依赖/语义边界审计，不是失败预言，不判定原数学定理开放，也不重估整个项目百分比。h6/Morse cancellation 链由另一独立审计负责，此处未重复审阅。

## 声明索引（完整隐式类型见 linked fresh output）

| 全名 | 源文件及行 | Fresh 类型/公理输出 |
|---|---|---|
| `Poincare4D.PunctureCoreRetraction.diskOutside` | [DiskEmbeddingRetraction.lean:14](/Users/zeng/Lean4D-worktrees/codex/stable435/formal/Poincare4D/DiskEmbeddingRetraction.lean:14) | [CanonicalRetraction](../probes/disks_det/CanonicalRetraction.out) |
| `Poincare4D.PunctureCoreRetraction.exists_retraction_of_disk_filling` | [DiskEmbeddingRetraction.lean:30](/Users/zeng/Lean4D-worktrees/codex/stable435/formal/Poincare4D/DiskEmbeddingRetraction.lean:30) | [CanonicalRetraction](../probes/disks_det/CanonicalRetraction.out) |
| `Poincare4D.PunctureCoreRetraction.exists_retraction_of_diskSphere_nullhomotopic` | [DiskEmbeddingRetraction.lean:79](/Users/zeng/Lean4D-worktrees/codex/stable435/formal/Poincare4D/DiskEmbeddingRetraction.lean:79) | [CanonicalRetraction](../probes/disks_det/CanonicalRetraction.out) |
| `Poincare4D.CoreReembedding.ConnectedWhitneyMove.exists_actual_whitney_move` | [ConnectedWhitneyMove.lean:220](/Users/zeng/Lean4D-worktrees/codex/research/core_reembedding/ConnectedWhitneyMove.lean:220) | [LocalWhitney](../probes/disks_det/LocalWhitney.out) |
| `Poincare4D.CoreReembedding.ConnectedWhitneyMove.exists_whole_connected_whitney_move` | [ConnectedWhitneyMove.lean:253](/Users/zeng/Lean4D-worktrees/codex/research/core_reembedding/ConnectedWhitneyMove.lean:253) | [LocalWhitney](../probes/disks_det/LocalWhitney.out) |
| `Poincare4D.CoreReembedding.ActualFingerWhitneyDisk.isClosedEmbedding_fromUnitDiskActual` | [ActualFingerWhitneyDisk.lean:130](/Users/zeng/Lean4D-worktrees/codex/research/core_reembedding/ActualFingerWhitneyDisk.lean:130) | [LocalWhitney](../probes/disks_det/LocalWhitney.out) |
| `Poincare4D.CoreReembedding.ActualFingerWhitneyDisk.actualDisk_meets_sheets_iff_frontier` | [ActualFingerWhitneyDisk.lean:110](/Users/zeng/Lean4D-worktrees/codex/research/core_reembedding/ActualFingerWhitneyDisk.lean:110) | [LocalWhitney](../probes/disks_det/LocalWhitney.out) |
| `Poincare4D.CoreReembedding.ActualFingerWhitneyDisk.isOpenEmbedding_actualNeighborhood` | [ActualFingerWhitneyDisk.lean:145](/Users/zeng/Lean4D-worktrees/codex/research/core_reembedding/ActualFingerWhitneyDisk.lean:145) | [LocalWhitney](../probes/disks_det/LocalWhitney.out) |
| `Poincare4D.CoreWhitneyFraming.bijective_ambientFrame` | [ConnectedWhitneyFraming.lean:142](/Users/zeng/Lean4D-worktrees/codex/research/core_whitney_framing/ConnectedWhitneyFraming.lean:142) | [LocalWhitney](../probes/disks_det/LocalWhitney.out) |
| `Poincare4D.CoreWhitneyFraming.left_upper_tangent` | [ConnectedWhitneyFraming.lean:151](/Users/zeng/Lean4D-worktrees/codex/research/core_whitney_framing/ConnectedWhitneyFraming.lean:151) | [LocalWhitney](../probes/disks_det/LocalWhitney.out) |
| `Poincare4D.CoreWhitneyFraming.right_lower_tangent` | [ConnectedWhitneyFraming.lean:159](/Users/zeng/Lean4D-worktrees/codex/research/core_whitney_framing/ConnectedWhitneyFraming.lean:159) | [LocalWhitney](../probes/disks_det/LocalWhitney.out) |
| `Poincare4D.CoreWhitneyFraming.right_upper_normal` | [ConnectedWhitneyFraming.lean:167](/Users/zeng/Lean4D-worktrees/codex/research/core_whitney_framing/ConnectedWhitneyFraming.lean:167) | [LocalWhitney](../probes/disks_det/LocalWhitney.out) |
| `Poincare4D.CoreWhitneyFraming.left_lower_normal` | [ConnectedWhitneyFraming.lean:175](/Users/zeng/Lean4D-worktrees/codex/research/core_whitney_framing/ConnectedWhitneyFraming.lean:175) | [LocalWhitney](../probes/disks_det/LocalWhitney.out) |
| `Poincare4D.CoreWhitneyFraming.frame_at_corners` | [ConnectedWhitneyFraming.lean:185](/Users/zeng/Lean4D-worktrees/codex/research/core_whitney_framing/ConnectedWhitneyFraming.lean:185) | [LocalWhitney](../probes/disks_det/LocalWhitney.out) |
| `Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData` | [FiniteWhitneyCancellation.lean:18](/Users/zeng/Lean4D-worktrees/codex/research/core_reembedding/FiniteWhitneyCancellation.lean:18) | [WeakAndDual](../probes/disks_det/WeakAndDual.out) |
| `Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.exists_move` | [FiniteWhitneyCancellation.lean:35](/Users/zeng/Lean4D-worktrees/codex/research/core_reembedding/FiniteWhitneyCancellation.lean:35) | [WeakAndDual](../probes/disks_det/WeakAndDual.out) |
| `Poincare4D.CoreReembedding.FiniteWhitneyCancellation.exists_finite_moves` | [FiniteWhitneyCancellation.lean:44](/Users/zeng/Lean4D-worktrees/codex/research/core_reembedding/FiniteWhitneyCancellation.lean:44) | [WeakAndDual](../probes/disks_det/WeakAndDual.out) |
| `Poincare4D.CoreReembedding.FiniteWhitneyCancellation.exists_single_intersection` | [FiniteWhitneyCancellation.lean:117](/Users/zeng/Lean4D-worktrees/codex/research/core_reembedding/FiniteWhitneyCancellation.lean:117) | [WeakAndDual](../probes/disks_det/WeakAndDual.out) |
| `Poincare4D.CoreReembedding.GeometricDualMeridian.loop_nullhomotopic` | [GeometricDualMeridian.lean:44](/Users/zeng/Lean4D-worktrees/codex/research/core_reembedding/GeometricDualMeridian.lean:44) | [WeakAndDual](../probes/disks_det/WeakAndDual.out) |
| `Poincare4D.CoreReembedding.GeometricDualMeridian.chartMeridian_class_eq_one` | [GeometricDualMeridian.lean:157](/Users/zeng/Lean4D-worktrees/codex/research/core_reembedding/GeometricDualMeridian.lean:157) | [WeakAndDual](../probes/disks_det/WeakAndDual.out) |
| `Poincare4D.CoreReembedding.GeometricDualMeridian.tubeMeridian_last_kills` | [GeometricDualMeridian.lean:195](/Users/zeng/Lean4D-worktrees/codex/research/core_reembedding/GeometricDualMeridian.lean:195) | [WeakAndDual](../probes/disks_det/WeakAndDual.out) |
| `Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData.mk` | [FiniteWhitneyCancellation.lean:18](/Users/zeng/Lean4D-worktrees/codex/research/core_reembedding/FiniteWhitneyCancellation.lean:18) | [WeakAndDual](../probes/disks_det/WeakAndDual.out) |
| `Poincare4D.CoreReembedding.RelativeWhitneyImmersion.exists_relative_immersion` | [RelativeWhitneyImmersion.lean:91](/Users/zeng/Lean4D-worktrees/codex/research/core_reembedding/RelativeWhitneyImmersion.lean:91) | [GeneralPosition](../probes/disks_det/GeneralPosition.out) |
| `Poincare4D.CoreReembedding.SimultaneousWhitneyPosition.exists_relative_simultaneous_filling` | [SimultaneousWhitneyPosition.lean:111](/Users/zeng/Lean4D-worktrees/codex/research/core_reembedding/SimultaneousWhitneyPosition.lean:111) | [GeneralPosition](../probes/disks_det/GeneralPosition.out) |
| `Poincare4D.ComplementMeridians.WeakWhitneyComplement.complement_bijective_of_cleared_whitney_disks` | [WeakWhitneyComplement.lean:21](/Users/zeng/Lean4D-worktrees/codex/research/core_complement_meridians/WeakWhitneyComplement.lean:21) | [Complement](../probes/disks_det/Complement.out) |
| `Poincare4D.ComplementMeridians.NormalImmersionComplement.complement_bijective_of_geometric_dual` | [NormalImmersionComplement.lean:169](/Users/zeng/Lean4D-worktrees/codex/research/core_complement_meridians/NormalImmersionComplement.lean:169) | [Complement](../probes/disks_det/Complement.out) |
| `Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement.RegularDifferentialData` | [DifferentialNormalComplement.lean:21](/Users/zeng/Lean4D-worktrees/codex/research/core_normal_immersion_atlas/DifferentialNormalComplement.lean:21) | [DifferentialDual](../probes/disks_det/DifferentialDual.out) |
| `Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement.DoubleDifferentialData` | [DifferentialNormalComplement.lean:31](/Users/zeng/Lean4D-worktrees/codex/research/core_normal_immersion_atlas/DifferentialNormalComplement.lean:31) | [DifferentialDual](../probes/disks_det/DifferentialDual.out) |
| `Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement.complement_bijective_of_differential_geometric_dual` | [DifferentialNormalComplement.lean:83](/Users/zeng/Lean4D-worktrees/codex/research/core_normal_immersion_atlas/DifferentialNormalComplement.lean:83) | [DifferentialDual](../probes/disks_det/DifferentialDual.out) |
| `Poincare4D.CoreNormalImmersionAtlas.TransverseDualSeed.complement_bijective_of_transverse_dual` | [TransverseDualSeed.lean:109](/Users/zeng/Lean4D-worktrees/codex/research/core_normal_immersion_atlas/TransverseDualSeed.lean:109) | [DifferentialDual](../probes/disks_det/DifferentialDual.out) |
| `Poincare4D.CassonFiniteStandardPair.exists_actual_finite_marked_pair` | [ActualFiniteMarkedPair.lean:33](/Users/zeng/Lean4D-worktrees/codex/stable435/formal/Poincare4D/Freedman/Casson/FiniteCancellation/ActualFiniteMarkedPair.lean:33) | [CassonModels](../probes/disks_det/CassonModels.out) |
| `Poincare4D.CassonMarkedFamily.Arbitrary.exists_two_level_finite_marked_pair` | [ArbitraryChildReplacement.lean:184](/Users/zeng/Lean4D-worktrees/codex/stable435/formal/Poincare4D/Freedman/Casson/TreeRealization/ArbitraryChildReplacement.lean:184) | [CassonModels](../probes/disks_det/CassonModels.out) |
| `Poincare4D.InfiniteBranchingPlumbingTower.system` | [InfiniteBranchingTower.lean:71](/Users/zeng/Lean4D-worktrees/codex/stable435/formal/Poincare4D/InfiniteBranchingTower.lean:71) | [CassonModels](../probes/disks_det/CassonModels.out) |
| `Poincare4D.InfiniteBranchingPlumbingTower.compact_subset_wholeInclusion` | [InfiniteBranchingTower.lean:134](/Users/zeng/Lean4D-worktrees/codex/stable435/formal/Poincare4D/InfiniteBranchingTower.lean:134) | [CassonModels](../probes/disks_det/CassonModels.out) |
| `Poincare4D.InfiniteBranchingPlumbingTower.Interior.isManifold_zero` | [InfiniteBranchingInterior.lean:78](/Users/zeng/Lean4D-worktrees/codex/stable435/formal/Poincare4D/InfiniteBranchingInterior.lean:78) | [CassonModels](../probes/disks_det/CassonModels.out) |
| `Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.homeomorph` | [InfiniteCorrectedBlockQuotient.lean:77](/Users/zeng/Lean4D-worktrees/codex/stable435/formal/Poincare4D/Freedman/Casson/TreeRealization/InfiniteCorrectedBlockQuotient.lean:77) | [CassonModels](../probes/disks_det/CassonModels.out) |
| `Poincare4D.CoreCassonTarget.CandidatePairStandard` | [CandidateTargets.lean:75](/Users/zeng/Lean4D-worktrees/codex/research/core_casson_target/CandidateTargets.lean:75) | [CassonModels](../probes/disks_det/CassonModels.out) |
| `Poincare4D.CoreCassonTarget.CandidateMarkedStandard` | [CandidateTargets.lean:81](/Users/zeng/Lean4D-worktrees/codex/research/core_casson_target/CandidateTargets.lean:81) | [CassonModels](../probes/disks_det/CassonModels.out) |
| `Poincare4D.CoreCassonTarget.candidate_cassonHandle_standard` | [CandidateTargets.lean:88](/Users/zeng/Lean4D-worktrees/codex/research/core_casson_target/CandidateTargets.lean:88) | [CassonModels](../probes/disks_det/CassonModels.out) |
| `Poincare4D.CoreReembedding.WhitneyChartTransport.exists_move` | [WhitneyChartTransport.lean:18](/Users/zeng/Lean4D-worktrees/codex/research/core_reembedding/WhitneyChartTransport.lean:18) | [WholeMoveAdapter](../probes/disks_det/WholeMoveAdapter.out) |
| `Poincare4D.CoreReembedding.WhitneyWholeImmersion.contDiff_moved` | [WhitneyWholeImmersion.lean:32](/Users/zeng/Lean4D-worktrees/codex/research/core_reembedding/WhitneyWholeImmersion.lean:32) | [WholeMoveAdapter](../probes/disks_det/WholeMoveAdapter.out) |
| `Poincare4D.CoreReembedding.WhitneyWholeImmersion.isImmersionAt_moved` | [WhitneyWholeImmersion.lean:67](/Users/zeng/Lean4D-worktrees/codex/research/core_reembedding/WhitneyWholeImmersion.lean:67) | [WholeMoveAdapter](../probes/disks_det/WholeMoveAdapter.out) |
| `Poincare4D.CoreReembedding.WhitneyWholeImmersion.injective_moved_final` | [WhitneyWholeImmersion.lean:137](/Users/zeng/Lean4D-worktrees/codex/research/core_reembedding/WhitneyWholeImmersion.lean:137) | [WholeMoveAdapter](../probes/disks_det/WholeMoveAdapter.out) |
| `Poincare4D.CoreReembedding.WhitneyWholeImmersion.proper_moved` | [WhitneyWholeImmersion.lean:125](/Users/zeng/Lean4D-worktrees/codex/research/core_reembedding/WhitneyWholeImmersion.lean:125) | [WholeMoveAdapter](../probes/disks_det/WholeMoveAdapter.out) |
| `Poincare4D.CoreReembedding.RelativeWhitneyFilling.exists_relative_patch_filling` | [RelativeWhitneyFilling.lean:98](/Users/zeng/Lean4D-worktrees/codex/research/core_reembedding/RelativeWhitneyFilling.lean:98) | [WholeMoveAdapter](../probes/disks_det/WholeMoveAdapter.out) |
| `Poincare4D.ActualSignedRamifiedDesignBridge.coface_boundary_checkpoint` | [ActualSignedCoface.lean:298](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/ActualSignedCoface.lean:298) | [CurrentCoface](../probes/disks_det/CurrentCoface.out) |
| `Poincare4D.ActualSignedRamifiedDesignBridge.finitePair_childPoint_mem_boundary_iff` | [ActualSignedCoface.lean:464](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/ActualSignedCoface.lean:464) | [CurrentCoface](../probes/disks_det/CurrentCoface.out) |
| `Poincare4D.ActualSignedRamifiedDesignBridge.framedFaceStatement_witness_iff` | [ActualSignedCoface.lean:435](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/ActualSignedCoface.lean:435) | [CurrentCoface](../probes/disks_det/CurrentCoface.out) |
| `Poincare4D.ActualSignedRamifiedDesignBridge.CorrectedSignedFramedCheckpoint` | [ActualSignedCoface.lean:517](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/ActualSignedCoface.lean:517) | [CurrentCoface](../probes/disks_det/CurrentCoface.out) |

本次实际 9 组 fresh probes 全部 exit 0；48 个传递公理查询（另检查 BoundaryData 构造子完整字段），观察集恰为 `Classical.choice, Quot.sound, propext`，unexpected=[]。这不是 whole-library 重编/全库接纳记录；不是上述未证 Prop 的证明。
