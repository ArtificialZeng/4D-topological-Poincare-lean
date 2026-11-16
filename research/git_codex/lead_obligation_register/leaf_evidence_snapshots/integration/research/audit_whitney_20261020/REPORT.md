# Whitney Disk / Whitney Trick 接口静态审计

日期：2026-10-20（+08）。这是依赖、精确类型、定义语义与既有证明对象的审计；没有修改架构、数学源文件、完成度或原题。原题仍是已被人类证明的四维**拓扑**庞加莱定理；本文中的缺口是 Lean 工程缺口。

## 总裁定

**工程确实证明了固定 finger 模型上的 Whitney 盘、指定边界标架及移交，也证明了若干真实有限 Casson 构造和条件补空间定理。当前实际五维配边的四维中层上，代数交点数据 → 一般 framed immersed Whitney 盘 → 互不相交的 locally flat embedded Whitney 盘 → 受控几何消交 → 2/3 柄消去 → proper 乘积，这条实际对象链尚未闭合。**

关键区别不是声明有没有“Whitney”这个名字，而是它是否从实际前置数据生产所需几何结论。`#print axioms` 允许判定证明对象是否依赖未证公理，不能消除类型中明写的几何输入；对 `def ... : Prop` 打印公理更不能证明该命题。

## PASS / MISSING / BLOCKED 总表

表中 PASS 严格限定该行范围。各行的完整 Lean 类型、前置依赖、路径行号、对象来源及编译收据分别在三个子报告和原始探针输出中，不把省略展示当作省略假设。

| ID | 接口 | 判定 | 现有代码事实 | 尚未生产的实际输入/输出；编译边界 |
|---|---|---|---|---|
| W01 | 实际 W 及其单连通性 | **PASS** | `Poincare4D.ActualProductConsumer.exists_actual_W_package` 生产同一 `CappedCylinder U` 的可缩、单连通、SCI 等；`Poincare4D.CappedBoundary.four_dimensional_model_finrank` 的实际结论为 **5**。 | 不是四维中层或盘补空间的单连通性。实际对象导入/公理检查通过。见 MIDDLE。 |
| W02 | 指定实际中层作为四维 DET 环境 | **BLOCKED** | 原正则层带有真实 subtype、flow 和 slab homeomorphism；参考库 `DifferentialGeometry.Manifold.RegularLevel.levelChartedSpace` / `levelIsManifold` 有真实正则层图册。 | 参考接口含 `[I.Boundaryless]`；整个 native-Icc W 有边界。实际调用链尚未提供选定中层的相容四维模型、边界和所需群数据。不能从 W 的性质自动转移。相关既有接口导入检查通过。见 MIDDLE。 |
| W03 | 代数交数 → 相反符号点配对 | **BLOCKED**（实际链） | 参考 `DifferentialGeometry.Topology.BlockConfig.count`、`exists_opposite_zeros`、`exists_unit_count` 分别表达带符号计数、相反符号零点和代数单位交数；配对定理还有横截性及 `natAbs(count) < zerosCard` 等明确前提。 | 已有参考源码；本轮相应完整高维链缺现成 4.35 对象，未冒称重新编译通过。实际四维中层的对应 BlockConfig/曲面及交配对输入未构造。见 HANDLE。 |
| W04 | 任意实际配对 → framed immersed Whitney disks | **MISSING** | 未找到从实际中层的代数配对和对偶数据出发的一般生产者。 | 局部标准 finger 盘不具有这条普遍量词。参考 `BlockConfig.exists_whitneyDisc` 要求 `6 ≤ n`，以及指定层/补空间单连通等条件，不能用于实际 n=5。见 DISKS、HANDLE。 |
| W05 | 固定 finger 模型的实际盘与标架 | **PASS**（分别限定模型） | `Poincare4D.CoreReembedding.ActualFingerWhitneyDisk.isClosedEmbedding_fromUnitDiskActual`、`.actualDisk_meets_sheets_iff_frontier`、`.isOpenEmbedding_actualNeighborhood` 在原 finite plumbing 产实际盘/邻域；`Poincare4D.CoreWhitneyFraming.bijective_ambientFrame` 及边界切/法向、角点匹配在 connected polynomial disk 上产指定标架。 | 这些分别是真几何证明，而非仅有连续方形；不能凭这几个签名声称标架已经完整运输到前一原 finite 盘或任意给定盘。既有对象官方 4.35 导入及标准公理检查通过。见 DISKS。 |
| W06 | immersed Whitney disks → 一般 clean locally flat embedded disks / DET | **MISSING** | 未找到在实际四维工作空间中生产完整 DET 结论的已证声明。 | 缺实际适用盘族、对偶球与交/自交条件、正确 framing、受保护补空间群控制及通用嵌入结论。不能由有限 Casson cancellation 或局部盘例子替代。见 DISKS、MIDDLE。 |
| W07 | 固定模型上的实际 Whitney move | **PASS**（限定模型） | `Poincare4D.CoreReembedding.ConnectedWhitneyMove.exists_whole_connected_whitney_move` 对显式构造的整个 finger 映射给出 regular homotopy/终点嵌入等结论。 | 不是任意实际中层 Whitney disk 的消交定理，也没有把所有实际柄的 attaching/belt sphere 放进该模型。既有对象导入及公理检查通过。见 DISKS。 |
| W08 | 有限弱消交 → 2/3 柄几何消交 | **BLOCKED** | `Poincare4D.CoreReembedding.FiniteWhitneyCancellation.exists_finite_moves`、`.exists_single_intersection` 是真实连续映射/相对同伦定理，消费 `BoundaryData`、已清除内部等数据。 | 其类型不要求也不输出整映射为 immersion/embedding；注释明确允许 singular 数据。因此该结论不能直接实例化几何柄消去。导入及公理检查通过；定义本身并非错误，只是范围较弱。见 DISKS。 |
| W09 | 给定几何对偶/清除盘 → 补空间基本群控制 | **PASS**（条件消费者） | `Poincare4D.CoreReembedding.GeometricDualMeridian.chartMeridian_class_eq_one`；`Poincare4D.ComplementMeridians.WeakWhitneyComplement.complement_bijective_of_cleared_whitney_disks` 等有真实 meridian / π₁ 结论。 | 完整正常图册、指定 normal patch、唯一交点或 cleared BoundaryData 等仍为显式前提；不生产代数对偶 → 几何对偶。连续球映射足以支持其已证 π₁ 结论，不能据此冒称已满足 PRT 的一般位置对偶球输出。既有对象导入及公理检查通过。见 DISKS。 |
| W10 | 有限 Casson / 任意层树构造 → 无限 Casson 标准性 | **MISSING**（无限标准性） | `Poincare4D.CassonFiniteStandardPair.exists_actual_finite_marked_pair` 等有限 producer、任意层树 `system` 和 `InfiniteCorrected.homeomorph` 均有真证明；后者目标是实际 block union / complement 的相互识别。 | 它们不是标准开 2-handle 的相对同胚。`Poincare4D.CoreCassonTarget.candidate_cassonHandle_standard` **仅是 `Prop` 定义**，不是其证明。已存在的有限/模型声明导入及公理检查通过，不改变无限结论状态。见 DISKS。 |
| W11 | Whitney 消交 → 实际 2/3 柄几何消去 | **BLOCKED** | 参考 `DifferentialGeometry.Topology.BlockConfig.exists_single_zero` 区分实际 `zerosCard=1` 与带符号 `abs(count)=1`；`exists_cancel_pair` 消费完整 `isCancellingPair` 几何证书。 | 生产 single zero 的链要求环境 `6 ≤ n`，实际 W 为 5 维。局部消费定理没有该限制，是因为唯一流线/横截导数等已放入前提。参考链 SOURCE_ONLY，不能算当前已验证实际 5D producer。见 HANDLE。 |
| W12 | 所有实际柄消去 → 同一 W 的 proper 乘积 → 原题 | **BLOCKED** | `Poincare4D.ActualProductConsumer.poincare_of_actual_smoothing_and_bare_proper_product` 消费输出 `Nonempty (CappedCylinder U ≃ₜ P × unitInterval)` 的 product 函数；`endRespectingProduct_of_unmarked` 直接消费这个实际同胚。二者都是真实条件归约。 | 局部 crossing、ordered attachment 和 regular slab product 均不生产所需全局乘积。既有条件归约导入/公理检查通过，不能当作乘积已证明。见 HANDLE。 |

## 精确类型与构建证据入口

- **DISKS**：`sections/DISKS_DET.md`；`probes/disks_det/EXACT_TYPES.md` 是逐声明完整类型索引；`*.lean` 和对应 `.out` 打印核心定义与 `#check @...`、`#print axioms`；`verification.json` 保存命令、输入与失败/成功区分。
- **MIDDLE**：`sections/ACTUAL_MIDDLE_LEVEL.md`；`probes/actual_middle_level/probe.log` 与 `reference-probe.log`；收据 `receipt.json` / `reference-receipt.json`。实际声明使用 Lean 的传递 `collectAxioms` 强制仅允许标准三公理，参考层接口另有显式 `#print axioms`。
- **HANDLE**：`sections/HANDLE_CANCELLATION.md`；`handle_cancellation_probe/build/CanonicalSignatures-002.log`、`LocalSignatures-002.log` 是成功的实际声明完整类型/公理输出。`REFERENCE_STATEMENTS.md` 是无法加载的参考声明的原始完整源签名及上下文，**不是**伪造的已加载 Lean 类型。
- **文献对应**：`PRT_2025.md`，正式 2025 版本的 Theorem A/B、几何/代数对偶区别与本工程适用边界。
- **清单与截点**：`SCOPE.md`、`HEADS.json`、`inventory.json`、`declarations.csv`。发现清单不是完成度统计。

## 定义忠实性与循环风险裁定

局部 polynomial/finger 构造、有限 marked pair、正规图册与条件补空间定理都有实质内容，应按实际量词保留。另一方面，`BoundaryData` 允许奇异连续数据，`CandidatePairStandard` / `candidate_cassonHandle_standard` 是待证命题定义，`WholeUpperComparison` 的 homeomorphism 是结构字段，实际 product 是 endpoint 的函数参数。这些都是**显式未消除输入**，不是 custom axioms 或暗中完成的证明。若用它们给上游同名目标记为完成，就形成语义上的依赖闭环；本轮没有这样计分。

本审计未在已成功加载的关键声明中发现 `sorryAx` 或新增未证数学公理；允许的传递依赖只有 `propext`、`Classical.choice`、`Quot.sound`。这不是对所有历史草稿或缺对象参考链的全库无公理认证。没有把 source-only 的源代码通过、定义的公理清单、模型同胚或模型共识当作实际 Freedman 定理完成的证据。

**原题没有因本轮审计被弱化、重定义或宣称完成。本轮不修改任何完成度百分比。**
