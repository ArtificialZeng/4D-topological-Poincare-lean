# 规定 Γ、相对 Euler 与真实修复：2026-11-01 源码诊断

任务：CX-PRESCRIBED-GAMMA-EULER-SPEC-20261101。作者：`/root/review_unit_whole_cut_20261031`。这是限定 SOURCE-ONLY 诊断和后继契约，**没有新 Lean 证明、编译、独立验收、提交或模型派发**。已保存的冻结检查点没有改动。完整四维拓扑庞加莱原题仍未完成。

## 结论先读

目前已有输入不能经通用接口直接推出 SAME cap 的 `eΓ = -2 * Σ(actual double-point signs)`，更不能推出 `eΓ = 0`。这里真正应保留的量是**规定 Γ 边界的相对总交数**：在同一 G 原生坐标、同一源序和符号约定下，待建立的实际几何公式为

`IΓ(cap, prescribed push-off) = eΓ(cap) + 2 * Σ(actual double-point signs)`。

要得到用户关心的等式，还须从**当前原始 T/hT/w、当前 cap 和当前 Γ**真实证明 `IΓ = 0`。普通 generator/core 圆在 `ieSet` 中 nullhomotopic，不是该总交数为零或在 cap 补空间中的 prescribed parallel linking 为零。现有自由 G 法向常数 δ 推离已经计算了两倍自交贡献；它没有供应 Γ 的 `IΓ = 0`。

这并不证明具体 `ieMarkedChart` 的等式为假，也不证明当前具体 cap 一定要修复。准确状态是：**具体原始 linking/relative pairing 的零供应者尚未找到；泛化为任意 MarkedBoundaryFrame 的原始规格则确实不足。** 先做下文可直接编译冻结的真实对角导数叶，然后完成实际 Γ 相对计数，再针对原始几何判定零/修复；不要冻结一个已经被扭曲标准盘测试否定的通用零 raw。

即便最终供应 `eΓ = -2Σ`，还需要 `Σ=0` 或真实改变 cap 的修复，才能得到规定标架零障碍。现有有限 selfPairs/无三重点没有断言这项有向和为零。

## 目前各对象到底是什么

1. **规定 Γ 的物理参数与 section。** `actual_marked_comparison_physical_room/source/MarkedBoundarySolidTorusTarget.lean:19` 定义真实 `markedBoundaryPhysical c β (θ,w) = c(θ,β+w)`。全闭 solid torus、开嵌入、零轴与 cap 的字面相等已有供应。`actual_original_same_cap_boundary_frame/source/MarkedBoundaryFrameTarget.lean:19` 的 `markedColumn` 是同一 c 的真实法向导数列；`:30` 的 `MarkedBoundaryFrame` 中 sigma 是该导数第一列在 **cap 的真实法向商**的 class。它是 chart-derived frame，尚不是“由两条独立 Whitney 球面弧诱导且同一”的断言。
2. **自由 normal 与 prescribed normal 的差。** `NormalizedMarkedComparisonTarget.lean:20` 的 transition 是 `c.symm ∘ G.H` 的真实垂直导数；`reading θ = (transition θ).symm 1`，sigma 的真实自由 quotient 坐标等于 reading，`HasNonzeroExtension M.sigma ↔ D.integer.value=0`。因此 G 的固定 δ 在 marked 坐标中是 `transition θ δ`；规定第一列在 G 坐标中是 `reading θ`，一般不是常数 δ。A=transition⁻¹ 不是复线性假设，也不是整数零的证明。
3. **物理 Γ 的非线性与 base drift。** `SameGMarkedOverlapTarget.lean:39` 的 `coordinates = chart.symm ∘ markedBoundaryPhysical`，并无 fibre-preserving 字段。真实 Γ 的坐标是 `(base_r(θ), normal_r(θ)) = Dov.coordinates(θ,r•1)`。不能将它改成 `(θ,normal_r(θ))` 后声称物理相等。根正在独占 `actual_prescribed_gamma_nonlinear_winding` 证明实际非零 normal loop 与 `r•D.reading` 的同伦及 winding=D.integer.value；本诊断不重做，也不将其尚在写入的候选当作已验收证明。
4. **当前模型源上的标记没有消掉整数。** `RoundMarkerTarget.lean:51` 的 K 来自同一 Q/cut/parameter inverse；真实源 loop 是 `conj(normalized(D.reading(conj(phi))))`。`actual_current_marker_integer` 已计算该双共轭 loop 的整数仍等 `D.integer.value`。两次符号反转互相抵消，不是零。这里只消费该已完成作者 packet，不独审本线程自己的证明。
5. **已有原始全局 consumer。** 固定 proof `1e3f3323ffdbdb01966d5a7ddd176e52fe31afe6`，`OriginalGlobalPushOffTarget.lean:85` 起 `NormalizedRealizedWithGlobalPushOff` 保留同一 cap/g/原始旧字段、规范化 G'、所有 old cut/marked/round callbacks，追加整个 disk 的自由 push-off 与同一 U 的范围控制。它没有追加 prescribed sigma 的非零延拓或 relative self-intersection 零。

## 原始 chart 和 cap 构造：哪些额外信息真实存在

已经找到具体 chart 定义，不能只按任意 c 推断原始几何：

- Claude `actual_explicit_incoming_seam_atlas/source/IncomingAtlas.lean:709`：`ieMarkedChart` 是真实 `markPE` 与指定 `lChartDiffeo(...markIndex...)` 的复合。固定原证明提交 `9aefa02ef9cb4a3878b9bba74be6125f9ce3b9ad`。
- Claude `actual_three_stage_smooth_atlas/source/MarkedAtlas.lean:219`：`markFwd neg center (z,w) = (center + planeTwist neg (rs(faceRadius-1) w), planeTwist neg (rs(innerRadius-1) z))`；反图 `:224` 也真实给出。这里有规定的角度、交换、共轭/符号与径向参数，不能自由改成 z^k 扭转图卡。
- `IncomingMarkedChartConsumer` 将 c 的整个 annulus 逐点识别为原始 `TorusNeighborhood.innerOpenPoint(annulusMark p)`；unit 两角均保留。**但该点式 chart 公式还未被当前 cap 的 filling 供应为 prescribed relative self-intersection/linking 计算。**
- Claude `actual_incoming_native_cut_nullity/source/IncomingMarkedCut.lean:39,45,59,66,81`：真实原始 w-line、signed child-line、z-line nullity，以及 SAME β/circle 参数的 cut contraction 均已真证。这些同伦的目标是 `ieSet`；未给出在 `ieSet \ cap '' disk` 内的 prescribed parallel contraction，也未给出一个相对 Γ 的双盘零交数证书。
- `actual_incoming_immersed_cap_next_spec/source/IncomingImmersedCapCore.lean:27` 实际调用 `NativeImmersedCap.immersedCap_holds`，使用上述 **一个 β 的 core nullity**。Claude generic `ImmersedCapTarget.lean` 对任意合法 c 提供 smooth immersed disk、map-level collar 与固定 collar 的同伦。它不提供 β 参数族的无交 filling、规定正常 section 延拓或 self-intersection 零。
- `OriginalImmersionCapPairTarget.lean:75` 的 OriginalCapReady 保留 d0/cap/a、同一 chart collar、真实 self-transverse/finite/no triples、g 边界避交等。没有与旧 lens `TubeArcData/OpenTwoMatchedEdges` 的同一几何识别字段，也没有独立 Whitney source trace 与本 M.sigma 的 equality。

因此，实际 chart 的特殊 markFwd 可能帮助以后证明原始 peripheral linking；**现有 core nullity 的调用不能自行提供它。** 也不能声称该生成器从任意零边界环生成了一个自动零标架 cap。

## 已有真正可复用的 Euler/degree 供应者

以下不是将来计划，已存在数学正文；无需再派一轮重写通用度数理论。

| 已有供应者 | 实际结论 | 当前适用边界 |
|---|---|---|
| `ComplexNormalIndex.normalIndex_eq_euclidean_localDegrees`，stable435 `ComplexNormalIndex.lean:27` | 真实有限正则零点的导数符号和 = Euclidean local degree 和 | 需实际 whole-disk complex field、有限零集、边界非零、正则性 |
| `CircleDegreeWinding.normalIndex_eq_boundaryWinding`，`:61` | 真实 normalIndex = 真实规范化边界 winding | 已有 scalar degree 桥；不用再证明一次 |
| `FiniteSignedCount.signedCount_eq_normalIndex`，`:150` | 完整有限 kinky 模型实际总交数 = normalIndex + 2Σsign | 模型 field 在所有 hole 上等同一个非零 w；不是任意实际 G 的自动结论 |
| `FiniteBoundaryWinding.signedCount_eq_actual_normalWinding`，`:102`；`signedCount_zero_iff_winding`，`:118` | 完整模型实际总交数 = 真实边界 normalWinding + 2Σ；零 iff winding=-2Σ | 正确通式及方向已在库；缺当前实际 Γ/cap 的 transport/zero 供应者 |
| `FiniteCorrectedOuterMark.correction`，`:21`；`FiniteMarkedPushOff.signedCount_eq_zero_of_marked_boundary`，`:107` | **指定的 corrected model boundary** 的真实 push-off 总交数零 | source 注释明确不命名父级 preferred/Kirby zero framing；correctedMark 和 actual Γ 需逐参数识别或真实同伦，不可从 image 相同代替 |
| `ActualGFrameBoundaryObstruction.gFrameCoordinates`、`gFrameCoordinates_boundary_reading`，Core `:21,:62` | 真正由同一 G 构造 whole-disk smooth normal trivialization，边界等真实 G quotient read | 可直接用于对角导数和 field/index，不必重新做法向 bundle/平凡化 |
| `SameGGlobalPushOffMain` / `OriginalGlobalPushOffMain` | 整个源上的固定 δ 实际交点完整、有限、实际源对单射、空代表集包括 | δ 常数；未含 variable field 的对角零点 |
| `SameGPushNativeMain` | 左真实 shifted operator = **右** B⁻¹；右 = 左 B⁻¹；对应实际原生符号 | 与 root/marked 作者的 global signed sum 合并，不重复实现 |

`ProductBoundaryDegree.circle_degree_zero_of_cone_boundary_nullhomotopic` 也是强真实供应者，但输入是**实际 cone-pair 的整个 bidisk boundary 在 PuncturedPair 中的 nullhomotopy**。它不是普通 core-circle nullity；没有该 cone-boundary 的实际识别和同伦，不能拿它替当前 Γ 绕数置零。

在所读新 consumer 中，没有找到当前 SAME cap 的 prescribed linking/total-pairing-zero supplier。此为有界源码结论，不是声称整个数学文献不存在该定理。

## 扭曲标准盘的可验证测试

这是用来拒绝错误 generic raw 的数学测试，**不是本轮新 Lean 反例，也不是具体 ieMarkedChart 的反例**。

在 flat ℂ² 的一个内点图里，取 `cap(z)=(z,0)`、β=1、`G(z,v)=(z,v)`。对 z≠0 的环带，

`c_k(z,w) = (z, z^k * (w-1))`,
`c_k⁻¹(z,y) = (z, 1 + z^(-k)*y)`，k∈ℤ。

它是环带上真实 smooth partial diffeomorphism，且对整个 collar `c_k(z,1)=cap(z)`。同一 disk 嵌入、无 double points，core circle 在 ℂ² 中可收缩。marked 正常第一列为 z^k，free→marked transition 为 z^(-k)，因此 `reading(z)=z^k`，现有 `WindingTwists.integerWinding_standardTwist` 真正证明该 literal coordinate twist 的 integer=k。取 k=1，generic `eΓ=-2Σ` 就错误地给出 1=0。

这里改的是 c_k；**固定 c 后不能随意改 `MarkedBoundaryFrame` 的规定列**。真实 prescribed loop `(z,r*z^k)` 还显示其 total relative pairing 可以带 k，说明正是漏掉了 IΓ 项。完整 half-space/native/chart 参数实例本轮未形式化；不要伪报此测试已经编译成原始 T/hT/w 的 counterexample。

## 接下来可直接动手的契约与停止边界

`RAW_AND_LEAVES.md` 给出一个真实 **original ieSet/SAME G 对角原生导数 raw**，没有假设 operator/winding/Euler 结论，没有重选 cap、G、source 或 Γ。它是下一最小叶；原始现有 consumer 已内供它的所有几何数据。它只需链式法则、已有 actualFreeJet/actualNormalRead 和 hfree。此契约作为源码文档，尚未写成新 `.lean` 或声称 elaboration 成功。

完整 Euler 后继还要真实 regular field 的 Γ 边界 transport、整个源 collision 分解及对角/非对角符号。库中 degree 求和及模型计数已有，不能当作缺失理论重做。最后 `IΓ=0` 或真实 cap 修复仍是独立主难点；本轮不把这些内容隐藏为一个已成功 Ready 字段。

若最终具体 eΓ 非零，改变自由 G、正半径、round 参数、双共轭或改名 correctedMark 都不改变同一规定 section 的延拓障碍。需要真正的 cap/Whitney边界 twist/cusp 等几何修改，并按其实际类型重建原始 g 避交、finite packet、同一规定边界 trace 等账本。仅内部局部 kink 一般只给偶数变化；不能保证任意整数归零。旧 lens 零修复可复用，但先要供应真实 lens/Whitney identification；不能断言改盘仍是旧 cap。

## 证据与诚实限制

`EVIDENCE.json` 固定 42 个所读 source 的 SHA256 与锚点行、10 个既有成功回执、7 个所读 baseline 模块在当前 original consumer 环境中的第一对象路径/哈希。所选 10 个成功回执的当前源码、成功 snapshot、log、object 的回执绑定均核对；没有新编译。所选 IncomingImmersedCapCore 旧成功日志有 3 条 warning，真实记录；其余所选日志 0 条。baseline 七模块的正文已读、当前首对象已固定，但本轮没有重新审计它们的旧源构建回执，故不扩大成新 std3/闭包验收。前次 source-only bridge 的 11 份审计记录仅继承引用，没有重复全库审计。

当前 root nonlinear Γ 和 marked global sign 作者仍在独占各自 scope；本报告只读其接口，不改源码、不重复派发。此诊断结束后释放本 scope，由 root 决定并实际编译下一 raw。原题 UNPROVED。
