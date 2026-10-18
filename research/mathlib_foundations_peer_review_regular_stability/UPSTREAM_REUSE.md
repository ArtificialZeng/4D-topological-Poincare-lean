# 固定上游快照复用检查

本次只读检查 `research/mathlib_upstream`，commit **`fbc1661a327737928fe9d69b74f7deaa09eecfbc`**。没有联网、修改 Lean/配置或启动新证明。已对照本地 `CompactRegularStability.lean` 两项与 `CoincidenceStability.lean` 两项的完整 statement/proof。

## 可直接替代程度

| 本地声明 | 本次检索/审读结论 |
|---|---|
| `IsCompact.exists_pos_forall_injective_at_zero_of_norm_sub_lt` | 在检索的 calculus / normed operator / finite-dimension / compact-neighborhood 源中，未定位到相同“原零点处注入 ⇒ 任意点态小扰动的新零点处注入”的成品 statement。其全部机制已有：连续紧像、注入算子的开放性、紧集在开集内的统一厚化。它是这些原语的方便封装。 |
| `IsCompact.exists_pos_forall_injective_fderiv_at_zero_of_norm_sub_lt` | 原数据版的一次导数特化；上游 `ContDiff.continuous_fderiv` 直接提供所需连续性。没有另一个分析论证。 |
| `norm_fderiv_prod_sub_sub_le` | 未定位到同名或直接同形的差分 estimate；但其内容可直接由现有 `HasFDerivAt.comp/sub`、两个投影导数、`ContinuousLinearMap.sub_comp`、`opNorm_comp_le` 和 `norm_fst_le` 组合。现 proof 中逐点证明复合界的最后几行可用已有算子范数复合界简化，非缺少上游数学工具。 |
| `IsCompact.exists_pos_forall_injective_fderiv_coincidence_of_norm_sub_lt` | compact zero stability 应用于 `q ↦ f q.1-h q.2`，再用上一行 estimate 控制误差。未定位到直接现成的 compact coincidence statement；不需要上游独立的 Sard / immersion / transversality 定理。 |

这里的“未定位”只描述本次限定源码检索，**不是“全库没有重复 API”的证明**，也不是数学新颖性声明。名字不匹配不是判据；已经查看了最接近的实际 statements，并核对其参数/结论。

## 精确可复用原语

- [Analysis/Normed/Module/FiniteDimension.lean:264](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mathlib_upstream/Mathlib/Analysis/Normed/Module/FiniteDimension.lean:264) `ContinuousLinearMap.isOpen_injective`：有限维线性源上的注入算子集合开放；靶不需有限维或完备。这已承担本地数据版唯一的线性稳定性论证。更早的 `injective_iff_antilipschitz` 是它自己的现成证明基础，无需在本批重做。
- [Topology/MetricSpace/Thickening.lean:426](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mathlib_upstream/Mathlib/Topology/MetricSpace/Thickening.lean:426) `IsCompact.exists_cthickening_subset_open`：`IsCompact K`、`IsOpen O`、`K⊆O` 给正统一半径和闭厚化包含。本地取 `K=(f,A)''s`、`O={value≠0}∪{operator injective}` 已完全消费它。
- 同文件 [Topology/MetricSpace/Thickening.lean:439](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mathlib_upstream/Mathlib/Topology/MetricSpace/Thickening.lean:439) `exists_thickening_subset_open` 是开放厚化变体；[Topology/MetricSpace/Thickening.lean:695](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mathlib_upstream/Mathlib/Topology/MetricSpace/Thickening.lean:695) `IsCompact.exists_thickening_image_subset` 还给 source-neighborhood 与 image 厚化，不过需要 source 的 pseudo-emetric 结构及各点 `ContinuousAt`。它不直接替代本地 **任意拓扑 X + ContinuousOn s** 的较弱数据合同。
- [Analysis/Calculus/ContDiff/Defs.lean:1261](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mathlib_upstream/Mathlib/Analysis/Calculus/ContDiff/Defs.lean:1261) `contDiff_one_iff_fderiv`，以及 [Analysis/Calculus/ContDiff/Defs.lean:1271](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mathlib_upstream/Mathlib/Analysis/Calculus/ContDiff/Defs.lean:1271) `ContDiff.continuous_fderiv`：直接支撑 derivative corollary。局部开域版本在同文件 911、916，供将来弱化全局 C¹ 输入时复用，不是本批必须扩张的任务。
- [Analysis/Calculus/FDeriv/Prod.lean:138](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mathlib_upstream/Mathlib/Analysis/Calculus/FDeriv/Prod.lean:138) `hasFDerivAt_fst`，231 的 `hasFDerivAt_snd`；[Analysis/Calculus/FDeriv/Comp.lean:103](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mathlib_upstream/Mathlib/Analysis/Calculus/FDeriv/Comp.lean:103) `HasFDerivAt.comp`；[Analysis/Calculus/FDeriv/Add.lean:583](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mathlib_upstream/Mathlib/Analysis/Calculus/FDeriv/Add.lean:583) `HasFDerivAt.sub`：逐项给 coincidence derivative 的真实公式。
- [Topology/Algebra/Module/ContinuousLinearMap/Basic.lean:881](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mathlib_upstream/Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Basic.lean:881) `ContinuousLinearMap.sub_comp` 给 `(Dg-Df).comp fst`；同文件 874 的 `comp_sub` 是另一方向的线性分配律。
- [Analysis/Normed/Operator/Basic.lean:408](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mathlib_upstream/Mathlib/Analysis/Normed/Operator/Basic.lean:408) `ContinuousLinearMap.opNorm_comp_le` 配 [Analysis/Normed/Operator/Prod.lean:36](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/mathlib_upstream/Mathlib/Analysis/Normed/Operator/Prod.lean:36) `ContinuousLinearMap.norm_fst_le`，直接给 `‖(Dg-Df).comp fst‖ ≤ ‖Dg-Df‖`。这里必须用 `≤1`，不能无条件写 `‖fst‖=1`：零维源会使投影范数为0；同文件 151 的等式有额外 nontrivial 假设。

## 检索范围与模块建议

已检索 `Mathlib/Analysis/Calculus`、`Analysis/Normed/Operator`、`Analysis/Normed/Module` 及相关 `Topology/MetricSpace`、`Topology/UniformSpace/Compact` 的 statement 关键词，包括 injectivity/zero、compact/regular、coincidence、stability/perturbation、投影复合范数；并查看 `Geometry/Manifold/Immersion(.lean)/ImmersionDiff.lean` 的相关局部性质。后者不是这里任意点态 perturbation/compact-pair estimate 的直接替代。不是对整个 Mathlib 的语义穷举。

建议维持两层，提交前由上游维护者决定合并位置：

1. 不含导数的 compact `(f,A)` 数据 lemma 放在算子/有限维注入开放性附近；若不宜给现有 `FiniteDimension.lean` 加厚化依赖，可用一个小的新 normed-operator compact-stability 模块。不要为了此接口引入流形层。
2. 导数 corollary、coincidence estimate 与其 consumer 放在 `Analysis/Calculus/FDeriv` 层（例如候选新 `CompactStability.lean`），依赖现有 Comp/Add/Prod。基本范数 estimate 可酌情只保留为私有证明、改成更直接的 derivative 等式，或提交至相应 calculus product 模块；没有必要将所有应用包装各立为通用定理。

这四项候选的价值是**明确而可复用的接口、较弱的参数假设和经过 kernel 核验的组合证明**；不应宣传为新的数学结论。也不替代真正的全局交点捕获、混合三重点消除或 Whitney boundary 构造。
