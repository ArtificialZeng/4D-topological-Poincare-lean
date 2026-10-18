# 同时填充到实际有限清盘消费者：接口审计

本次仅全文源码及合同审读；没有新增 Lean 定理、没有重新编译，也不把既有对象当作本次独立 kernel 复核。日期：2026-10-17。以下行号对应文末源码指纹。

**结论：有限自交已经能供应清盘的有限异常集与异常集外整盘纤维唯一性，但“有限自交 + 有限 patch 横截”尚不足以直接调用实际 family 终端。** 缺的是同一个最终盘族同时满足普通交点、无三重点、全曲面覆盖与既定边界出口数据。清洁出口弧本身已经构造，不应再次作为待输入的几何见证。

## 1. 实际终端究竟消费什么

[ActualFamilyRegularHomotopy.lean:19](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/ActualFamilyRegularHomotopy.lean:19) 的 `exists_actual_family_regular_homotopy` 真正变形的是原曲面 `f : C(N, ℂ×ℂ)`，盘族 `δ` 在整个清盘阶段固定。它先调用 actual differential consumer，再把有限 regular chain 合成一个联合光滑、proper、紧支撑的 regular homotopy（该文件 46–56）。

| 必要数据 | 精确位置 | 当前填充/自位置结果能否直接供应 |
|---|---|---|
| 有限 `E i`、盘在其外光滑浸入、**对整个闭盘**纤维唯一 | [ActualFamilyRegularHomotopy.lean:21](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/ActualFamilyRegularHomotopy.lean:21)，21–24 | `ReusableFiniteWhitneySelfPosition` 在 `R=1` 时直接供应；全局光滑还强于所需的有限角点外光滑。 |
| 不同辅助盘间的 `hcross` 有限；出口不落其他完整闭盘像 | [ActualFamilyRegularHomotopy.lean:25](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/ActualFamilyRegularHomotopy.lean:25)，25–27 | 单盘 self-position 未供应。 |
| 对原曲面全部 `range f` 的有限 interior hits | [ActualFamilyRegularHomotopy.lean:33](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/ActualFamilyRegularHomotopy.lean:33) | 指定 `K×L_i` 上有限还不等于该结论。 |
| 每个 hit 不在 `E i`、`f` 在该目标点只有一个原像；盘/曲面切平面横截 | [ActualFamilyRegularHomotopy.lean:34](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/ActualFamilyRegularHomotopy.lean:34)，34–37 | 横截差分可给切平面横截，但不能单独给前两个普通性条件。 |
| `f` 与两张辅助盘无共同 interior hit | [ActualFamilyRegularHomotopy.lean:38](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/ActualFamilyRegularHomotopy.lean:38) | 不是二元横截的推论。 |
| 指定 `q i`、实际 lifted boundary curve `γ i`，其 smooth/immersion、exact germ、目标 fibre 唯一和切平面非包含 | [ActualFamilyRegularHomotopy.lean:39](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/ActualFamilyRegularHomotopy.lean:39)，26、39–44 | 这是原始边界几何；填充结果保留已有 germ，尚不构造这些输入。 |

`Position` 的完整字段是 smooth / immersion / proper / normal / finite_hits / interior / exit（[FiniteActualDiskClearing.lean:53](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/FiniteActualDiskClearing.lean:53)，53–61）；`FamilyPosition` 另加 `no_triples`（[FiniteFamilyDiskClearing.lean:77](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/FiniteFamilyDiskClearing.lean:77)）。这两个 predicate 没有藏最终 map 或 homotopy，但也尚未从一般初始 Whitney 填充导出。

## 2. 已经接通的部分，不要重复做

- [ReusableFiniteWhitneySelfPosition.lean:21](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/ReusableFiniteWhitneySelfPosition.lean:21) 的输出 29–39 包含同一个 `g` 的全闭盘浸入、全部 distinct self-pairs 横截、实际有限 `E⊆closedBall 0 R`，以及 `z∉E` 时对**任意**同闭盘 `w` 的 fibre 唯一。底层 `E` 真取自全部 coincident pairs 的第一投影，而非外加异常集（`research/mathlib_foundations/CompactSelfIntersections.lean:123–138`）。输入仍要求允许扰动区之外的 fully protected coincident pairs 已经横截（Reusable 源 25–27）；不能删掉该前提。
- 一旦选中的 `p,q∉E` 和有限障碍 preimage 已有，[PiecewiseCleanDiskExitArc.lean:29](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/manifold_arc_realization/PiecewiseCleanDiskExitArc.lean:29)，29–57 实际构造整弧 source strip、光滑 ambient arc、整闭盘中央 fibre 等式及原边界参数；并允许有限角点。[ProtectedUnitDiskClearing.lean:64](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/ProtectedUnitDiskClearing.lean:64)，64–72 将 `range f ∪ Q` 的有限命中集合与 `E` 合并后直接消费它。没有再要求 caller 提供一条 clean arc。
- `hcross` 一旦已有，有限其他盘障碍 preimage 由 [FiniteFamilyDiskClearing.lean:64](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/FiniteFamilyDiskClearing.lean:64)，64–73 导出；该集合的闭性由同源 47–50 导出。有限 family induction 已在 142–149、164–228 真实保持其他盘、所有 boundary fibres 和 source germs，不是独立逐盘清理后忽略相互影响。
- 实际 ordinary start chart 和 boundary exit chart 已分别由 [ActualEndpointClearing.lean:48](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/ActualEndpointClearing.lean:48)、[ActualEndpointClearing.lean:71](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/ActualEndpointClearing.lean:71) 构造。后一项用真实 `γ` 把 source real-axis 标记固定（[BoundaryEndpointSource.lean:103](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/ordinary_endpoint_source/BoundaryEndpointSource.lean:103)）；`hexitTrans` 配合共同边界 germ 才给出所需第二切向横截，见 [EndpointTangentRange.lean:97](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/ordinary_endpoint_source/EndpointTangentRange.lean:97)。因此不需要把 whole endpoint chart 当新假设，但仍须原几何 `γ/germ/ordinary fibre/noncontainment`。

## 3. 尚缺的最短 simultaneous consumer 合同

**A. 一次最终扰动，而非把两个存在定理顺次拼起来。** [ContinuousWhitneyFilling.lean:47](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/ContinuousWhitneyFilling.lean:47)，47–61 给一张最终盘对有限个固定 smooth Euclidean patches 的有限横截；[ReusableFiniteWhitneySelfPosition.lean:29](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/ReusableFiniteWhitneySelfPosition.lean:29) 再改盘时，虽给任意小 C⁰/C¹ 误差，却没有直接输出“先前所有 patch coincidence 仍横截”。反序亦然。应在真实紧 coincidence domain 上证明保留阈值，再把该阈值送给后一步；不能从“小”字自动继承。Reusable 源 39 的 compact support/germ 固定有利于边界保持，但不代替这个紧对空间稳定性证明。

**B. 从有限 patches 到原曲面的全部命中，含 protected/transition 区。** Continuous 源的 finite 集只约束 `p.1∈K, p.2∈L i`；其中 `K⊂U`，而 `U` 是允许扰动的开集（50–60）。其 transverse 输出对第二参数不限 `L i`，但仍只在第一参数 `K` 上；未覆盖 `ball 0 1\K`。实际消费者的 `interiorHits` 却是 `‖z‖<1 ∧ δ z∈range f`（[FiniteActualDiskClearing.lean:48](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/FiniteActualDiskClearing.lean:48)）。需由原 `hproper`、盘像紧性及小扰动的统一紧靶邻域，提取能覆盖**所有候选命中**的曲面源紧集和有限真实 source charts；globally smooth chart extensions 不能在其真实 chart 范围之外冒充原 `f`。已有 [WhitneyGeneralPosition.lean:54](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/WhitneyGeneralPosition.lean:54)，54–98 对全局 Euclidean **proper** `f` 解决 compactness/finite fibres；不能套到任意 `N` 的每个非 proper 局部 patch。剩余 collar/transition hits 必须由已知 boundary model 排除或纳入有限横截覆盖，不能遗漏。

**C. 二元横截不等于 ordinary/no-triple。** 即使每个 `difference δ_i patch` 在零点导数可逆，`f` 自双点仍可同时有两张各自横截的 sheet；辅助盘的自双点像也仍可落 `range f`。必须实际避免三种混合 coincidence：`δ_i(z)=δ_i(w)=f(x)`（`z≠w`）、`δ_i(z)=f(x)=f(y)`（`x≠y`）、以及 `δ_i(z)=δ_j(w)=f(x)`（`i≠j`）。第一项才使所有 hits 避开实际 self-exception `E_i`；第二项才给 `hordinary` 的 `f` fibre 唯一；第三项才给 `hnoTriples`。此外不同盘的二元 coincidence 需有限以给 `hcross`。这几项均不在当前两个输出中，不能用“有限多个坏点”代替“原命中点不坏”。

**D. 出口是原 boundary 数据，不由 Sard 产生。** 必须先从真正 Whitney boundary arcs 选择普通、非角点且不在其他盘像的 `q_i`，给 `γ_i` 的 actual lift 和 exact germ，并验证切平面非包含。后续只在紧 interior 支撑扰动才保住这些结论。特别是 Continuous 源 50–52 要求初盘在 `Nᶜ` 已光滑浸入，且 `N⊂U⊂closedBall`、`U` 开；它本身不是“任意有角 Whitney 边界自动具有光滑 collar”的证明。Finite clearing 接受有限角点，但将有角初始填充送入当前 **全局光滑** 填充定理，仍需真实 smoothing/reparametrization 或 piecewise 版本。

可执行的新 consumer 应以**原连续填充族、实际原曲面及已有 boundary germs/保护区几何**为输入，构造同一最终 `Δ_i,E_i`，完整导出上表每项后直接调用 `exists_actual_family_regular_homotopy`。不应把 `FamilyPosition`、`hordinary/hnoTriples` 或已达一般位置的最终盘族作为新输入来声称完成这一步。

### 本轮并行进度说明

报告落盘时 root 已告知：新的 Mathlib-only `CompactRegularStability.lean` 已有两项作者验证，正在编写的 `SimultaneousWhitneyPosition` 已接外部 compact `K×L` 稳定性；本审计不把这项正在接通的步骤重复算作原理缺失。仍须在最终同一个 `g` 上实际证明所有新命中均落该紧 `L`，并审查混合三重点和边界出口合同；不能仅由两份旧存在定理的类型完成该结论。本文件不审 root 尚未冻结的新 consumer。

## 4. “边界候选”还需要什么

清盘输出 `BoundaryAgreement` 的精确定义是全部 boundary target fibres 等价，加上原 `f` 在其 boundary preimage 上的 germs 固定（[FiniteFamilyDiskClearing.lean:30](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/FiniteFamilyDiskClearing.lean:30)，30–32）。这足以保留先前已构造的 marked local boundary 数据；**它不自动构造沿两整条 Whitney arcs 的联合 normal collar**。

[BoundaryWhitneyMove.lean:92](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/BoundaryWhitneyMove.lean:92)，92–107 仍消费真实 `Φ : C(U×ball(0,2η),M)`、zero-section 等式、整个 `U` 上 stationary-set iff、内区避 stationary set、原 moving source patch 的开放嵌入及全参数匹配。对应 [FiniteWhitneyCancellation.lean:18](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/FiniteWhitneyCancellation.lean:18)，18–33 的 `BoundaryData` 中 `interior` 是已清盘后应导出的几何条件，`collar/stationary/moving` 则尚须由原边界构造；terminal 44–51 另需不同 moving **source patches** 互不相交。有限自交与有限 patch 横截都不直接提供这些 boundary-normal 数据，也不证明任意环境中的初始 Whitney 圈可填充。

本次建议 root 的下一实际 consumer 优先关闭 **A+B+C** 并完整输出 actual family 入口；边界 `D` 与 whole normal collar 要作为真实几何构造义务明确保留，不能由新 structure 字段替代。

## 本次读取的源码指纹

```text
e634beb211cda65ca82ecca6941923ce7e400d487b901c66da36a442af7a3927  research/core_reembedding/ActualFamilyRegularHomotopy.lean
c2c8d577d8a493fc5ef297206b9ec1ef639501c806fe5edbe9b56daac69b5db1  research/core_reembedding/ActualFamilyEndpointClearing.lean
1760cc49d0005763eb4f5412e34a0bbde1c64859141e74f62989b799f7af0139  research/core_reembedding/FiniteActualDiskClearing.lean
0abec635152b46905c82fdfef27a6644fd210f9999a73598a04fad01e8c90a7d  research/core_reembedding/FiniteFamilyDiskClearing.lean
e9447dcdd8c6fdcab52416cd0033cda3cff978aef5a981583f993d3ba6b8dff9  research/core_reembedding/ProtectedUnitDiskClearing.lean
fc1ab3df99bb2b56ca9a7ae6f5c02940c44c10f7edb52c357538df0975e04f56  research/core_reembedding/ContinuousWhitneyFilling.lean
8a9f7b9aa7aeb458b5e12aeae10d8c7bf37d43d3d26be5807b7de8e5cde2b197  research/core_reembedding/ReusableFiniteWhitneySelfPosition.lean
58ce4aaee38866a7aca2b109ae6627dfe1f2311776fd51e52beb6d0093c55ce2  research/core_reembedding/BoundaryWhitneyMove.lean
eaf0a0b064e937dc6594424010fdeac94e8a88e5b3f14412f1188e650608044f  research/core_reembedding/FiniteWhitneyCancellation.lean
58729896714e477eb5915030424d151c121f63a774ba11fec629bd9114c4cae1  research/core_reembedding/WhitneyGeneralPosition.lean
16416d711f1f439b0e3fe5b01c52bb6adb07acfac7716a234c095490d4b78e8f  research/core_reembedding/WhitneyFinitePatchPosition.lean
8db65774f38dcbdcb5b184f7b8b9e43fc774ee9874f5d266ecafd6c4c10a0d27  research/manifold_arc_realization/PiecewiseCleanDiskExitArc.lean
0eafd45826cbf629f259226d6f6c52c793f6089be3ff04ba683c2bc99ea7aebc  research/ordinary_endpoint_source/BoundaryEndpointSource.lean
b073ba912eb273515a80e233aafbb2c8e1cb792ac4a7d900625f2ee66cf4bf49  research/ordinary_endpoint_source/EndpointTangentRange.lean
```
