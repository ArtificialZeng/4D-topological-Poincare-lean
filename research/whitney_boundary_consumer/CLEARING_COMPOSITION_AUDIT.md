# 清盘 → 原半盘 BoundaryData：R1 串联审计

2026-10-17，只读源码审查；本报告没有新增 Lean 证明、启动编译或修改其他文件。为避免同名混淆，下文 `f₀` 是清盘前 stationary surface，`f₁` 是清盘后 stationary surface，`h` 是随后做 weak Whitney move 的 moving surface。原消费者把它们分别记作 `f` 与 `g`。

## 判决

Claude005 的 R1 方向可行，但“只差边界数据转移，`hclean` 就是清盘结论的半盘对应物”需要加上一项尚未证明的参数/图像兼容桥。已有 `BoundaryAgreement` 足以恢复全局 stationary boundary fibers，并可真实缩小旧光滑 chart；proper/closed 也已有最终输出，不是另一项未实现的几何义务。**当前不能直接把单位盘清盘终端套到原半盘消费者。**

## 已有输出到底足够做什么

1. [BoundaryAgreement](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/FiniteFamilyDiskClearing.lean:30) 的第一项是对所有源点、所有 `y∈boundaries δ` 的 `f₁ x=y ↔ f₀ x=y`，第二项是在每个旧边界原像点的完整 source germ `f₁ =ᶠ[𝓝 x] f₀`。它强于在某个 `P` 上的逐点固定，也强于单个出口处相等。最终结果真实保留该谓词；见 [actual-family 终端输出](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/ActualFamilyRegularHomotopy.lean:46)。因此不用把 `P` 放大为开边界领圈，原 `hP` 仅允许 `f₀(P)` 位于边界图像。

2. 如果实际证明 `σ '' halfBoundary ⊆ boundaries δ`，则旧 `hafull` 对 `f₁` 成立：把 `f₁ x=σ(circle t)` 用第一项还原为 `f₀ x=σ(circle t)`，再用旧的完整纤维条件。`hdiam` 同样传递：实轴 `t∈(-1,1)` 属于 `halfBoundary`，边界纤维 iff 排除任何新的 stationary preimage。**若没有该边界图像包含，BoundaryAgreement 对这个 `σ` 没有任何保证。**

3. `haformula` 要求整个 chart target 上相等，不是仅两弧上相等，所以旧 `a` 不应原封不动重用。令 `U = interior {x | f₁ x=f₀ x}`。BoundaryAgreement 的 germ 项保证所有旧 stationary 边界原像都在 `U`；取 `a' = restrictSourceOpen a U`，则它保留两张坐标函数、整个 `[-1,1]` 中心参数，同时得到全新 target 上的 `T u=f₁(a'.symm u)`。实际限制 API 是 [restrictSourceOpen](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/clean_arc_realization/ActualArcRelativeDiskMove.lean:23)，source=`a.source∩U`、target=`a.target∩a.symm⁻¹U`；两方向函数原样保留。已有逐点 [StartData.transfer / ExitData.transfer](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/FiniteActualDiskClearing.lean:116) 展示同一证明模式，但不能把单点 transfer 当作整弧结论。

4. `IsProperMap f₁` 已随清盘输出保留。非空家族可取任意 `(hg.position i).proper`，定义见 [Position.proper](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/FiniteActualDiskClearing.lean:53)；不想增加 `[Nonempty ι]` 时，直接拆最终 [Step](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/SmoothRegularConcatenation.lean:21)：它含 `∀t,IsProperMap(G t)` 和 `G 1=f₁`，包括零步情况。原生 [IsProperMap.isClosedMap](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib/Mathlib/Topology/Maps/Proper/Basic.lean:92) 随即给 `IsClosedMap f₁`。另有已实现的 [proper_of_fixed_off_compact](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/TransportedMarkedCasson.lean:73)，但这里不必重做其证明。因此 consultation005:83–84 的提醒应改为“显式提取已有 proper 输出”，不是再证明一次稳定性。

## 真正尚未接上的部分：单位盘、原半盘与有限角点

[清盘入口](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/ActualFamilyRegularHomotopy.lean:21) 使用 `δ i : ℂ→ℂ²`，在 `closedBall 0 1` 连续、在有限 `E i` 的补集上全阶光滑，且对闭盘内非异常参数要求实际导数单射及完整闭盘纤维唯一；另有有限、普通、横截内部交点和选定普通边界出口等条件。它输出的是 `Disjoint (range f₁) (δ i '' ball 0 1)`。

[半盘消费者](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/whitney_boundary_consumer/ActualHalfDiskBoundaryData.lean:48) 使用原连续 `d : C(ℂ,ℂ²)`，只在指定开 `J⊇Γ` 上与光滑 `σ` 相等；内部允许奇异。它需要的是对 **原** `d` 的 `H°={z | ‖z‖<1 ∧ 0<Im z}` 整体干净。两者既不定义相等，也没有现成图像关系。仅“`closedBall≃H`”的拓扑同胚不提供导数、例外集、出口圆周 germ、内部/边界完整图像运输。

角点本身不是原则性反例：清盘入口已经允许有限 `E`，可以把对应两个角点的单位圆周参数列为异常。但仍须真正构造并验证在其余参数开邻域上光滑、非退化、两完整边界弧相符的源转换，且选定出口避开 `E`；不能声称存在一个在角点也可逆微分的平面 diffeomorphism 把光滑圆周直接变成折角。`boundaryCurve q u=q*exp(iu)` 是现成的真实圆周参数，见 [boundaryCurve](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/CleanDiskExitArc.lean:15)；它并没有给半盘相对重参数化。

此外，从任意连续 `d` 并不能只靠重新标记得到清盘入口的浸入、有限自交和普通横截交点条件。若下一串联定理接在一般位置生产器之后，这些必须由那个生产器实际供给，不能从 BoundaryData 总装的较弱输入自动推断。此处仅审查所点名的欧氏环境、源模型 `𝓘(ℝ,ℂ)` 清盘终端，不把半盘消费者允许一般 `I` 误读为清盘端已有任意带边界源入口。

## 下一条串联 theorem 的最小精确合同（建议，未证明）

保留 `exists_actual_family_regular_homotopy` 的全部原始几何输入，并保留旧 `f₀` 上半盘消费者的 raw boundary-band/moving-source 数据；**去掉后者的 `hclean` 输入**。只需再给实际原参数之间的以下两项兼容事实：

```
σ '' halfBoundary ⊆ boundaries δ

d '' {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im} ⊆
  ⋃ i, δ i '' ball (0 : ℂ) 1
```

它们是对原填充/清盘参数的具体几何表示条件，不是新曲面的干净性或希望得到的边界数据；若由一份完整 marked half-disk/unit-disk 源转换来实现，应实际证明这些包含及清盘入口的有限角点光滑性。**目前未见该源转换证明，不能称这两项已由现有数据导出。** 两个包含已足够串联，不必为这一步额外证明 Base η 的全部外延部分也来自单位盘：外延区由已证固定 `B⊆J` 和 `d=σ` 处理。

建议输出同一个清盘后 `f₁`、原清盘 regular Step/BoundaryAgreement，以及
`D : BoundaryData (range f₁) h`、`D.disk z=d z.val` 和原 weak-move 终端。证明顺序是：调用实际清盘 → 从 Step 提取 proper/closed → 上述整弧限制恢复 `haformula/hafull` 并转移 `hdiam` → 用第二个包含和全部 `hclear i` 导出原半盘 `hclean` → 调用已编译的半盘总装。不得重新输入 `IsClosedMap f₁`、清盘后 `hafull/hdiam/hclean`，也不得把未证明的半盘清盘定理当作调用。

更新观察（读取 final 后）：root 的 [ClearedBoundaryTransfer.lean](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/whitney_boundary_consumer/ClearedBoundaryTransfer.lean:23) 已是128行、两项公开定理的最终源，SHA `190d76bbc85544030aeb37af5eb26d9a98af86cd0dd086094a6fe4a162d6225c`。已亲读同目录 `clearing-transfer-evidence/verification.json` 的作者 fresh PASS：整源零诊断、all2 仅标准三公理。第一项 `exists_stationary_chart_of_boundary_agreement` 正式实现整弧 chart 限制；第二项 [exists_boundaryData_and_move_of_family_clearing](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/whitney_boundary_consumer/ClearedBoundaryTransfer.lean:65) 同时提取 `(hk.position i₀).proper.isClosedMap`、转移 `hdiam`，用实际 `hclear` 与显式 `hinteriorImage` 推出半盘 `hclean`，并真正消费总装。因而旧编译日志的 coercion 错误及“未处理 hdiam/proper”均已过时；不作为剩余缺口。**仍然显式的正是原参数桥** `hboundaryImage` 和 `hinteriorImage`（指定同一 `i₀`），并未从原半盘构造出来。本报告只是读源码和作者证据，没有重跑或把正在进行的独审当作已结束。

R2 的 weak move 新自交精确记录仍是另一个输出义务；本串联只使用 [BoundaryData.exists_move](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/FiniteWhitneyCancellation.lean:35) 的原连续终端，不声称由此得到 regular/Casson-pair 分类。

## 读取快照

仅记录本次审读的文件 SHA-256；这些不是新的 kernel/public-axiom 门禁。transfer 文件在下表按更新后的 final 版本记录。

- `research/claude_guidance/consultation-005.md`: `daa87285fd03d962164c130b2ed48fc0e566e080b451040d1c0ed91c67a462d8`.
- `research/core_reembedding/ActualFamilyRegularHomotopy.lean`: `e634beb211cda65ca82ecca6941923ce7e400d487b901c66da36a442af7a3927`.
- `research/core_reembedding/FiniteFamilyDiskClearing.lean`: `0abec635152b46905c82fdfef27a6644fd210f9999a73598a04fad01e8c90a7d`.
- `research/core_reembedding/FiniteActualDiskClearing.lean`: `1760cc49d0005763eb4f5412e34a0bbde1c64859141e74f62989b799f7af0139`.
- `research/core_reembedding/SmoothRegularConcatenation.lean`: `91bbefd8d7ad0d9856243d10dd35dd0a96614705a1bff7099d2f41836f3c7b09`.
- `research/whitney_boundary_consumer/ActualHalfDiskBoundaryData.lean`: `b70dea93c786bffb91a33558e6b5097e3cc507350143046da3cbf532fec3325a`.
- `research/whitney_boundary_consumer/ClearedBoundaryTransfer.lean`: `190d76bbc85544030aeb37af5eb26d9a98af86cd0dd086094a6fe4a162d6225c`.
- `research/clean_arc_realization/ActualArcRelativeDiskMove.lean`: `b213544bd36a907a165fc61c5019c79c2a8dc186eab3702925e4520eded9a075`.
