# 最小真实几何叶与后续符号入口

状态：root 已独占 actual_self_plumbing_push_off 实写第一叶；本目录不写该 scope，不重复证明。以下是准确原始 consumer 和后继候选 raw 的源码依据，不是新编译结果。

## 1. 当前 CLOSED SELF 类型与第一叶（root 所有）

准确现有 scope：actual_original_interior_self_plumbing / actual_original_finite_self_plumbing。

`ActualOriginalInteriorSelfPlumbing.IsolatedSelfPlumbing f S x y q` 包含：

```lean
localData : IsolatedMixedPlumbing f f leftSource rightSource x y q
recognition : ClosedMixedPairRecognition localData
whole_source_decomposition : ∀ z∈S,
  f z∈localData.neighborhood → z∈leftSource∪rightSource
whole_source_preimage : S∩f ⁻¹' mixedCell localData =
  closedBall x localData.plumbing.radius ∪ closedBall y localData.plumbing.radius
```

`localData.left_entire_axis` / `right_entire_axis` 给出整个真实枝源在同一物理 chart 下分别为 `(z-x,0)` / `(0,z-y)`。`left_closed_in`/`right_closed_in` 确认整闭 polydisk 留在实际隔离邻域。不是只知道中心相交。

令 C=P.localData.plumbing.normalForm，r=P.localData.plumbing.radius，使用原 literal 定义：

```lean
H0 C := C.chart.symm
H1 C := fun p => C.chart.symm (p.2,p.1)
leftPush δ u := H0 C (u,δ)
rightPush δ v := H1 C (v,δ)
```

对 `δ ≠ 0`、`δ∈ball 0 r`，root 第一 raw 将证明：

```lean
∀ u∈closedBall (0:ℂ) r, ∀ z∈S,
  f z = leftPush δ u ↔ u=0 ∧ z=y+δ
∀ v∈closedBall (0:ℂ) r, ∀ z∈S,
  f z = rightPush δ v ↔ v=0 ∧ z=x+δ
```

因此真实有限源对集分别精确为 `{(y+δ,0)}` 与 `{(x+δ,0)}`，不是自由选择的整数计数；两物理交点在 C.chart 下为 `(0,δ)` 与 `(δ,0)`，δ≠0 保证不同。

证明只用既有全源识别和 chart 逆。前向：push 位于整闭胞腔→实际隔离邻域→整源只可能两枝→左/右 axis 方程→排除同枝并解出唯一另一枝点。反向：原 right_eq/left_eq 与 interchange。它是 root 当前新增实际交点定理，不是旧 supplier 的重包装；现有两个 SELF scope 中没有此非零 offset 交点 theorem。

## 2. 如何由当前原始 T/hT/w consumer 直接供给

当前完整 Ready 保留：

```lean
Q : FiniteMixedPlumbingFamily cap g disk (OriginalExpandedDisk T w : Set ℂ)
hFamily : FiniteSelfPlumbingFamily cap g disk
  (OriginalExpandedDisk T w : Set ℂ) Q
```

其 `hFamily.localData q` 的类型字面是：

```lean
IsolatedSelfPlumbing cap disk
  (hFamily.leftPoint q) (hFamily.rightPoint q) q.val
```

故对每个 `q : SelfCenters cap disk`，以相同 cap、同一旧 localData/半径/chart 套 root 第一叶即可。`finite_images`、`neighborhoods_disjoint`、`cells_disjoint`、`source_unions_disjoint`、`compact_support` 已存在；空 double-image 族允许。可用有限性取统一严格小 δ，但不能额外重选与旧族无关的 chart/源枝。

**一个真正对象差异：** `actual_original_same_cap_compatible_realization/source/OriginalSameCapCompatibleCore.lean:31` 另调用 `finite_isolated_double_point_packet` 构造 `Pcap`；它没有宣告 `Pcap.normal_form i` 与上面的 `hFamily.localData q` chart 相同。因此从 Qself chart 的坐标 +1 到当前 G' 的模型 Bool sign，需要真正的符号不变性/实际 quotient 坐标桥，不能把两个 chart 当定义相等。

原始物理中心对应可由 `Pcap.image_injective` / `image_range` 与 `hFamily.all_preimages` 构造：同一 double image 的两对原始源点只可能一致或交换。由 `mate_swap` 和两源不相等消除其他情形。该对应保留当前 sign=decide(normalDet(Gcap.jets.left(κ.symm k)).change<0) 的原枚举；不能重选 favorable sign。

## 3. 可实际开工的后继：原生导数横截与符号保持

此节是 root 选择后可冻结的候选，不是已经证成。

对同一 P、C、δ，令 pδ=leftPush δ，bδ=y+δ。在实际相交点：

```text
D(C.chart) ∘ Df(bδ)          = (v ↦ (0,v))
D(C.chart) ∘ Dpδ(0)         = (v ↦ (v,0))
```

原始 source 平移无额外 Jacobian。它们由 `normalForm.right_axis` 在真实开源邻域及 chart∘chart.symm 的实际开域恒等推出。δ 严格在 ball 中是导数所需；不能只在闭胞腔边界上直接微分一个 setwise 等式。两轴互补，经 chart 原生导数 CLE 运输后，利用已供 `ActualOriginalIsolatedMixedPlumbing.nativeComplementaryDifferenceTarget_holds` 得真实 `Surjective(nativeDifference f pδ bδ 0 (f bδ) rfl hpδ)`。右 push 对称。

### 3a. 不能自由指定的 native sign

使用当前保留的 G'，不是重新选一个 favorable frame：

```lean
Bc := ActualGFrameBoundaryObstruction.gFrameCoordinates cap hcap Pcap G'
```

对真实相等 `h : cap bδ = pδ 0`，定义商坐标读取：

```text
Nδ(v) = (diskTrivialization Bc
  ⟨⟨bδ,hbδ⟩,
   quotient.mk (tangentTransport h.symm (mfderiv IPlane JFour pδ 0 v))⟩).2
Dδ = (Nδ 1).re*(Nδ I).im - (Nδ 1).im*(Nδ I).re
signδ = (SignType.sign Dδ : ℤ)
```

这里 h 的运输方向在最终 Lean raw 中必须按 `pδ 0=cap bδ` 实际等式定型；不得把它当额外几何前提。`Nδ` 来自真实 cap 法向商与实际推开盘导数，Dδ 不是选出的整数。

真正后继 raw：对同一 P 与任意 `δ∈ball 0 r`（允许 δ=0 供比较），实际 Dδ≠0，且 `SignType.sign Dδ=SignType.sign D0`。δ=0 只用于导数符号比较，不主张当时整盘交集 singleton。理由是实际两轴导数全程互补、G' 的整个盘法向坐标连续，ball 连通；对右 push 同样处理。此叶不需要预设成功符号、不需要 D.integer=0，也不声称整个 cap 有一个共同不交 push-off。

### 3b. 和当前 G 模型标签连接的精确线性叶

对 SAME `Pcap.normal_form i`，i=(x,y)，实际 global frame 的完整导数已有：

```lean
ActualGlobalPlumbingCompatibility.both_actual_chart_jets Pcap G'.jets i
```

在其原始左 chart 中是实际三角 `Λ_left(u,w)=(u+A_left w,B_left w)`。故把另一源枝实际切向量读入当前 G' 法向商，应证明字面公式：

```text
read_G'(at x, Dcap(y) v) = B_left.symm v
read_G'(at y, Dcap(x) v) = B_right.symm v
```

这来自真实 quotient 投影消去切向量，不是把法向基任意规定为 B。取 (1,I) determinant 后，inverse determinant 与原 B determinant 同号，从而 native sign=if normalDet(change)<0 then -1 else 1。

当前原始方向已实际供应：

```lean
ActualOriginalIncomingOrientationAssembly.originalIncomingOrientationTarget_holds T hT w
ActualOrientedPlumbingSigns.actual_jet_sign_product Pcap G'.jets oX i
```

后者在原 disk 连通条件下给 `0 < normalDet left * normalDet right`，已真证；不能重复实现。当前 canonical Ready 更已保留两边 change 都等于原 G 左标签决定的相同 canonicalChange。于是经过真实枚举/源交换桥后，左右两个 offset push 贡献相同模型符号，总贡献为 `2*sum actualModelSigns`。

## 4. 完整相对 Euler 仍然缺什么（不扩大本轮）

局部每 kink 的两个真实交点不是整个 cap 的规定 Γ push-off。后续必须真正构造 SAME cap 的联合 smooth Q(t,z)，在 marked annulus 上满足 literal `Q(t,z)=Dov.coordinates(z,t*δ)` 并 `push(t,z)=G'.H(Q(t,z))`；由 Dov.physical 才得到真实 `push=Gamma(z,t*δ)`。Xi 允许 base drift，不能假装 `(z,δ*reading z)` 已是同一 Γ。

内部 Q 可有零，不允许把当前 reading 的非零延拓作为输入。还要真实相对一般位置、全盘有限 incidence set、边界避交、对角 section zeros 的局部指数和 off-diagonal 上述 kink 贡献。固定实际集合应是 `{p : ℂ×ℂ | p.1∈disk ∧ p.2∈disk ∧ cap p.1=push(1,p.2)}`；对该集合求实际 derivative-determined sign 的有限和。

目标关系应先按实际 winding/normal orientation 约定核对正负，再冻结为 `actualPushCount = prescribedRelativeEuler + orderedSelfCount` 的精确式。没有证明 actualPushCount=0 时，不能导出 prescribedRelativeEuler=correction(sign)，更不能导出它为 0。`∀β,∃capβ` 的原始 immersed-cap producer 不是 jointly chosen disjoint cap family，不能据此宣布 pushCount=0。

若改用旧 lens 改盘：旧 ZeroLedger/GlobalPlumbing 已经重建其自身许多字段，但还必须合法地重建当前原始 consumer 的同一 cap/d0 相对 homotopy、g witness、混合/自交与三重点、原 prescribed Γ、P/G/U 全 ledger/callback；不能把旧 lens Z.beta 重命名为当前 cap。

这份分解把第一新增活动限制为真实局部 push-off（root 正在证明），然后才是 native sign persistence / 枚举桥，最后才是全局相对 Euler。无新数学公理或零成功输入。
