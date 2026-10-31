# 后继收紧：SAME current G 的实际法向 push-off

此候选取代 LOCAL_PUSH_OFF_RAW.md 中绕经 Qself→Pcap 图卡的不必要首选路线。root 新发现的现有 FinitePlumbingRooms 已提供 SAME Pcap 图卡的整源闭 room 识别，因此第一版对象差异仍是事实，但可直接绕开，无须新选 chart。

## 真实供应者

`actual_finite_plumbing_rooms/source/FinitePlumbingRoomsTarget.lean`：

```lean
G.jets.rooms : FinitePlumbingRooms P
same_chart : ∀ i, (plumbing i).normalForm = P.normal_form i
same_radius : ∀ i, (plumbing i).radius = radius
preimage_exact : ∀ i,
 S ∩ cap ⁻¹' closedRoom P i radius =
 S ∩ (sourceClosedBall i.val.val.1 radius ∪
      sourceClosedBall i.val.val.2 radius)
left_source : sourceClosedBall x radius ⊆ P.source_left i
right_source : sourceClosedBall y radius ⊆ P.source_right i
```

`CompatiblePlumbingData` 本身已给 `left_matches` / `right_matches`（实际正半径全映射等式），`source_interior`（两真实闭源盘在 interior S），`delta_room`、`left_source_room` / `right_source_room`。P 自己的 `source_left_axis` / `source_right_axis` 给出原全源枝在同一 P chart 下的完整原参数公式。

## 第一可执行 raw：固定 G 的真实小非零推开与整源唯一交点

参数只取现有实际数据：

```lean
(cap : ℂ → X) (hd : ContMDiff IPlane JFour ∞ cap)
(S : Set ℂ) (P : IsolatedDoublePointPacket cap S)
(G : CompatiblePlumbingData cap S P)
```

不取成功相交/符号/零 integer 输入。输出两个真实统一半径 `s,ε>0`，满足 `s<G.delta`、`ε<G.rho`；同时用有限实际 branches 的 A/B operator norms 保证全部下述原参数落在实际开房间内。代表族空时也供应正半径。

对每个 i，设 `x=i.val.val.1`、`y=i.val.val.2`，`L=(G.jets.left i).change`、`R=(G.jets.right i).change`，**字面物理推开**：

```lean
leftPush (δ : ℂ) (u : ℂ) := G.H (x+u,δ)
rightPush (δ : ℂ) (v : ℂ) := G.H (y+v,δ)
```

在 `δ≠0`、`‖δ‖<ε` 时，输出原始源点而非自由整数：

```text
uL = -L.A δ            zL = y + L.B δ
uR = -R.A δ            zR = x + R.B δ
```

且 `uL,uR∈ball 0 s`，`L.B δ,R.B δ∈ball 0 G.delta`，`zL,zR∈interior S`。

精确原始整源公式：

```lean
∀ u∈closedBall (0:ℂ) s, ∀ z∈S,
  cap z = G.H (x+u,δ) ↔ u = -L.A δ ∧ z = y+L.B δ
∀ v∈closedBall (0:ℂ) s, ∀ z∈S,
  cap z = G.H (y+v,δ) ↔ v = -R.A δ ∧ z = x+R.B δ
```

因此 SAME S 的实际 incidence sets 字面为：

```text
{(z,u) | z∈S ∧ u∈closedBall 0 s ∧ cap z=leftPush δ u}
  = {(y+L.B δ, -L.A δ)}
{(z,v) | z∈S ∧ v∈closedBall 0 s ∧ cap z=rightPush δ v}
  = {(x+R.B δ, -R.A δ)}
```

两物理交点在 SAME P chart 下分别 `(0,L.B δ)`、`(R.B δ,0)`。B 是真实 CLE，δ≠0 使它们不同。全部不同 i 的物理交点由已有 rooms.room_pairwise 自动分离，不通过“不同中心所以不交”的错误推论。

精确证明 DAG：

1. 有限实际 i 的连续线性 A、B 在 0 的连续性/算子范数产生统一 ε，另选 s<min(G.delta,rooms.radius)/4；确保 `‖u+Aδ‖`、`‖Bδ‖` 都严格小于同一 room 半径，且潜在解 `-Aδ` 在 ball 0 s。保留所有原 half/rho/delta 边界。
2. `left_matches` 给实际 `H0(P.normal_form i)(u+Aδ,Bδ)`。完整闭 polydisk 的 chart target 与 rooms.preimage_exact 约束 ENTIRE S 的原像；P.source axis 方程排除同枝（Bδ≠0），解出另一枝唯一原参数。右侧相同并有真实 coordinate swap。
3. actual 原点相交方程由 `right_eq` / `left_eq` 与实际 inverse chart 得到，不将 singleton 当输入。
4. 导数与符号另取下一 packet，首 packet 可先作为已编译真实 geometry consumer 使用。

## 第二精确 raw：实际 native 商坐标与符号（不自由规定 ±）

此 packet 需额外保留当前原始已供 `hfree : G.jets.free.H=G.H`，用于把上述实际 H 的导数读入 SAME free frame；该等式已是当前 normalized 原始 ledger 字段，不是新的 Euler/零成功假设。

取当前 `Bc := ActualGFrameBoundaryObstruction.gFrameCoordinates cap hd P G`（S=disk 的实际消费者）。在左推实际交点 `cap zL=leftPush δ uL`，定义

```text
N_L,δ(v) = 当前 Bc 在源 zL 的实际法向商坐标
           [D(leftPush δ)(uL) v]
```

这里切向量必须经真实相交等式 tangentTransport，不更换目标点。由于在 SAME 实际右 room 中，G.right_matches 是 **整个开域映射等式**，而不是仅中心 jet：

```text
chartDerivative ∘ Dcap(zL)(v) = (0,v)
chartDerivative ∘ D(leftPush δ)(uL)(v) = (v,0)
chartDerivative ∘ freeDerivative_G(zL)(0,w) = (R.B w,R.A w)
```

所以真正待证的完整实际算子为：

```text
N_L,δ(v) = R.B.symm v
N_R,δ(v) = L.B.symm v
```

注意 **左推交到右枝，故读取 R.B 的逆**；不能把这一步写成 L.B 的逆而漏掉实际交点所在源。中心原始有序 self-pair 的对应读取为 read(at x,Dcap(y))=L.B.symm、read(at y,Dcap(x))=R.B.symm。

在 basis (1,I) 下取这两个真实向量的 2×2 determinant，得非零 native sign，inverse determinant 与原 B determinant 同号。然后直接消费已有：

```lean
ActualOrientedPlumbingSigns.actual_jet_sign_product P G.jets oX i
```

因此 L/R 同号。原始 oX 来自 `ActualOriginalIncomingOrientationAssembly.originalIncomingOrientationTarget_holds T hT w`，不加 orientability 输入。原始 canonical normalization 更已把 G' 的 L/R 变为同一原 G 左符号的 canonicalChange；原 `κ/sign` 枚举保持不变。两个实际贡献正是 `2 * (if sign k then -1 else 1)`。

这里只供应 SAME-G 局部真实交点和 native derivative sign。若要写成 ambient-oX intersection sign，必须另保留 freeDerivative 的 pullback orientation 与 oX 的实际常数 factor；不得从 oX 存在直接推断所选自由 frame 为正。现有 `FreePullbackOrientation` / `free_relative_det_pos` 提供这一真实 orientation 入口，而 native 商坐标版本可避免伪造“选定 frame 为正”。

## 当前原始实例化与真实剩余

当前 `NormalizedRealizedWithProtectedRoundMarkedWholeCut` 保留 SAME Pcap/Gcap、实际 G'、`G'.jets.free.H=G'.H`、两端 canonicalChange 和原 κ/sign，正好内部供给此 packet。没有 Qself 图卡对齐新假设，当前 cap、d0、g、U、Γ 均不变。

但这个推开用的是自由 G normal δ；其边界一般不是独立 Γ 的规定 push-off。不能据局部两交点就得 D.integer=0。完整规定相对 Euler 仍需 literal Xi/Γ 边界的实际全盘相对 push-off 与对角零点指数，将真实 prescribed winding、上述 off-diagonal finite signed count 和实际总交数联系起来，再证明所需总交数条件或受控改盘。root 的逐点 marker pullback 正在供应这条独立规定标记桥。

状态：这是准确可执行的后继候选原始 raw，尚无本目录新 Lean 数学源码/编译；root 可将 geometry 与 native-sign 两个有界 packet 分别冻结并派给空闲既有作者，不应把完整 Euler 当同一无界任务。
