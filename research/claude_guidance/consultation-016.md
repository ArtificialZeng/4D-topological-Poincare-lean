# Consultation 016 — 有限紧集变形的含义，以及它通向 Theorem C 时缺的映射构造子

2026-10-18。Opus 5.5，最高思考，fast 关闭，使用现有 Pro 额度。只写本文件，没有改 GPT 文件，没有编译，不给百分比。路线由主控决定。015 的反审意见我已接受，本文不再重提：闭环带 freeSize ≥ 1 是有意设计；K ⊆ U 不需要；整核子午线已有现成结果。

标记：[源] = 我读过的签名或原文；[推] = 我的推断；[未核] = 我没有核实。

## 实际读过的内容

- `edwards_kirby_finite_deformation/FiniteCompactDeformation.lean` 全部 181 行。sha256 为 b0d49df6…，与请求中给出的值一致。
- `edwards_kirby_finite_composition/LocalDeformationComposition.lean`：
  - 第 21–29 行，结构 `LocalDeformation`；
  - 第 94–163 行，`trans`、`trans_value`、`trans_preserves_relation`、`Controlled`、`controlled_trans`。
- `edwards_kirby_finite_gluing/actual_assembly/UniformHandleLocalOperator.lean`，第 1–75 行。
- `edwards_kirby_uniform_handle_step/` 下：
  - `ProtectedUniformHandleStep.lean`，全部 84 行；
  - `ActualUniformHandleStep.lean`，主定理及其证明开头；
  - `UniformHandleAddition.lean`，全部 107 行；
  - `UniformRawEntry.lean:13–19`。
- `proper_flow_review/resume-003/CONSUMER_CONTRACT.md` 全文，含已编译的 `CubicalIndexOneHandleInput` 与 `TheoremCOpenEuclideanInput`。
- `consultation-015-independent-review.md`。
- Lashof 原文 pp.319–321（013 已核的 OCR）。

未读：
- `AmbientCellSelection`、`OrderedCellProtection`、`PhysicalProtectedChart` 的证明体；
- `LashofHandleContract.lean` 的正文（只读了 CONSUMER_CONTRACT 中逐字抄录的两个定义）；
- `lashof_handle_contract_independent/REPORT.md`。

## 1. 有限归纳的精确含义：未发现缺陷

**[源] 终端定理** `exists_finite_compact_deformation`（:124–135）。
- 输入：finrank E = 4；开集 U、V；集合 C、D；C 紧且 C ⊆ U；D 闭且 D ⊆ V；包含 inclusion 的开集 Q。
- 输出：
  - 紧集 T ⊆ U。由 `exists_compact_between` 得到，另有 C ⊆ int T。
  - 开集 Vplus，满足 C ⊆ Vplus 且 D∩U ⊆ Vplus。
  - 变形 F：`LocalDeformation (originalMapForget U V) (originalMapForget U Vplus) incl incl`，满足 `Controlled (uniformHandleControl Q) (protectedValues {x | x ∈ D ∨ x ∉ T})`。

**[推] 与 E–K p.71 主陈述（D=V=∅ 之前的那个版本）逐项对照：**

| E–K 的要求 | 本定理中的对应 |
|---|---|
| 输入在 I(U, U∩V; M) 中 | `OriginalEmbeddings U V`（UniformRawEntry:13–15：单射，且在 V∩U 上固定） |
| 全程在 I(U, U∩D; M) 中 | 由 protectedValues（在 D∩U 上等于原 h）和 D ⊆ V（原 h 在该处为恒等）合并得到 |
| 终点在 I(U, U∩(C∪D); M) 中 | 终点在开集 Vplus ⊇ C ∪ (D∩U) 上固定，比原文要求更强，直接给出邻域 |
| modulo 紧邻域的补集 | T 紧，C ⊆ int T，并有 protectedValues `x ∉ T` |
| φ(η,t) = η | 结构字段 `stationary` |

此外，每个时刻都单射且留在 Q 中。这里 U 是 ℝ⁴ 中的开集，没有边界，只涉及 Case 1。

**[源] 归纳本身** `exists_ordered_cell_operator`（:43–118），我逐条核对了以下几点：
- **归纳不变量与基步。** 不变量是“保护载体 ∩ U ⊆ 当前 V”（hfixed，:56）。基步来自 `protectedCarrier_zero_subset … hDV … hLV`（:160–161），对应 E–K (1)：L ⊂ int V_i。
- **附着迹整体被固定。** `hBV : lowerTrace R s ⊆ V`（:73–79）由两件事推出：
  - `proper_faces_previous`，即按 card 单调排序后，各真面都先处理过；
  - 胞位于 W ⊆ U 内。
  这对应 E–K 的“按指数递增”。
- **单个物理卡。** `exists_physical_protected_chart`（:80–83）输出：
  - hcW：卡像在 W 内；
  - hattach；
  - hboundary：保护载体的原像落在 sourceBoundary 上；
  - hannulus：保护载体与闭环带不交；
  - hcore：胞落在 freeSize ≤ ½ 的区域内，严格小于 1，因此有余量。
  这些都由真实几何构造得到，没有作为输入。
- **新固定集。** 局部算子给出 Vplus ⊇ Ps ∪ As，其中 Ps 是先前胞加 D 的整个保护载体，As 是新胞（:101–107）。因此 Vplus ⊇ protectedCarrier(i+1)∩U。
- **“T 之外不动”。** 由 hout 与卡像 ⊆ W ⊆ T 推出（:113–118）。
- **最终覆盖。** `final_protectedCarrier_covers` 给出 C ⊆ Vplus（:177）。

在读过的范围内，我**没有发现**以下任何问题：
- 缺失的原始假设；
- 循环前提——终端里没有卡、柄或期望变形作为输入；
- 附着迹或先前胞保护的不匹配；
- 终点固定区域不是开集。

本节结论建立在上游三个产生器（选胞、排序、物理卡）的签名之上，我没有读它们的证明体。

## 2. 通向 Euclidean Theorem C 所缺的最小映射构造子（本轮重点）

### 2.1 消费者需要什么 [源]

`TheoremCOpenEuclideanInput`（CONSUMER_CONTRACT 末尾，已编译）的结论要求四件事：
- 一个**全空间**同胚 G : ((Cube k × I) × Ω) ≃ₜ 自身，并且保持参数；
- 在 (0,0) 处归一；
- **同一个**紧集 K 之外不动；
- 在**同一个**开集 V ⊇ C 上，对所有参数都等于 h。

按 Lashof 的证明，它取道两步：
- p.319 的 Proposition：一个连续的局部截面 ψ : S → H(M)，满足 ψ(ι)=1，ψ(h)|C = h|C，且 ψ(h) 在一个公共紧集之外为 id。ψ 由 E–K 形变在 t=1 时的终点 φ(h,1) 定义，取 ψ(h) := h∘φ(h,1)⁻¹。
- pp.320–321：对 k 归纳，过程中只调用 ψ。

### 2.2 当前终端缺什么 [源]

- `LocalDeformation` 只有六个字段：domain、base_mem、endpoint、endpoint_base、homotopy、stationary（:21–29）。它不携带源重参数化，也不携带像集信息。
- `trans`（:94–112）与 `controlled_trans` 只能传递一个关于取值的谓词，以及一个**可传递**的值关系。
- 局部实现确实是“原 h 预复合源同胚”：
  - `UniformHandleAddition` 的证明内部有 `let G := h.comp ⟨fun q => (q.1.1, R q.1 q.2), …⟩`（:62–64）。其中 R : P×I → X ≃ₜ X，正逆双向联合连续，R(p,0)=refl，在把手内部之外为 id，在 D 上为 id，而且在 inclusion 处恒为 refl（:24–42）。
  - 但 **G = h∘R 这一等式没有作为结论导出**。
  - `ActualUniformHandleStep` 用 `obtain ⟨R,G,_,_,_,_,_,_,…⟩` 把 R 直接丢弃（:48；此后 R 在该文件中再未出现）。
- 因此，终端的 endpoint e₁(h) 只知道三件事：单射、在 Vplus∩U 上固定、在 T 外等于 h。
- [推] 仅凭单射，**推不出** e₁(h)(U) = h(U)，也推不出 e₁ 映到 U 上（这与主控的提醒一致）。
- 而 ψ(h) := h∘e₁(h)⁻¹ 必须在 h(U) 上处处有定义，并且是 Ω 的双射。少了像集信息，这一步无法进行。

### 2.3 最小构造子：带源同胚的局部变形 [推]

只需在 `LocalDeformation` 上增加以下数据（可以做成一个包装结构，不改动已验收的结构）：

- `source : domain × I → (U ≃ₜ U)`；
- (q,x) ↦ source q x 与 (q,x) ↦ (source q)⁻¹ x 都联合连续；
- `source (p,0) = refl`，`source (base,t) = refl`；
- `homotopy (t,p) = p.val.val ∘ source (p,t)`；
- 存在一个固定紧集 K_R ⊆ int T，source 在 K_R 之外为 id。

**合成公式（方向已核对）。** 记 p′ = firstParameter p，q = F.endpoint p′。
- t ≤ ½ 时：source_{F∗G}(p,t) = source_F(p′, 2t)。
- t ≥ ½ 时：source_{F∗G}(p,t) = source_F(p′,1) ∘ source_G(q, 2t−1)。在 Lean 的约定下写作 `(source_G (q,2t−1)).trans (source_F (p′,1))`。
- 验证：此时 (F∗G).homotopy(t,p) = q∘source_G = p∘source_F(p′,1)∘source_G。在 t=½ 处，source_G(q,0)=refl，两段相接。
- 支撑仍在 K_R 的并集中，基点处仍为 refl。

**上游需要的改动。**
- 只需把 `UniformHandleAddition` 的结论补上 `∀p t x, G((p,t),x) = h(p, R(p,t) x)`。这条等式按定义 rfl 成立。
- 然后让 R 沿 Actual → Protected → LocalOperator → FiniteCompactDeformation 一路导出。
- 已有的 `controlled_trans` 不受影响。

**终点与逆的正确方向。** 记 R₁ := source(h,1)，终点 e₁(h) = h∘R₁。
- ψ(h)(y) := h(R₁⁻¹(h⁻¹ y))，当 y ∈ h(U)。
- ψ(h)(y) := y，当 y ∉ h(K_R)。
- ψ(h)⁻¹(y) = h(R₁(h⁻¹ y))。

这个 ψ 满足三点：
- **ψ(h)⁻¹∘h = e₁(h)。** 这与 E–K 的 ψ₁(h,1) = g⁻¹h 一致。
- **在开集 Vplus∩U ⊇ C 上 ψ(h) = h。** 因为 e₁(h)(x) = x，所以 h(R₁ x) = x，从而 ψ(h)(x) = h(x)。这直接给出 Lashof p.319 Corollary 所要的邻域一致。
- **ψ(ι) = id。** 因为 R(ι,·) = refl。

**必需的紧开收缩。**
- 取紧集 K_Ω ⊆ Ω，使 T ⊆ int K_Ω。
- 令 S := F.domain ∩ {h | MapsTo h T (int K_Ω)}。它在紧开拓扑下是开集，且包含 ι。
- 于是对一切 h ∈ S，ψ(h) 在 K_Ω 之外为 id。这正是契约要求的**公共**紧支撑。

**连续性所需的两件现成工具。**
- 对紧集 T 上的族 (h,x) ↦ h x 取逆，用已验收的 `CompactEmbeddingFamily.inverse`。
- 参数版区域不变性，证明 {(h,y) | y ∈ h(int T)} 是开集，用 `Microbundle/ParametricOpenEmbedding.lean`（契约中已引用）。
- 有了这两件，就可以把开集 h(int T) 与 E∖h(K_R) 粘合起来。
- 用这种做法，只需要逆**原始** h 一个族；R₁ 的逆已经由 source 给出。

**较弱的替代方案。** 不追踪 R，只在 Controlled 的关系里加入“值域相等”。这个关系可传递，`controlled_trans` 可以直接沿用。
- 由 range(e₁(h)) = range(h)，加上 e₁ = h 在 T 外，可以推出 e₁(h)(T) = h(T)。
- 这时 ψ(h) = h∘e₁(h)⁻¹ 也能成立。
- 代价是要逆**两个**族：e₁(h) 和 h。
- 上游改动更小，下游工作更多。两条都可行，由主控取舍。

### 2.4 这一步不覆盖的范围

这只是 p.319 Proposition 的 Euclidean 版本。之后仍有：
- pp.320–321 对 k 的归纳；
- 按切片的归一化；
- 有限细分。

这些才最终给出 `TheoremCOpenEuclideanInput`。

应用时取 D=∅、V=⊥。此时 `OriginalEmbeddings U ⊥` 就是全部单射连续映射，而 U 是 ℝ⁴ 中的开集，由区域不变性它们都是嵌入。

## 3. 三个当前产生器是否连到已记录的消费者

- **S2。** 链条为：有限紧集变形 →（2.3 的源同胚追踪）→ p.319 ψ → `TheoremCOpenEuclideanInput` → `CubicalIndexOneHandleInput`。契约对两者都写明尚未证明，也写明 C 推出 B 尚需 GAP-KAN 与 pp.313–317 的构造。连接已经记录，2.3 是其中第一个缺口。
- **Casson。** 同时的环境带、足和生成元比较，对应 013/014 DECISION 中的 A_b，其消费者是 `adjunctionHomeomorph` / `filledToReference`。这次请求只在叙述层面给出了状态，我没有读到断开的签名。
- **proper。** comparison suspension 之后是 J.prodR 的流与端点同胚，再到临界层穿越、slab 乘积，最后是 `product`。我同样没有读到断开的签名。
- 我**没有**读这两项的新源码，因此只能说：在已读的材料中，没有可以引用的断开证据。

## 待主控复核的推断

- 2.3 的合成方向公式，以及 t=½ 处的衔接；
- ψ 及其逆的方向；
- S 的收缩条件；
- “R 追踪逆一个族、值域方案逆两个族”这一比较。
