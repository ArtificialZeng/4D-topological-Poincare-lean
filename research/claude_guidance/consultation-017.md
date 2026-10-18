# Consultation 017 — 立方体归纳 Theorem C 与 C → 相对柄提升的精确缺口

2026-10-18。Opus 5.5，最高思考，fast 关闭，使用现有 Pro 额度。

- 只写本文件。没有改 GPT 文件，没有编译，没有新建分支。
- 不给百分比；路线由主控决定。
- 016 的反审意见我已全部接受：D/Vplus 的措辞只指 D∩U；R 的构造已由主控以“像不变 + 源重参数化”完成。本文不再重提。
- 标记：[源] = 读过的原文或签名；[推] = 推断；[风险] = 可能的问题，但不是反例。

## 实际读过的内容

**根证明 270 行（逐行读）：** `lashof_cube_extension/` 下五个文件：
- `CubeExtensionProperty` 65 行，8276a597…
- `NormalizedProductExtension` 90 行，17671b71…
- `CubeProductExtension` 66 行，bb9e2b5f…
- `CubeExtension` 25 行
- `TheoremC` 24 行

**产生器与适配器：**
- 全文：
  - `lashof_one_parameter_extension/OneParameterAmbientExtension.lean`（111 行，07319ad2…）；
  - `lashof_cube_adapter/TheoremCAdapter.lean`（116 行）；
  - `CubicalExtensionInput.lean`；
  - `CubeParameters.lean:11–31`。
- 只读签名：
  - `resume-016/UniformLocalTimeExtension.lean`；
  - `lashof_time_cover/TimeCoverAssembly.lean`（`exists_family_of_open_cover`）；
  - `lashof_parametric_normalization/ParametricNormalization.lean`（`normalize`、`restore` 的定义）。

**柄提升相关：**
- `nearby_immersion_factorization/CompactLocalHomeomorph.lean:30–54`。
- `NearbyRegularImmersion.lean` 中 `exists_nearby_regular_factorization` 的签名。
- 两份 root receipt。
- `CONSUMER_CONTRACT.md` 中逐字抄录的 `CubicalIndexOneHandleInput` 与 `TheoremCOpenEuclideanInput`。

**Lashof 原文：** pp.313–317 扫描页，已目视；p.312 的 OCR。

**未读（不重审）：**
- `exists_recentered_local_ambient_extension`、TimeCoverAssembly、ParametricNormalization 的证明体（均已验收）。
- `UniformLocalTimeExtension` 的证明体：作者 dev PASS，同行评审尚未完成。
- 上游物理卡证明。

## 1. 维数归纳是否证明了原契约：在读取范围内，是

**[源] 归纳谓词。**
- `ExtensionProperty E P p₀`（CubeExtensionProperty:17–32），对所有开集 Ω ⊇ U 和所有 f 量化。
  - 前提：每个参数切片都单射，取值落在 Ω 中，并且**只在 p₀ 处**归一。
  - 结论：存在紧集 S，以及 R : P → Ω ≃ₜ Ω，满足：
    - 正逆双向联合连续；
    - R p₀ = refl；
    - 在 S 之外不动；
    - 存在开集 N，C ⊆ N ⊆ U，且对所有 p，R p 在 N 上等于 f(p, ·)。
- 归纳假设对**任意** Ω、U 都成立。所以在归纳步中改用 U := N₀ 是合法的。

**逐项核对（请求所列各项）：**

1. **基路径延拓，只用一个 N₀。** CubeProductExtension:26–28 对 t ↦ f((p₀,t),·) 调用 `exists_one_parameter_ambient_extension`，得到 B，满足 B 0 = refl，并且只有一个公共的 N₀（OneParameterAmbientExtension:19–35）。
   - 后者对每个 s 调用重新取中心的局部延拓（:37–40）。
   - 然后用时间覆盖拼接：起点 L = refl，j₀ 取 inclusion，j s 取 f(s, ·)（:87–91）。
2. **整条 p₀ 切片归一。** G := `normalize F B`，即 (B t)⁻¹∘f（:31–36），所以对所有 t 都有 g((p₀,t), x) = x（:43–47）。这正是 Lashof pp.320–321 中“用上一步的环境延拓把整片切片归一”。
3. **每个时刻都实际使用 IH。** NormalizedProductExtension:41–43 对**每个** s 把 IH 用在切片 f(·, s) 上。这一步依赖第 2 项给出的整片归一（hzero s）。
4. **紧 P 上的一致管。** :47–51 调用 `exists_uniform_local_time_extension`，它带 `[CompactSpace P]`，给出时间邻域 V s、公共的 N s ⊆ N₀ s、紧支撑，以及 R(p,s) = B p。
   - 其恒等子句要求两件事：B p₀ = refl，以及对所有 t 有 f((p₀,t), ·) = id；后者在 :80 由 hzero 提供。
5. **有限覆盖，用同一个原源。**
   - 时间覆盖拼接（:69–72）的起点是 L = B 0。
   - 各局部族 A s 都以同一个 inclusion j 为参照，`hagree` 写的是 A s (p,t) ∘ j = g。
   - 最终的 M ⊆ M₀ = N₀ 0。
   - 恒等结论来自 `hRidentity p₀ (hBzero 0) (… hAidentity …)`（:79–80）。
6. **还原、逆与紧并。** R := `restore B A`，即 B t ∘ A(p,t)（:51–57）。逆的连续性、支撑 KB ∪ KA、(p₀,0) 处为 refl 都有对应引理。
   - 一致性验证（:58–64）：B(A(x)) = B(B⁻¹ F x) = F x。
7. **零顶点与整面的区别。** 契约只在零顶点 (0,0) 归一（CONSUMER_CONTRACT 中 `h.eval ((0,0),x) = x`）。ExtensionProperty 也只在 p₀ 处归一。整片归一只在证明内部通过 B 构造出来。两者一致，没有偷换。
8. **Ω 子类型与嵌套开集。**
   - `flattenOpen` 把 U : Opens Ω 变成 Opens E（TheoremCAdapter:14–21）。
   - C 取像后仍是紧集（:47–51）。
   - 单射性由 `Injective h.total` 推出（:52–55），正则性没有用到——这是更强的前提，不用并无问题。
   - (0,0) 处的归一来自契约本身（:64–66）。
   - `mergeParameters` 把参数并成 k+1 维（:67–73）。
   - G 是全空间同胚并保持参数（:79–85）。
   - V := N 在 Ω 中的原像，满足 V ≤ U（:86–94）。
   - 一致性在 :102–114。
9. **基例与转运。** Cube 0 是单点，取 refl（CubeExtensionProperty:37–45）。用 `cubeProductHomeomorph`，并有 `_zero : (0,0) ↦ 0`（CubeParameters:14–25），再加上 `transport`（:49–63）。

**结论：**
- 我**没有发现**缺失的原始前提，也没有发现循环。
- `theoremCOpenEuclidean`（TheoremC:19–22）不带任何 C、立方体或延拓前提。
- `CubicalExtensionInput` 在这里只是被归纳证明的命题，而不是未卸载的假设（TheoremC:10–14）。
- 适用范围：本结论依赖上述三个签名级产生器的正确性。其中 `UniformLocalTimeExtension` 还没有通过同行评审。

## 2. C 之后，`CubicalIndexOneHandleInput` 需要的第一个精确义务

### 2.1 原文结构 [源，pp.313–317 扫描页]

**p.313 的 Lemma 与 case 2)。**
- Lemma 的内容：
  - 记号：M̃ = 2D̊ᵖ×2D̊ⁿ⁻ᵖ，U = (2D̊ᵖ − ½Dᵖ)×2D̊ⁿ⁻ᵖ。
  - 给定：f 是 Λ×M̃ 上的正则同伦，g 是 Δ×U 上的正则同伦，二者在 Λ×(neigh X) 上一致。
  - 结论：f 可以延拓到 Δ×(neigh M)，并在 X 附近与 g 一致。
  - 这与契约的 `CubicalIndexOneHandleInput` 一致：f 定义在 expanded 上，g 定义在包含 outerAttaching 的 U 上，结论是 AgreeNear attaching。
- 2) 是特殊情形：给定 isotopy h: Δ×V → Δ×U，其中 V 是 X 的紧邻域，且 g_t = g_{t₀}∘h_t，h_{t₀} = id。
  - 文中取 V = (3/2 Dᵖ − 3/4 D̊ᵖ)×5/4 Dⁿ⁻ᵖ。

**pp.313–314：化归与拼装。**
- (Δ,Λ) 同胚于 (Iᵏ, Iᵏ⁻¹)。
- 对每个 t₀ 存在因子分解 h_t。
- 把立方体均匀细分成小立方体，按底层逐层处理。
- 处理某个小立方体时，已定义的那些面的并同胚于 Iᵏ⁻¹ ⊂ Iᵏ（引 Phillips [6]）。

**p.315：好位置的定义。**
- 记 V₁ = (3/2 Dᵖ − 7/8 D̊ᵖ)×5/4 Dⁿ⁻ᵖ，V̇ = ∂(3/4 Dᵖ)×5/4 Dⁿ⁻ᵖ。
- 好位置要求存在 (k, h, φ)，满足：
  - a) φ∘k = g，在 Iᵏ×V₁ 上；
  - b) φ∘h = f，在 Iᵏ⁻¹×V 上；
  - c) k = h，在 Iᵏ⁻¹×V₁ 上；
  - d) k 在 U₁ 之外为 id，且 h_t(V̇) ⊂ U − Ū₁。

**pp.315–316：假设已处于好位置时的粘合公式。**
- 记 t̄ = (t₁,…,t_{k−1},0)。
- 在 V 上取 f_t = φ k_t k_{t̄}⁻¹ h_{t̄}；在 M₁ − V 上取 f_t = f_{t̄}，其中 M₁ = 3/2 Dᵖ×5/4 Dⁿ⁻ᵖ。
- 原文核对了三点：
  - 在面上，延拓与原 f 相同；
  - 由 d)，在 V̇ 附近两段一致，所以良定；
  - 在 V₁ 上 f_t = g_t。

**pp.316–317：放入好位置。**
- 先取 V₂ = (3/2 Dᵖ − 5/8 D̊ᵖ)×5/4 Dⁿ⁻ᵖ ⊃ V，并选 U₁ ⊇ h_t(V)，Ū₁ 在 U 中紧。
- 第 1 步：用 §4 构造 J，参数为 Iᵏ⁻¹×[0,ε]，满足 J_t = h_t 在 V₁ 上，且 J_t(V̇₂) = J_{t̄}(V̇₂)。
- 第 2 步：取 q，在 V₁ 和 V̇₂ 的邻域上固定，并把 V̇ 沿 Dⁿ⁻ᵖ 方向竖直挤入 U − Ū₁。原文写明 “This is where we need p<n”。
- 第 3 步：在 V₂ 上取 f_t = φ∘J_t∘(1×q_{t_k})，在 M₁ − V₂ 上取 f_{t̄}，其中 φ = g_{t₀}。
- 最后：取 k 为延拓 h 的环境 isotopy，在 U₁ 外固定；新的 h 取 J∘(1×q)。

### 2.2 现有因子分解够用吗

[源] `exists_nearby_regular_factorization` 的输入与输出：
- 输入：f 是局部同胚，p₀，紧集 K，并满足 g(p₀, ·) = f 和总正则。
- 输出：开参数邻域 V ∋ p₀，开集 L ⊇ K，以及 h : V×L → M，满足：
  - h(p₀, ·) = id；
  - f∘h = g；
  - 总映射是 open embedding。

[推] 它恰好满足 p.313 case 2) 的因子分解要求，**够用**。另需三项小义务：
- **(i) 切片正则性。** 由总局部同胚推出 g_{t₀} 是局部同胚。保参数的局部同胚限制到一个切片上，仍是切片上的局部同胚。
- **(ii) K 取足够大。** 取 K := V₂，即比 V 稍大的那个集合，这是 p.316 的要求。
- **(iii) 重取中心到零顶点。** Theorem C 契约只在零顶点归一。细分用 Lebesgue 数，只保证每个小立方体落在**某个** V(t₀′) 中，不保证落在以自己顶点为中心的那个邻域里。所以要令 h′_t := h_c⁻¹∘h_t，其中 c 是该小立方体的零顶点；这里要用总 open embedding 的逆，并在紧集上收缩定义域。
  - [未核] 主控已验收的 “local recentering” 是否可以直接用于此处。

### 2.3 第一个精确义务：p.316 第 1 步的 J，加上一个原文没有明写的面条件

**[推] 原文中的隐含条件。**
- p.317 第 3 步要求 t_k = 0 时公式与已给的 f 一致，并要求在 V̇₂ 处两段连续。
- 这需要 φ∘J_{t̄} = f_{t̄} 在 V₂ 上成立。
- 已知输入中 f 与 g 在 V₂ 上一致，于是 f_{t̄} = φ∘h_{t̄}，从而需要 **J_{t̄} = h_{t̄} 在 V₂ 上**。
- 但 p.316 只写了 J_t = h_t 在 V₁ 上，以及 J_t(V̇₂) = J_{t̄}(V̇₂)。这在 t_k = 0 时只给出 V₁ 和 V̇₂ 上的一致，**不足以**推出 V₂ 的中间部分一致。
- 这是原文中的一个缺口。形式化时必须把它补成显式条件。
- 由此还推出：拼装时每一步输入要在 V₂ 上一致，输出只在 V₁ 上一致。V₂ ⊃ V ⊃ V₁ 逐步收缩；有限个小立方体之后，最终的一致区域仍需是 X 的邻域。

**拟议引理 J（尚未声明）。**

坐标采用契约的约定：p=1，n=4，x = (x₀, x⊥)。各半径要缩放到实际的一致邻域之内；p.313–315 的具体数字只是示例。

假设：
- U ⊆ ℝ⁴ 是开集。
- 紧集 V₁ ⊆ V₂ ⊆ U，V̇₂ ⊆ V₂，且 V₁ ∩ V̇₂ = ∅。
- U₁ 是开集，其闭包 Ū₁ 在 U 中紧，并且对所有 t 都有 h_t(V₂) ⊆ U₁。
- h : (Iᵏ×[0,1])×L → U，其中 L ⊇ V₂ 为开集，总映射是 open embedding，并且 h_{(0,0)} = id。

结论：存在 ε > 0，以及 (Iᵏ×[0,ε])×U 上保持参数的同胚 J，使得
- 对所有参数，J 在 Ū₁ 的某个紧子集之外为 id；
- (J1) 对所有 t，J_t = h_t 在 V₁ 的某个开邻域上；
- (J2) J_t = J_{t̄} 在 V̇₂ 的某个开邻域上；
- (J3) J_{t̄} = h_{t̄} 在 V₂ 的某个开邻域上。

依据：Lashof p.316 第 1 步，以及 p.317 第 3 步的连续性需要。

构造路线，全部基于已证的 `theoremCOpenEuclidean`：
- (a) 对前面上的 isotopy h_{t̄}（k 个参数，在 V₂ 的邻域上）用一次 C，得到 K。
- (b) 定义两段相对 isotopy H′_t：在 V₁ 的邻域上取 K_{t̄}⁻¹h_t，在 V̇₂ 的邻域上取 id。它在 t_k = 0 时为 id。由紧性取 ε，使两段的像不相交，从而 H′ 是单射。
- (c) 对 H′ 再用一次 C，得到 G′。
- (d) **面重归一**：G″_t := G′_t∘(G′_{t̄})⁻¹。
  - 已证的 C 只保证零顶点处归一，**不保证整面上归一**。
  - 但 G′_{t̄} 在 V₁ ∪ V̇₂ 附近等于 H′_{t̄} = id，所以 G″ 在那里仍等于 H′，而且 G″ 在整个面上为 id。
  - 这一步正是 Lashof pp.320–321 的切片归一技巧。
- (e) 令 J_t := K_{t̄}∘G″_t，再在 U₁ 外以恒等延拓。

**为什么它是 C 之后的第一个义务。**
- 在“放入好位置”中，它是第一个消费 C 的步骤。
- 它的输出（J1–J3）就是第 3 步那个公式良定所需的全部条件。
- 第 2 步的 q 不依赖 C，而依赖 U₁ 的选取。

### 2.4 其余义务按顺序列出，不声称它们可由 C 立即得到

**生产好位置（pp.316–317）的其余部分。**
- (P2) q：显式的竖直挤压，用到 p<n。
  - [推] 可以在薄片 |x₀| ∈ (5/8+δ, 7/8−δ) 内取紧支撑的环境 isotopy：先沿 x⊥ 方向径向收缩 V̇，再平移到 Ū₁ 之外。
  - 它需要 n−p ≥ 1。
- (P3) 第 3 步在领口 [0,ε] 上的延拓公式：需要证明在 V̇₂ 处连续，在面上与原 f 一致，以及总正则性。
- (P4) k：对因子分解 h 在 V₁ 的邻域上（参数取 Iᵏ⁻¹×[ε,1]）再用一次 C，并重取中心到 (0,ε)，保证在 U₁ 外固定。
  - c) 只要求在 V₁ 上 k 等于新 h；新 h 在 V₁ 上等于 J_ε，也就等于 h_{(t̄,ε)}。

**粘合公式（pp.315–316）：形式步骤，不消费 C。**
- 原文核对了良定、面上一致和 V₁ 上一致。
- [推] 但契约中的 `RegularFamily` 还要求**总局部同胚**，原文没有核对这一点。需要分两段证明：
  - 在 V 上：φ 是浸入，k_t k_{t̄}⁻¹ h_{t̄} 是总 isotopy，二者复合后总映射为局部同胚。
  - 在 M₁ − V 上：f_{t̄} 不依赖 t_k，总映射等于 f 的总映射乘上 t_k 坐标的恒等。

**细分与面拼装（pp.313–314）：最后一步。**
- Lebesgue 细分，并对每个小立方体重取中心。
- 处理次序：底层逐层推进。
- “已定义面的并同胚于 Iᵏ⁻¹ ⊂ Iᵏ”：这是 Phillips 的 PL 事实，需要证明，或者显式构造这对空间的同胚。
- 每个小立方体用一组嵌套半径；有限多次收缩后，最终仍是一个公共的 AgreeNear 邻域，以及一个 N ⊇ handleCore。

## 3. 优先次序与隐藏接口（只列风险）

- **(a) 整合完整的 C。** 它在目标路径上，并且正是 2.3 中 J 的输入。
  - [风险] 使用者可能误以为 C 自带整面归一。契约只保证零顶点归一，整面归一需要 2.3(d) 的显式重归一。
- **(b) C → 相对柄提升。** 正确目标就是 `CubicalIndexOneHandleInput`。
  - [风险] 原文中 J 的面条件 J_{t̄} = h_{t̄} on V₂ 必须显式写出，见 2.3。
  - [风险] 结果的总正则性原文没有核对。
  - 契约已经写明：此后还有其他柄指数（p = 0, 2, 3）、GAP-KAN（立方体前面提升与 Kan horn 的比较），以及开流形化归。
- **(c) 共享临界簇与 Casson 保留对识别。** 我本轮没有读相关源码，没有可以引用的断开签名。

## 待主控复核的推断

- 2.3 中的“原文缺口”结论，以及 J3 的必要性；
- 面重归一 G″ 的论证；
- 2.2 中重取中心的需要；
- q 的构造思路；
- 两段总正则性的论证。
