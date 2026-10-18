# Consultation 014 — index-1 消费者、下一个有限拼接生产者、标架缺口（有界审阅）

2026-10-18。Opus 5.5，最高思考，fast 关闭。本次只写本文件，未改 Lean、进度和旧审阅，也没有编译。不给百分比，不调整路线。013 的勘误（全 4 维径向紧化、p.311 因子分解已关闭、Alexander 已被消费）照旧接受，本文不再当作阻碍重提。

标记约定：[源] = 我读过的原文或签名；[推] = 我的推断；[未核] = 我没有核实。

## A. index-1 定理能否作为 E–K 5.1(1) 与 Lees 消费者所需的局部正指数输入

**读取范围。**
- `OriginalHandleDeformation.lean` 全部 285 行，sha 3d8e10e8…，与 root-acceptance 一致。
- `HandleCollarStraightening.lean:14–45, 345–360`。
- `HandleBoundedLift.lean:100–125, 285–310`。
- 作者 HANDOFF、独立 REPORT、root acceptance。
- E–K p.67（Lemma 4.1 的陈述与证明开头）。p.69–73 已在 013 核过。

**[源] 签名与原文逐条对照。**
- 定理位置：`exists_original_handle_deformation`，:235–243。
  - 输入：Emb1 中任意一个包含 inclusion 的开集 Q。
  - 输出：包含 inclusion 的开集 P，以及 Ψ : C(P×I, Emb1)。
  - Ψ 满足五条：
    - Ψ(e,0) = e（:239）；
    - Ψ(e,1) 在 {‖x.2‖ ≤ 1} 上等于 inclusion，且覆盖整个 Side（:240）；
    - Ψ(e,t) 在 `sourceBoundary` 上等于 e（:241）；
    - Ψ(incl,t) = incl（:242）；
    - Ψ(e,t) ∈ Q（:243）。
- `Emb1`（HandleCollarStraightening:30–33）满足三条：
  - 单射，且源紧，因此是闭嵌入（:43–45）；
  - 物理边界的原像恰好是两侧面（E–K 所说的 “proper”）；
  - 在两侧面上逐点等于 inclusion。
- 因此 Emb1 就是 E–K 的 I(Bᵏ×4Bⁿ, ∂Bᵏ×4Bⁿ; Bᵏ×ℝⁿ)，取 k=1、n=3，用 sup 范数立方体代替圆球。`sourceBoundary`（:352–353）= {|b|=1} ∪ {‖z‖=4} = ∂(Bᵏ×4Bⁿ)。
- E–K Lemma 4.1（p.67）的原文：在 I(Bᵏ×4Bⁿ, ∂Bᵏ×4Bⁿ; Bᵏ×ℝⁿ) 中存在 η 的邻域 Q 和 Q 的一个形变 ψ，把 Q 形变进 I(Bᵏ×4Bⁿ, ∂Bᵏ×4Bⁿ ∪ **Bᵏ×Bⁿ**; Bᵏ×ℝⁿ)，modulo ∂(Bᵏ×4Bⁿ)，且 ψ(η,t)=η。
- **Lemma 4.1 自己的核心半径就是 1。** 半径 2 只出现在 p.73 的应用里（“replacing Bᵏ×Bⁿ by Bᵏ×2Bⁿ”）。
- 现有定理与 Lemma 4.1（k=1）逐条对应，还额外给了对任意 Q 的控制。E–K 是在 p.71 用连续性才得到这一点的。

**[推] 不需要单独的半径 2 命题。** 有两条途径。
1. 取固定的 sup 范数径向 PL 同胚 ρ：ℝ³ → ℝ³。它在 [0,2] 上把 r 映为 r/2，把 [2,3] 仿射地映到 [1,3]，在 ≥3 处为恒等。令 e′ = (id×ρ)∘e∘(id×ρ)⁻¹，再取 Ψ′(e,t) = (id×ρ)⁻¹∘Ψ(e′,t)∘(id×ρ)。
   - (id×ρ) 保持 Side×[−4,4]³、两侧面以及半径为 4 的面，所以 e′ ∈ Emb1，sourceBoundary 条件和 inclusion 归一化都保持不变，Q 也可以拉回。
   - 由于 (id×ρ)⁻¹(Side×cube1) = Side×cube2，时间 1 时 Ψ′ 在 Side×cube2 上为 inclusion。
   - 在紧开拓扑下，用固定同胚共轭是连续的。
2. 也可以照 E–K 在 p.73 的做法，直接重参数化柄卡 μ。

**[推] 对 p.73 消费者而言，k1 没有真正缺少的前提。** p.73 对 ψ 只要求五件事，k1 都满足：
- Q 是 I(…, ∂Bᵏ×4Bⁿ; …) 中 η 的邻域；
- ψ 的取值始终在同一个 proper、侧面固定的空间里；
- 终点在核心上为 inclusion；
- modulo ∂(Bᵏ×4Bⁿ)；
- ψ(η,t)=η，且 ψ 连续。

k2、k3 和全局拼接仍在进行中。它们属于后续义务，不是 k1 的缺陷。

**[源] 一个接口观察，不是缺陷。**
- 环境同胚族 `handleSupportedFamily` 的完整规格 `supportedFamily_spec`（:39–52）是 **private** 的，包括：固定两侧、固定 {‖z‖≥3}、时间 1 在核心上等于有界提升、联合连续，以及 Ψ = A⁻¹∘e（:63–66）。
- 对外只导出源层面的 Ψ。
- [推] p.73 的两段式粘合如果只用 Ψ，单射性需要额外论证：要么证明 Ψ(e,t) 的像等于 e 的像，要么证明下面 B-③ 的支撑回避。
- 若把环境形式改为公开定理导出（不增加任何数学内容），粘合就可以直接用 `CompactSupportExtension` / `ExtensionByIdentity`（见 B），Φ = Ĥ⁻¹∘h 自动是嵌入。这只是建议，由主控决定。

## B. 标准柄情形之后的下一个有限拼接生产者

**[源] 已核实的现有基础（参考库 `differential-geometry/DifferentialGeometry/Topology`）。**
- `Homeomorph/ExtensionByIdentity.lean`：
  - `extendHomeomorphClosed`（:45）：闭集上固定 frontier 的自同胚，用恒等延拓到全空间。
  - `exists_homeomorph_extension_of_isClosedEmbedding`（:79）：沿闭嵌入 f 移植 e，得到 H∘f = f∘e，且 H 在 interior(range f) 之外为恒等。
  - 盘版本（:111, :134）需要把 `IsOpen (f '' interior)` 作为前提。
- `Homeomorph/CompactSupportExtension.lean`：
  - `exists_homeomorph_extension_family_of_isOpenEmbedding`（:138）：开嵌入 j 加上有紧支撑 K、联合连续的族 e(t)，给出全空间上的同胚族 H(t)，满足 H(t)∘j = j∘e(t)、在 j(K) 之外为 id、正逆双向联合连续、e=id 时 H=id。
- `Homeomorph/SupportedLocalEmbedding.lean`：`exists_piecewise_of_isClosed` / `exists_piecewise_of_isCompact`，用于分段粘合“在紧集外为 id”的局部单射映射。
- `InvarianceOfDomainManifold.lean`：`invariance_of_domain_isOpen_image_of_finrank_eq`，适用于有限维赋范空间（可直接用于 `Fin 4 → ℝ` 的 sup 范数），以及 `isOpenMap_of_continuous_injective`。
- 另外有 `HalfSpaceInvarianceOfDomain.lean`，以及 `OpenEmbeddingFrontier.lean` 中的 `frontier_image_eq_image_frontier`、`interior_range_eq_image_preimage_interior`。

**[源] p.73 的需求。** 在 Case 1 的子归纳里，第 j+1 步要求三件事：
- 柄卡 μ 满足性质 (4)：μ(Bᵏ×ℝⁿ) ∩ (D_i ∪ L ∪ K^k−A) = μ(∂Bᵏ×Bⁿ)；
- 已重参数化，使 μ(∂Bᵏ×4Bⁿ) ⊂ int V′_j；
- 两段式粘合：在 U−μ(Bᵏ×4Bⁿ) 上 h_t = h，在 μ(Bᵏ×4Bⁿ) 上 h_t = μψ(μ⁻¹hμ,t)μ⁻¹。新的 V′_{j+1} = [V′_j ∪ μ(Bᵏ×2Bⁿ)] − μ(Bᵏ×[2,4]Bⁿ)。

**建议的单一生产者：受保护的单柄插入（index 1）。** 这是一条拟议的定理，尚未声明。

- **环境。**
  - X = `Fin 4 → ℝ`，按 headTail 看作 ℝ×ℝ³。
  - M ⊆ X 是开集。按 013 B-3，本路线只需一个卡。
  - U ⊆ M 是开集，I(U;M) 为嵌入空间，取紧开拓扑。
  - I_V := {h | h = id on U∩V}，η ∈ I_V。
- **给定数据（全部是输入几何，没有期望结论）。**
  - 开嵌入 μ : (−2,2)×ℝ³ → M。手柄是 μ(Side×ℝ³)。
  - 闭集 D ⊆ M（受保护集），以及集合 V，满足 D ⊆ int V。
  - 下面三个前提里的常数取自 A 中途径 1 的 ρ 共轭版本：核心半径 2、源半径 4、支撑半径 <3，与 E–K p.73 的 2Bⁿ、4Bⁿ、3Bⁿ 一致。若改用 μ 的重参数化，常数相应调整。
    - **(P1)** μ(Side×[−4,4]³) ⊆ U。
    - **(P2)** 附着侧 μ({±1}×[−4,4]³) ⊆ int V。
    - **(P3)** μ(Side×ℝ³) ∩ D ⊆ μ({±1}×[−1,1]³)。手柄只在附着区与受保护集相交，这就是 E–K 的性质 (4)。
- **输出（全部由构造给出）。** 包含 η 的开集 P ⊆ I_V，以及 Φ : C(P×I, I(U;M))，满足：
  - **(O1)** Φ(h,0) = h。
  - **(O2)** 在 U ∖ μ(Side×int[−4,4]³) 上 Φ(h,t) = h。由此 Φ(h,t) 在 U∩D 上始终为 id，并且在一个固定紧集之外不动。
  - **(O3)** Φ(h,1) 在 U∩V⁺ 上为 id，其中 V⁺ := (V ∖ μ(Side×{2≤‖z‖≤4})) ∪ μ(Side×(−2,2)³)。按 (P3) 和紧性（[推]），V⁺ 是 D ∪ μ(Side×[−1,1]³) 的邻域。
  - **(O4)** Φ(η,t) = η。
  - **(O5)** 对预先给定的任意邻域 Q₀，Φ(P×I) ⊆ Q₀，由 k1 的 Q 控制传递而来。
- **附着侧不变量（本定理真正消去的那条假设）。**
  - 现有的 k1 只在标准模型 Side×[−4,4]³ 上保护源边界。
  - 本定理把这种保护搬到真实的 U ⊆ M 上：(O2) 保证此前已修正的区域（D）不被移动；(O3) 让受保护区域增长为 D ∪ A。
  - 013 指出的“后来的修正会移动先前已修正区域”正是在这一步被排除的。
- **非空洞实例。**
  - 取 M = U = X，μ = id，D = {|x₀| ≥ 1, ‖tail‖ ≤ 1}，V = {|x₀| > 1−ε, ‖tail‖ < 9}。(P1)–(P3) 都成立。
  - I_V 中有非平凡元素：支撑在 {|x₀| < 1−ε, ‖tail‖ < 2} 内的紧支撑剪切。
- **证明中须构造、不得假设的三项。**
  - ① **h ↦ μ⁻¹hμ 落在 Emb1 中，且在 η 附近为开条件。** 需要说明两点：h 把 μ(Side×[−4,4]³) 映进 μ(Side×ℝ³)；h 在内部点上不取到 μ({±1}×ℝ³)。[推] 由三点推出：h 在 int V ⊇ 附着侧上为 id、h 是单射、在紧集上足够接近恒等。用卡坐标中的凸小球论证，或用 `HalfSpaceInvarianceOfDomain`。
  - ② **两段式粘合的连续性。** 接缝处由 k1 的 `sourceBoundary` 条件保证，用 `ContinuousOn.union_of_isClosed` 或 `exists_piecewise_of_isClosed`。
  - ③ **真正缺失的前提：支撑回避 / 覆盖。** 需要证明 h⁻¹(μ(Side×[−3,3]³)) ⊆ μ(Side×int[−4,4]³)。缺了它，(O2) 与单射性都会失效：U 中离得很远的点，其像也可能落进支撑。
    - [推] 可以由“近恒等嵌入的像覆盖较小的立方体”加上 h 的单射性推出。
    - 前者用有限秩版的区域不变性加连通性证明：把像与小立方体的交证明为在小立方体中既开又闭。在附着侧处用半空间版本，或者用 `SideDoubling.lean`。
    - 它**不是** k1 定理的条款，必须在本生产者中证明。
- **[推] 实现建议。** 若采用 A 中“导出环境形式”的建议，就令 Φ(h,t) := Ĥ(μ⁻¹hμ,t)⁻¹ ∘ h，其中 Ĥ 由 `exists_homeomorph_extension_family_of_isOpenEmbedding` 移植而来（支撑紧集 K = Side×[−3,3]³）。这时单射性与连续性自动成立，剩下的只是 ③。
- **直接消费者。** E–K p.73 的子归纳：按指数递增处理 K−L 的各柄，φ′_{j+1} = ψ′∗φ′_j。它需要 k = 0,1,2,3 的同型插入；按 013，k=4 是平凡的。之后依次是 Case 1（单卡）⇒ 5.1(1)（M ⊆ ℝ⁴ 开）⇒ Lashof p.319 Proposition。
- **在它之后的生产者：满足 (1)–(4) 的有限柄对 (K,L)。**
  - [源] 参考库已有 PL 基础件：`Engulfing/Newman/Induction/NewmanPreparation.lean:125` 的 `exists_barycentric_subdivision_separating`，`PiecewiseLinear/Section34*` 中的导出邻域胞腔，以及 `Engulfing/Simplex/*`。
  - [未核] 这些能否直接给出带柄卡 μ 和性质 (4) 的 (K,L)，我没有核实。
  - 在 M ⊆ ℝ⁴ 单卡的情形下，也可以考虑立方网格柄对。这只是 [推]。

## C. 分量约定与标架缺口的性质（有界核查）

**读取范围。** 我读了 `casson_whitehead_geometry/resume-004/HANDOFF.md` 全文，以及 `ClaspZeroFraming.lean:1–45`。我**没有**读 `ClaspFourIntersections`、`ClaspIntersectionSigns`、`ClaspSpanningDisk`、`ClaspAmbientOrientation` 的证明体，也没有读 `casson_clasp_intersection_independent`。

**[源] 目标的精确形式。**
- `ZeroFraming b`（:35–37）定义为：∀ c ∈ H₁(Circle;ℤ)，`(parallelInComplement b)_* c = 0`。
- 其中靶空间 `CurveComplement b = S³ ∖ range(sphereCurve b)`，S³ 是 ℂ² 中的单位球面。
- [推] 这正是“平行线在核心曲线补集中零调”，也就是 Seifert / preferred longitude 条件：
  - 它不依赖子午线的选取，也没有用坐标绕数冒充 linking。
  - 它与 Freedman p.394 所说的“在 ∂(D²×D²) 中 linking number = 0”同义，因为度量是在删去 dotted disk 之前的 S³ 中进行的。
  - 定义本身是正确的。
- 它尚未被证明。

**[源] 已有证书的方向。**
- 圆盘映射 F_b 以**核心**为边界，而且不是单射。
- 它与**平行线**恰有 4 个内点横截交点，带符号的总和为 0。
- [推] 由此最多能推出“核心在**平行线**补集中零调”：把 F_b 限制到挖掉四个小圆盘后的区域，它就落在 S³∖P 中。
- 但 `ZeroFraming` 需要的是“平行线在**核心**补集中零调”。
- 两者之间要用 linking 对称性，也就是 Alexander 对偶或链的相交理论。这一点 HANDOFF 已经指出。把“交点数为 0”直接升格为“H₁ 消失”是不成立的，与请求的要求一致。

**[推] 一条更省的桥：交换两者的角色，免去对偶。**
1. 构造一个以 `sphereParallel b` 为**字面**边界的圆盘映射 G_b。
2. 证明 G_b⁻¹(core) 是有限个内点，各点处横截（Jacobian 非零），且符号和为 0。这与 resume-004 用的是同一套符号技术，但它是新的计算，而不是现有证书。
3. **打孔圆盘引理。** 把 G_b 限制在 D² 挖掉各交点附近小圆盘后的区域上，它的像落在 S³∖C 中。在 H₁(S³∖C) 中，外边界的类等于各内小圈的类之和。
4. **局部引理。** 每个内小圈都同调于 ε_i·μ，μ 是 C 的一条固定子午线。
   - 子午线彼此同调，可以用 resume-003 的 `SignedClaspTube` 管坐标证明。
   - 局部绕数等于 Jacobian 的符号，可以用 `PuncturedNormalWinding` 的法向绕数结合线性化同伦得到。[未核] 该文件是否直接给出这一点，我没有核实。
5. Σε_i = 0，所以 [P] = 0，从而得到 `ZeroFraming b`。
6. 这条路线**不需要** H₁(S³∖C) ≅ ℤ，也不需要子午线非零。只需要第 3、4 步的关系式，以及 H₁(Circle) 由基本类生成（`CircleHomologyAction`，[未核]）。
7. 另一种做法：保留现有的 F_b，改为证明对称性。那需要对偶，工作量更大。

**[源] 分量约定。**
- D = {(0,w) : |w|=1}：被删去标准切片的边界，即 dotted 分量。
- R = {(z,0) : |z|=1}：消去标记。
- 候选核心位于 Re(w) ≥ 3/8，按请求所述整根修正管位于 ≥ 1/3；R 的管位于 Re(w) ≤ 1/8。
- 在 S³ 中，{Re w = 1/4} 等价于 |z|² + (Im w)² = 15/16，确实是一个分离二维球面。因此 (R, 核心) 是分裂的。
- [推] 这与 Kirby 演算对 kinky handle 的读法一致：
  - D 与 R 构成标准 Hopf 链，所以 R 是 D 的子午线，代表 π₁ 的生成元，也就是零标架消去 2-柄的附着圈。
  - ∂⁻ 的核心穿过 D 形成 clasp。
  - 因此 (R, 核心) 分裂是预期内的，应当识别的是 (D, 核心) 这一对。HANDOFF 的约定是正确的。
- 剩余缺口：
  - (D, 核心) 与带符号标准 Whitehead 链之间的同痕或识别；
  - 与 R 及完整 generator seam 的兼容性，这是 `adjunctionHomeomorph` / `filledToReference` 所需要的。
  - `ZeroFraming` 只提供标架类，不提供上述识别。

## 未做 / 未核实（汇总）

- 本轮没有编译。
- 以下内容未审，只按请求的描述理解：
  - 九源 import-only 集成；
  - index-2 链（`edwards_kirby_multi_handle`）与 index-3（resume007）；
  - MultiCoordinateBlock / SupportedFamily；
  - proper 侧的 resume004 / resume005，包括 `GAP.md` 中的全 W 邻域依赖与完备性。这些属于请求中的第 2 项，本轮只排在 A/B/C 之后，未做。
- 关键 [推] 需主控在采纳前复核：
  - A：ρ 共轭推出核心半径 2；
  - B：(O3) 中 V⁺ 是邻域，以及 ③ 覆盖引理的证明路径；
  - C：交换角色的方案与打孔圆盘引理。
- 参考库 PL 件能否给出性质 (1)–(4)：[未核]。
