# Consultation 013 — 局部延拓、下一全局消费者与前沿（有界审阅）

日期 2026-10-18。Opus 5.5 最高思考，fast 关闭，只用现有 Pro 额度。只写本文件，未改 Lean、主控状态、旧评审或其他文件，未运行编译器。不给完成度百分比，也不切换路线；路线选择权留在主控。

**时点（用户转告，我未审）。**
- OriginalLocalExtension 已通过作者与独立复核。
- ParametricAlexander.lean 与 OriginalLocalExtensionAlexander.lean 已由作者完成，独立复核进行中。
- 五源主线集成正在启动。

**标记约定。** [源] 表示我读过的原文或签名事实；[推] 表示我的推断；[未核] 表示尚未核实的断言。

**落盘顺序。** 本文件按审阅进度分段写入。如果后续某节缺失，表示该节未完成，不能视为“无问题”。

## A. 实际局部延拓：签名与构造审计

**读取范围。** 我逐行读了以下内容：
- `edwards_kirby_periodization/OriginalLocalExtension.lean` 全部 274 行，sha256 7db81fe3…，与独立 REPORT 所记 SHA 一致；
- `AlphaConjugatedFamily.lean` 的 1–70 行与 160–200 行，含 `Emb4`、`alphaCubeTwoInFour`、`alphaEmbeddingInclusion`、`alphaEmbeddingNeighborhood`、`alphaInclusionParameter`；
- `OriginalTorusFamily.lean` 的 1–110 行，含 `originalProductCover`、`originalTorusHomeomorph`、连续性、inclusion 与 central 定理；
- `AlphaFour.lean` 中 `AlphaFourSpace` 与 `alphaCube` 的定义；
- 作者 REPORT 与 `original-local-independent/REPORT.md`。

我**没有**读 `SmallTorusLift.lean`、`ParametricRadialCompactification.lean`、各 Cylinder* 源，也没有读 `alphaSmallSet`、`alphaRangeNeighborhood` 的定义体。这些依赖已有独立复核，我沿用其结论，不作背书。

**结论：在读取范围内，未发现循环、空洞、源与靶错位、丢失原 h，或丢弃支撑/范数前提的问题。** 逐项依据如下。

1. **无循环，无证书输入。** [源] `exists_original_local_extension`（:259–272）没有任何假设参数。
   - G 的构造链是 `originalTorusHomeomorph`（OriginalTorusFamily:57，由 `alphaConjugatedFamily` 与 `cylinderTorusHomeomorph` 从 h 本身构造）→ `SmallTorusLift.lift`（:74–76）→ 2/3 缩放、径向紧化、3/2 缩放（:122–132）。
   - 链中没有任何“期望 lift / 期望延拓”作为输入。
2. **非空洞。**
   - [源] `Emb4 := {h : C(alphaCube 4, AlphaFourSpace) // Injective h}`（AlphaConjugatedFamily:17），带紧开拓扑的子类型拓扑。`alphaCube 4 = [−4,4]⁴` 是紧集（同文件 :20–29），所以连续单射就是嵌入，紧开拓扑也就是一致拓扑。
   - [源] U 是两个开条件之交在 `Emb4` 中的像（:53–56, :191–192），并已证明含 inclusion（:58–63, :198–200）。
   - [推] 因此 U 包含 inclusion 的某个一致 ε-球，定理确实作用于所有足够 C⁰ 接近 inclusion 的嵌入，并非只作用于一个点。
3. **源与靶正确。** [源] `G h : AlphaFourSpace ≃ₜ AlphaFourSpace`，其中 `AlphaFourSpace = Fin 4 → ℝ`，用 sup 范数。G 正向与逆向都在开 3-立方 `{x | ∀ i, |x i| < 3}` 之外为恒等（:231–234）。G 在闭单位立方 `alphaCube 1` 上逐点等于 h（:245–255）。G 与 G.symm 在 (h,x) 上联合连续（:207–229）。在 inclusion 处 G 为 `refl`（:236–243）。
   - [推] 这正是 E–K 型“限制映射 Homeo_c(int 3-cube) → Emb(cube1) 在 inclusion 附近的连续局部截面”。
4. **原 h 未丢失。** [源] :248–255 用 `apply_symm_apply` 取回同一个 `Emb4` 点，再对它求值。结论中的 `h.1.1` 就是输入的 h，不是另一个存在见证。
5. **支撑与范数前提都已兑现。** [源] 径向保持定理要求 ‖x‖ ≤ 3/2 **与** ‖lift x‖ ≤ 3/2（:141–142），两条在 :166–181 都被证明：
   - ‖x‖ ≤ 1 来自单位立方；
   - ‖lift x‖ ≤ 3/2 由三步得到：:173 给出 lift = h（cube2 上的逐字等式）；:93–97 给出另行施加的开条件 ‖h x − x‖ < 1/4（:47–50）；再用三角不等式（:175）。
   - 高度估计没有被当成整体度量估计使用：lift 与 h 的逐字相等走的是“同一 native 覆盖 + 小代表唯一性”（:101–115），用的是 1/4 条件，而不是高度条件。

**需要传给下游的两点（不是 A 的缺陷）。**
- **A-1 [源/推] 只有参数相对，没有空间相对。**
  - 签名只给出 G(inclusion) = id。
  - 它**不**给出“若 h 在某区域 D 上已等于 inclusion，则 G(h) 在 D 附近为 id”。
  - 由构造看，G(h) 在 3-立方内的单位立方之外一般不为恒等，即使 h 在那里恰好是 inclusion，因为 G 经由环面整体构造。
  - 见 B。
- **A-2 [源/推] 外层源领口的控制不在 U 里。**
  - U 只在 cube2（误差 < 1/4）以及 α-范围或高度所需的紧集上控制 h。
  - 若消费者形如 G(h)⁻¹∘h，要得到“在 C 的某紧邻域之外不动”（Lashof p.318 所述 E–K Main Theorem 的形式），还需要一个开条件：h 把外层源领口（例如 cube4 ∖ int cube(3.5)）映到开 3-立方之外。
  - 独立 REPORT 的“Scope boundary”一节已指出这一点。
  - 这只是再交一个紧开开条件，代价很小，但必须显式加入。

## B. 下一已发表消费者与空间相对缺口

**读取范围。** 我读了以下内容：
- `next-global-consumer-review/REPORT.md` 全文；
- 该目录下 E–K 渲染页 p.70、p.71、p.72、p.73，已目视；
- Lashof Aarhus OCR 第 1140–1290 行（pp.318–321）。

我**没有**读 E–K pp.66–69：Prop 3.2 与 Lemma 4.1 的证明。

**[源] 已核实：原文中的相对不变量。**
- **E–K p.70 Thm 5.1(1)。**
  - 陈述：对紧集 C ⊂ U，给定 inclusion η 在 I(U;M) 中的任一邻域 Q，存在 η 的邻域 P 与形变 φ: P×I → Q，把 P 形变进 I(U,C;M)；φ 在 C 的某紧邻域之外不动，且 φ(η,t)=η。
  - 陈述中**没有** D。
  - 5.1(2) 的有限族 (V_i,D_i) 是附加部分。
- **E–K p.71：证明另立一个更强的陈述。**
  - 该陈述引入 C、D、U、V：P_η ⊂ I(U,U∩V;M)，φ 的取值在 I(U,U∩D;M) 中，终点在 I(U,U∩(C∪D);M) 中。
  - 取 D=V=∅ 得到 (1)。
  - Case 1 对坐标邻域做归纳，其中 D_i = D ∪ ⋃_{j≤i} C_j。
- **p.71–72：柄对 (K,L) 的性质 (1)–(4)。**
  - 关键是性质 (4)：μ(Bᵏ×ℝⁿ) ∩ (D_i ∪ L ∪ K^k−A) = μ(∂Bᵏ×Bⁿ)。
  - 也就是说，一个柄只在附着侧与受保护集相交。
- **p.73：按指数递增处理柄。**
  - 受保护集取 D′_j = D_i ∪ L ∪ ⋃_{l≤j} A_l。
  - 用 Lemma 4.1，形式为 I(Bᵏ×4Bⁿ, ∂Bᵏ×4Bⁿ; Bᵏ×ℝⁿ) → I(…, ∂Bᵏ×4Bⁿ ∪ Bᵏ×2Bⁿ; …)，modulo ∂(Bᵏ×4Bⁿ)。
  - 两段公式：在 U−μ(Bᵏ×4Bⁿ) 上 h_t = h；在 μ(Bᵏ×4Bⁿ) 上 h_t = μψ(μ⁻¹hμ,t)μ⁻¹。
- **p.70 顶部，Lemma 4.1 的结尾。**
  - ψ₁(h,t) = g_t⁻¹h，其中 g_t 是 Alexander trick。
  - 原文另需 “Q₁ small enough so that h(Bᵏ×∂4Bⁿ) ∩ Bᵏ×3Bⁿ = ∅”，这正对应 A-2 的外层领口条件。

所以 next-global-consumer-review 的诊断与原文一致：
- 现有 G 是 k=0、无附着侧的情形；
- 在 5.1(1) 的证明中，有限碎片化依赖 Lemma 4.1 对 k≥1 柄的附着侧相对形式；
- G(inclusion)=id 不能提供这一点（见 A-1）。

**[源] Lashof 实际消费的只是 E–K 的终点。**
- p.319 Proposition：存在 inclusion 的邻域 S 与连续映射 ψ: S → H(M)，满足 ψ(ι)=1_M，ψ(h)|C = h|C，且 ψ(h) 在 C 的某紧邻域之外为恒等。
- 其证明只用 φ(h,1) 与 “φ(h,t)|U−N = h|U−N”：ψ(h) 在 φ(h,1) 的像上取 h∘φ(h,1)⁻¹，在其余处取恒等（OCR 约 1176–1186）。
- pp.320–321 的 Theorem C 证明对 k 归纳，只调用 ψ；时间依赖来自给定的 isotopy h_t 本身：先对 h_t∘h_s⁻¹ 应用 ψ，再细分时间并复合。
- 没有任何一处使用 E–K 形变的中间时刻。

**[推] 由此得到的四点结论。**
1. **最小缺失算子取终点形式即可，不需要时间参数。** 所需的是 E–K Lemma 4.1 的终点版本，即附着侧相对的局部截面：
   - 对 k∈{1,2,3}，n=4−k，存在 η₀ 的开邻域 Q_k，以及连续映射 E_k: Q_k → I(Bᵏ×4Bⁿ, ∂Bᵏ×4Bⁿ ∪ Bᵏ×2Bⁿ; Bᵏ×ℝⁿ)；
   - E_k(e) 在 ∂(Bᵏ×4Bⁿ) 上等于 e；
   - E_k(η₀) = η₀。
   - 与之等价的说法：存在 G_k: Q_k → Homeo(Bᵏ×ℝⁿ)，G_k 与 G_k⁻¹ 联合连续，G_k(e) 在 Bᵏ×2Bⁿ 上等于 e，在附着侧邻域及 Bᵏ×3Bⁿ 之外为恒等，且 G_k(η₀) = id。
   - p.73 的两段公式在 t=1 时只需要这些终点，且终点可以逐柄复合，因为 P′_{j+1} 只用到 φ′_j(·,1) 的连续性。
   - 端点情形 k=0 已由现有 G 给出，只需加上 A-2 的外层领口开条件。
   - 端点情形 k=4 是平凡的：常值 incl 满足全部条件。由不变性区域，h 在 μ(B⁴) 上自同胚。
   - 时间版 Alexander 只在需要 5.1(1) 的字面“形变”形式时才用到。
2. **对 next-global-consumer-review 第 5 节的修正建议。** 该节提议 k=1 的 `Ψ : C(P × unitInterval, Emb₁)`。按 p.319，可以去掉 `unitInterval`，改为 `E₁ : C(P, Emb₁)`，满足 E₁(e)=incl on H₁、E₁(e)=e on ∂K₁、E₁(incl)=incl。消费者相同，定理更小。其余要素保持不变：K₁、A₁、H₁ 的取法，“proper” 的含义，以及不得把空间坐标当作外参数这一要求。
3. **在本路线中，M 只需取 ℝ⁴ 的开子集。**
   - p.305 step 4 与 pp.300–303 只把 Thm B 用于卡内的柄或 Sᵏ×D^{m−k}；
   - p.312–313 的约化与 Corollary 使 Thm C 在同一卡内使用。
   - 因此 5.1(1) 的 Case 1 只需一个卡（r=1，W=ℝ⁴）。
   - (K,L) 可以取 ℝ⁴ 中的立方网格柄对，但仍须证明 p.71–72 的性质 (1)–(4)。
4. **Lashof 的时间版 Alexander 不在此路径上。** ParametricAlexander / OriginalLocalExtensionAlexander（作者已完成，独立复核中）[推] 不被 Lashof Ch.4 消费。它们无害，但不应计为 S2 关键路径节点。是否保留在主线，由主控决定。

**最近的已发表消费者（单个）。** Lashof p.319 的 Proposition，限于 M ⊂ ℝ⁴ 开、C 紧。
- 现有 G 正是这个 Proposition 在 (C,U,M) = (cube1, cube4, ℝ⁴) 时的结论。
- 推广到一般紧 C 还缺四项：
  - E_1、E_2、E_3（相对终点）；
  - ℝ⁴ 中带性质 (1)–(4) 的有限柄对；
  - A-2 的外层领口开条件；
  - 两段粘合的连续性与单射性证明。
- 此后的链条为：Proposition → Theorem C（pp.320–321）→ Thm B。Thm B 另需 p.310 的 Proposition 与 p.311 的 Corollary，即近邻因子分解 g = f∘h_g。[源] 原文给出了证明，[推] 它是初等的，但 next-global-consumer-review 报告在 OpenImmersion 源中没有找到它。

**[未核]** 以下几项未核实：
- E–K pp.66–69 中 Prop 3.2（领口拉直）的终点能否不经形变直接构造；
- k≥1 时环面技巧的具体实现：现有 cylinder α 只适用于 k=0 的维数布局；
- Thm B 的 pp.313–317 是否还隐含使用了 ψ 之外的 E–K 内容。我只读到 Thm B “depend on Lees' Extension Theorem”（p.311）以及 Theorem C 的陈述与证明。

## C. proper 与 Casson 前沿是否保留原数据

**读取范围。** 我读了以下内容：
- `proper_joint_handles/HANDOFF.md`；
- `ActualJointSlabHandles.lean:17–29` 的签名；
- `proper_joint_terminal_independent/REPORT.md`；
- `casson_whitehead_geometry/DECISION.md` 与 `HANDOFF.md`；
- `resume-003/progress.json`，以及 SignedClaspFraming / SignedClaspDiagram 的声明头；
- `parallel_codex/PROGRESS.json` 的摘要（05:46）：canonical 737 模块、17,174 条已编译声明，原目标未完成，未提交。

我**没有**读以下内容：
- `JointHandleSeparation.lean` 的证明体；
- proper 终端 resume-003 中的 RegularSlabField 系列；
- SignedClasp* 的证明；
- Freedman p.395（本轮未重读；p.394 正文与脚注 8 已在 012 中读过）。

**C-1 proper 侧。**
- [源] 终端签名的输入只有 `(c : ChartedSpace Euclidean4 {p}ᶜ)` 和 `(hc : IsManifold 𝓘(ℝ,Euclidean4) ∞ {p}ᶜ)`（:20–22）。这与 S2 消费者的输出形状 `∃ c, IsManifold 𝓘 ∞`（OpenImmersionConsumer :36–40，见 012）逐字一致。
- [推] 因此 étale atlas 可以直接喂给 product 分支，两者在这一接口上没有隐藏的“兼容性”错位。
- [源] 独立复核做了逐字节签名比较，确认唯一的改动是追加的 `HasJointSlabHandles` 合取项；原 U/W/g/f₀/f₁/ℓ 及全部控制都保留。
- [源] 两份报告都写明：整条 slab 的穿越尚未证明；`uniform_scale` 只是逐 slab 的界，不是对无穷穷竭的全局界。
- 我未发现新问题。

**C-2 Casson 侧：独立 Whitehead 模型是否对应真实缺口。**
- **[推] 是真实缺口。**
  - `finitePair` 与 `InfiniteCorrected.homeomorph` 都已闭合，签名中都没有 Whitehead 假设；它们只把实际塔识别为 RootHandle 中 cap 极限的补集。
  - Freedman p.394 的 UQ 构造，以及 §6（pp.405–409）的 holes⁺/gaps⁺ 与穿线盘条件（每个 Whitehead 分支至多一点，等，见 012 引用的 NEXT_DEEP_INPUT_REVIEW），都在显式的 ramified Whitehead 链几何上运行。
  - 现有同胚没有认证嵌套实心环的**位置**。因此对这条路线而言，“实际嵌套实心环 ≅ 带标架的标准 ramified Whitehead 链（相对保留环）”在数学上是必要的。
- **[推] 必要部分与可选部分。**
  - **必要**：相对于保留附着环的识别，并保持标架类（longitude/meridian）。理由（[源]，据 DECISION 表）：corrected 实心环的**像集**与 raw 的像集相同，见 `FiniteCorrectedOuterMark:39,81`（我未逐行打开）。因此只做集合层面的识别无法检出法向修正，必须保留参数化层面的标架信息。
  - **可选的接口选择**（DECISION 自己也这样标注）：
    - A_b 逐点固定 R；
    - e_b ≃ id 可以换成等价的“保持 longitude 与 meridian 类及其定向”；
    - 走 C⁰ 比较、在独立构造的光滑模型上作业的路线，而不是把旧坐标图光滑化。
  - DECISION 保留了 corrected 标记 `markingTwist` 与实际 `parentComparison`，**没有**换回历史上的弱选管。✓
- **[源] 当前实际工作（不计功）。** progress.json 写着 `proved_whitehead_identification: false` 与 `proved_zero_linking_framing: false`。已编译 Curve/Tube/Diagram/Consumer 四源，正在构造标架与平行线。
- **[推] 两项检查（不是缺陷）。**
  1. 零 linking 必须在标准模型中由独立不变量证明，即在 ∂B⁴ = S³ 中、删去 dotted disk 之前计算 linking number。不能借用实际 corrected 相位，否则就是循环论证。
  2. 候选公式中的 sign 约定（`normal_sign_mirror`）必须由定理与 `FiniteCorrectedOuterMark.correction` 的 ∓2 约定，以及 Hopf ε(b) 绑定，不能只靠命名对应。
- **单块之后的剩余义务。** 任意有限且递归相容的情形、每条 seam 的两腿、边界删除，以及树中的无限可延分支（树定理允许终端顶点）。这些仍是独立义务，与 DECISION 一致。

## D. 方向与至多两项下一生产者

**方向（定性）。**
- S2 路线现在可以按原文逐页落到 E–K / Lashof。
  - 在 S2 路线上尚未构造的最深项依次是：
    - E–K 相对柄（k = 1,2,3，终点形式）加 ℝ⁴ 中的有限柄对；
    - Lashof 近邻因子分解；
    - Thm B 柄情形的论证（pp.313–317）；
    - 012 O2 的同伦 / Kan 基础设施，以及相对 Thm A；
    - 012 O3 的一般情形全局化，包括 p.308 的射线与法管。
  - 时间版 Alexander 不在 Lashof 的路径上（见 B-4）。不建议继续投入“时间参数化”的 E–K 打包。
- product 与 Casson 两线已有的指派方向正确：
  - product 线：整条 slab 穿越；
  - Casson 线：单块带标架 Whitehead 识别。
- 避免以下做法：
  - 给 S2 输入加 D、标志或 5.1(2)；
  - 把旧 Casson 坐标图的光滑化当作必经步骤；
  - 把 Alexander 形变或计数增长当作 S2 节点关闭。
- 若主动给百分比，那也只是主观判断，不是测量。本文不给。

**P1（优先）— E–K Lemma 4.1 的终点形式，index-1 柄，相对附着侧。**
- 对象取 next-global-consumer-review §5 的 M₁、K₁、A₁、H₁、Emb₁（K₁ 的边界取 ℝ⁴ 中的边界；“proper” 按 E–K 的意义）。
- 输出：
  - 开邻域 P ∋ incl，与 E₁ : C(P, Emb₁)；
  - E₁(e) 在 H₁ 上为 incl，在 ∂K₁ 上等于 e；
  - E₁(incl) = incl。
- 与 review §5 相比，去掉了 `unitInterval`（依据 B 的 [源] p.319 与 p.73）。
- **消费者**：E–K p.73 的两段步骤（t=1）→ Lashof p.319 Proposition（M ⊂ ℝ⁴ 开，C 紧）→ Theorem C。
- **须构造、不得假设**：
  - Prop 3.2 领口拉直的终点（E–K pp.66–67，我未读）；
  - 沿 B¹ 方向、相对附着侧的周期化；
  - ℝ³ 方向上的环面技巧。现有 cylinder α 是 k=0 的维数布局，不能把空间坐标当作外参数直接复用。
  - 只在 ℝ³ 方向做的径向紧化；
  - A-2 的外层领口开条件。
- 之后用同一模板处理 k=2,3。半径常数可以重标定：G 的核心是 cube1，E–K 写作 2Bⁿ，取 μ′ = μ 的 1/2 缩放即可 [推]。

**P2 — Lashof p.310 Proposition 与 p.311 Corollary（近邻因子分解）。**
- 内容：对实际的局部同胚 f: M → Q（M σ-紧、可度量），存在逐点容差 ε: M → ℝ_{>0}，使得 ε-接近 f 的 g 都能写成 g = f∘h_g。其中：
  - h_g 是局部同胚，取唯一的近恒等分支；
  - h_g 对 (g,x) 联合连续；
  - h_f = id。
- Corollary：对正则 k-同伦 f_t 与紧集 K，存在 L ⊇ K 与 isotopy h_t: L → M，使 f_t = f_{t₀}∘h_t，且 h_{t₀} = incl。
- **消费者**：Thm B 柄情形（p.312 Lemma：M = D^p×D^{n−p}，X = ∂D^p×D^{n−p}，p<n）。p.311 正是用它把正则同伦延拓问题转化为 isotopy 延拓问题。
- **缺口**：不需要深输入，但需要在紧集上一致的局部单射半径与分支选择的连续性。next-global-consumer-review §4 报告在 OpenImmersion 源中未找到该定理，目前没有 owner。

## 未做 / 未核实（汇总）

- 本轮未运行编译器。未审五源集成、ParametricAlexander、OriginalLocalExtensionAlexander，以及两个终端的 resume-003 新源。
- 未读：E–K pp.64–69（含 Lemma 4.1 与 Prop 3.2 的证明）、Lashof pp.313–317 细节、Freedman p.395 与 §6、`alphaSmallSet` / SmallTorusLift / 径向紧化 / Cylinder* 的源码体。
- 本文中的 [推] 均为我的推断。其中较关键的三条：
  - “终点形式即够”：依据 p.73 与 p.319 的文字，尚无形式验证；
  - “M ⊂ ℝ⁴ 开即够”：依据 012 已读的 pp.297–313；
  - k=4 平凡与半径重标定。
  - 这三条都应由主控在采纳前复核。

## 勘误与时点更新（应主控要求追加；不扩大审查）

范围：本节只核对了 E–K p.69 的渲染页 `next-global-consumer-review/ek-p69.png`，并已目视。②③ 两项按主控转告记录，我没有扫库，也没有复核相应证明。

- **E1（更正 P1，[源] p.69）。** 撤回 P1 中“只在 ℝ³ 方向做径向紧化”这一句。
  - 原文的做法分两步：先把 h₄ 用恒等延拓成整个 ℝᵏ×ℝⁿ 上的 h₄′；再取**全 m=k+n 维**的径向扩张 γ: int 3Bᵐ → ℝᵐ，它在 2Bᵐ = 2Bᵏ×2Bⁿ 上为恒等。
  - 由此定义 h₅：在 Bᵏ×int 3Bⁿ 上取 γ⁻¹h₄′γ，在 Bᵏ×(ℝⁿ−int 3Bⁿ) 上取 1。h₅ 的连续性来自 h₄′ 有界。
  - 只紧化横向 z 不行：b/z 混合映射在 b 方向上的有界位移在 |z|→3 时不会被压到零，于是无法以恒等连续延拓。
  - P1 的这一步应改为沿用主控已证的全维径向 / Alexander 保外侧算子 `RadialFixedExterior.lean`（主控转告，我未审）。
- **E2（时点更新 P2，主控转告，我未审）。** “P2 目前没有 owner”已过时。
  - p.311 的紧邻域正则浸入分解已闭合，相关源为 root `CompactLocalHomeomorph` 与 terminal `parametric_compactification/NearbyRegularImmersion.lean`。
  - 闭合内容：同一原 f/g，实际开集 V/L，base 为恒等，total 为 open embedding。
  - 作者与独立复核均为 fresh2/all6 std3 PASS，证据见 `research/parallel_codex/nearby_immersion_factorization/factorization-independent/REPORT.md`。
  - 它不是 p.310 的全局逐点 ε Proposition，但当前 Corollary 的消费者已闭合。P2 作废，本轮不另提替代项。
- **E3（收窄 B-4 的表述）。**
  - 仍然成立的部分：p.319 只消费 φ(h,1) 这一观察不变。
  - 撤回的部分：“已完成的 Alexander 不在路径上 / 不应计为节点”说得过强。按主控转告，它已被实际的 `OriginalCubeDeformation` 用来构造该终点并保住边界条件，k=1 也将复用现有算子，不必重建。
  - 正确表述：今后不再扩张没有消费者的时间参数化包装；已在实际消费中的算子照常计入。
- **时点。**
  - 按主控转告，实际 collar 首步已在 `edwards_kirby_relative_handle/` 通过 fresh2/all99 独立复核。这对应 P1 中“领口拉直”的一部分，但**没有**关闭完整的 Lemma 4.1。
  - 以下 [推] 仍待主控复核，本节未改动：P1 的其余要素（相对附着侧的周期化、ℝ³ 方向的环面技巧、A-2 外层领口条件）、k=4 平凡，以及半径重标定。

本轮到此结束。
