# Consultation 015 — 开星/锥扩展开图、下一缺失规格、Casson 组合（有界审阅）

2026-10-18。Opus 5.5，最高思考，fast 关闭，使用现有 Pro 额度。

- 只写本文件。没有改动 GPT 的任何文件，没有起实现分支，没有编译。
- 不给百分比。路线选择留给主控。
- 标记含义：
  - [源]：我读过的原文或签名；
  - [推]：我的推断；
  - [未核]：我没有核实。

## 实际读取的文件

**A：一柄变形**
- `parametric_compactification/resume-009/REPORT.md`，只读了前约 60 行。
- `resume-009/root-acceptance.json`。
- `edwards_kirby_finite_gluing/RAW_ENTRY_HANDOFF.md`，全文。
- `HandleRawEntry.lean`：第 1–76 行（`FixedGlobalEmbeddings`、`chartHandle`、`domainChartHandle`），第 161–163 行（`hattach`），第 517–545 行（`exists_actual_indexTwo_handle_step` 的签名）。
- 多柄目录中 `Source2`、`sourceBoundary2`、`SidePair` 的定义行。

**B：派生胞对**
- `edwards_kirby_derived_handle_pair/source.md`。
- `IndexTwoDerivedPair.lean`，全部 75 行。
- `ActualProductHomeomorph.lean`，全部 72 行。
- `ActualProductTrace.lean` 与 `ConeSplitGeometry.lean`：只读了声明头。

**原文**
- E–K pp.67、69–73 的渲染页，已在 013/014 中目视核对。
- Lashof Aarhus pp.296、311–312、319–321（OCR，013 中已核）。
- Freedman p.435（txt 第 3263–3275 行）。

**C：Casson**
- 本轮没有读 resume-006 / resume-007 的源码。第 3 节只就请求中的描述给意见。

## 1. 开星/锥扩展能否产出 raw-entry 所需的几何

### 1.1 消费者的确切要求 [源]

`exists_actual_indexTwo_handle_step`（HandleRawEntry.lean:523）的输入：

- **卡 c**：`c : OpenPartialHomeomorph (Fin 4 → ℝ) X`，满足 `closedBall 0 5 ⊆ c.source`（sup 范数下即全四个坐标的 [−5,5]⁴）。
- **hcU**：c(closedBall 0 5) ⊆ U。
- **hattach**（:161–163）：对附着侧上的每个 b（即 `sideBoundary b`）和每个 ‖z‖ ≤ 5 的 z，都有 c(indexTwoCoordinates(b,z)) ∈ V。
- **hD**：紧柄 `Source2 = SidePair × closedBall(0,4)` 中落入 D 的点，必须属于 `sourceBoundary2`。

结论第 5 条：时间 1 时，在 SidePair × 自由半径 ≤ 1 的区域上取卡值，即该区域被固定为恒等。

### 1.2 结论：方案成立，没有发现错误步骤

但下一条陈述必须写进 1.3 中的 P1–P4 四个前提。

**(a) 乘积可以按字面延拓，不只是另造一张卡 [源+推]。**
- [源] `actualProductEquiv` 用 `recombine L v y z = (b·y + a·z − ab·v)/(a+b−ab)`（ActualProductHomeomorph:13–14、:42–44）。其中 a、b 分别是 y、z 关于 v 的中心权重。
- [推] 对 lowerCone、upperCone 中任意 a、b > 0 的点：
  - 分母 a+b−ab = 1−(1−a)(1−b) > 0；
  - 结果的中心权重 ab/(a+b−ab) > 0；
  - 结果的下比率向量、上比率向量分别等于 y、z 的比率向量。
- 因此 `recombine` 原样给出双射 lowerCone° × upperCone° → st°(v, sd K)，其中 ° 表示中心权重 > 0。在 {各因子最大比率 ≤ 1} 上，它就是已证的 `actualProductHomeomorph`。
- 一个方向由 `ConeSplitGeometry.actual_face_split` 提供：含 v 的面都可以拆成 v ∪ a ∪ b。
- [未核] 反方向（每个 v∗a∗b 都是 sd K 的面），也就是满射所需的一半，我没有核实。

**(b) 因子的二维识别可以径向延拓，不需要四维 Schoenflies [推]。**
- 在每个开锥上，最大比率 m 与方向 θ = 比率/m 给出显式同胚 {m ≥ 1} ≅ ∂factor × [1,∞)。
- 所以任何一个把 S¹ 送到 ∂factor 的同胚 D² ≅ factor，都可以沿这个领口径向延拓成 ℝ² ≅ 开锥。
- 下因子用 `exists_lowerFactor_boundary_parametrization`（ActualProductTrace），其中有 `g '' stdSimplexBoundary 2 = …upperLink…`。
- [未核] 上因子来自 `upperFactor_isPLBall_two`，它给出的同胚是否把边界送到 {上最大比率 = 1}，我没有核实。如果没有，必须先证明这一边界对应，才能做延拓。

**(c) 开星在 ℝ⁴ 中是开集 [推]。**
- 延拓后的卡是连续单射 ℝ⁴ → E。用参考库的 `invariance_of_domain_isOpen_image_of_finrank_eq`，加上 finrank E = 4，即可得到像是开集。
- 这里用到 s 不在边界上（`hsB`），以及组合流形条件（`hK`）。

**(d) 与 E–K p.72 的关系 [源+推]。**
- 原文写的是 “Property 4 follows … from property b above and the fact that ∂A is collared in ℝᵐ − int A”。
- 锥结构中“最大比率 > 1”的部分，正好显式给出了 ∂A 的外侧乘积领口。
- 所以本方案就是 E–K 那条路线的一种具体实现，并没有另起路线。

### 1.3 下一条陈述必须包含的前提

**P1 — 余量（这是真实前提，原方案的措辞需要改）。**
- [源] 消费者在时间 1 只固定 SidePair × 自由半径 ≤ 1。
- [推] 如果卡把实际胞 A 放在自由半径恰为 1 的位置，会出两个问题：
  - 步骤完成后，新的固定集在 A 的自由面处不是邻域，因为紧邻的移动环带 c(SidePair × (1,4]) 不再固定；
  - 之后沿 A 自由面附着的 index-3/4 胞，其 hattach 会失败。
- E–K p.73 用 “replacing Bᵏ×Bⁿ by Bᵏ×2Bⁿ” 和 V′_{j+1} = [V′_j ∪ μ(Bᵏ×2Bⁿ)] − μ(Bᵏ×[2,4]Bⁿ) 来避免这一点。
- 所以卡必须把 A 放在自由半径 r < 1 处（例如 1/2）：A = c(SidePair × closedBall(0, 1/2))，下迹 = c(sideBoundary × closedBall(0, 1/2))。
- 原方案中“把半径 1 以外压缩成薄领口”应改为“把 r 以外压缩”。

**P2 — 压缩必须在给定 V 之后进行 [推]。**
- 归纳不变量是：下迹 ⊆ int V。
- 由紧性取 ε，再对上因子做径向重参数化：卡半径 1/2 ↦ 最大比率 1，卡半径 5 ↦ 最大比率 1+ε，之后单调趋于 ∞。
- 这样 hattach 成立，而且 V 不需要是开集。

**P3 — 保护集 hD 要以“包含关系”的形式输出，不要只当假设 [推]。**
- 紧载体 c(Source2) 的上最大比率 ≤ 1+ε，它落在 A ∪ ⋃_{t⊋s} cell(t) 中。
- 对与 s 不可比较的单形 t，其重心在 st°(v) 上权重为 0，所以载体与这些胞不相交。
- 载体只在“下最大比率 = 1 且上比率 ≤ 1”处进入低维面的胞，而这一部分恰好就是下迹。
- 于是载体与其他 index ≤ 2 的胞相交时，交集 ⊆ 下迹。
- 这样就能用 E–K (3)（closure(K−L) ∩ D_i = ∅）推出 hD，取 D := D_i ∪ L ∪ 已处理的胞。其中用到：L₀ 由单形生成，所以 s ∉ L₀ 推出它的上面也都不在 L₀ 中。

**P4 — 环境复形 [推]。**
- E–K 的胞是 st(σ̂, T″)，其中 T 是 ℝᵐ 的三角剖分。K₀ 的边缘单形也要用完整的星。
- 派生胞对要求 s 是某个 `IsCombinatorialManifoldWithBoundary 4 K` 的内单形。
- 所以统一消费者应该取一个足够大的有限组合 4-流形 K（例如细分一个大立方体），让 K₀ 的所有单形都落在它的内部，并且 |K| ⊆ U，这同时给出 hcU。
- [未核] 参考库是否已有 4 维立方体的组合三角剖分，我没有核实。

### 1.4 最小的下一条陈述（拟议，尚未声明）

`exists_indexTwo_entry_chart`。

前提：
- hK、hs、hsB、`hcard : s.card = 3`、`finrank ℝ E = 4`；
- V : Set E，满足 `lowerTrace K s ⊆ interior V`。

结论：存在 c : OpenPartialHomeomorph (Fin 4 → ℝ) E，使得
1. c.source = univ，且 c.target = st°(centroid s, sd K)；
2. c(SidePair × closedBall(0, 1/2)) = derivedNeighborhoodCell K s；
3. c(sideBoundary × closedBall(0, 1/2)) = lowerTrace K s；
4. 对所有满足 sideBoundary b 且 ‖z‖ ≤ 5 的 (b,z)，c(b,z) ∈ V；
5. c(Source2) ⊆ cell(s) ∪ ⋃_{t⊋s} cell(t)；
6. 对每个 t ≠ s 且 dim t ≤ 2，c(Source2) ∩ cell(t) ⊆ lowerTrace K s。

坐标一律通过 `indexTwoCoordinates` 读取。

**消费者**：`exists_actual_indexTwo_handle_step`。
- 第 1、2 条加上 |K| ⊆ U，给出 c 与 hcU。
- 第 4 条就是 hattach。
- 第 5、6 条加上 E–K (3)，给出 hD。
- P1 的余量保证 V⁺ := (V ∖ c(SidePair × {1 < ‖z‖ ≤ 4})) ∪ c(int SidePair × ball(0,1)) 是 D′ ∪ A 的邻域，可以直接用于下一个胞。

**必要条件与构造方式的区分。**
- 对消费者来说，必要的只有这些：
  - 一张源包含 5-立方体的开卡；
  - hcU、hattach、hD；
  - A 位于恒等区域之内，并留有余量。
- 开星/锥只是其中一种构造方式。它不必在字面上延拓 `IndexTwoDerivedPair` 的映射，尽管 (a) 表明它可以做到。
- E–K 自己用的是另一种方式：性质 (b) 加上 ∂A 的外侧领口。

## 2. 总体方向：唯一最高优先的缺失规格

**[推] 这些分工都在消费真实输入。**
- **S2**：E–K 的有限拼接 ⇒ 5.1(1)（M ⊆ ℝ⁴ 开）⇒ Lashof p.319 Proposition ⇒ Theorem C。
- **Casson**：ZeroFraming 是框架识别的必要部件。
- **10.3**：slab 乘积与临界穿越是 Morse/柄结构层。

我没有发现哪项分工与原题无关。

**唯一最高优先的缺失规格：Lashof Theorem B（柄情形）的 Lean 契约。**

E–K 这一支正在逼近 Theorem C，而 Theorem C 在 S2 路线上唯一的已发表消费者就是 Theorem B。

依据：
- [源] Theorem B 的原文与用途：
  - p.296：限制映射 𝓘(M,Q) → 𝓘(X,Q) 是 Kan fibration。对象是 X 邻域上正则 k-isotopy 的芽。
  - p.311：“The proof of Theorem B will depend on Lees' Extension Theorem”。
  - p.312：Theorem C 针对 k-isotopy h: Iᵏ×U → Iᵏ×M；同页的 Lemma 把 Thm B 约化到 M = D^p×D^{n−p}、X = ∂、p < n。
  - pp.320–321：Theorem C 由 Proposition 对 k 归纳得到。
- [源] 正则族的定义（pp.291–292）：要求是总参数积上的局部同胚。
- [源] 当前 E–K 的产出是单参数的 Ψ : C(P×I, C(U,X))，作用在 `FixedGlobalEmbeddings` 上（HandleRawEntry 最终定理）。
- [源，检索结果] 在 `research` 与 `stable435/formal` 中，我没有找到 Thm B、正则 k-同伦芽、Kan 限制这类声明。命中的只有无关的 core_reembedding 和三维 audit 文件。这只是检索结果，不能证明不存在。

**[推] 为什么它排第一。**
- Thm B 的确切形式决定了 Theorem C 必须输出什么：
  - 参数形状用 Iᵏ 还是 Δᵏ；
  - 取 X 邻域上的芽；
  - “正则”是否要求总积为局部同胚；
  - Kan 条件用 horn filling，还是用 (Iᵏ, ∂Iᵏ) 的相对提升。
- 如果不先钉住这些，五指标全局消费者完成后，C 有可能以不可直接使用的形式产出。
- 012 的 O2（Kan / 同伦层）和 pp.297–303 的柄体归纳会一直没有 owner。

**建议。**
- 只先写出 Thm B 柄情形的精确 Lean 陈述与它对 Theorem C 的需求清单，不必立刻证明。
- 它的直接生产者是 Theorem C（k-参数版）。

**次要备注（不算第二项）。** 10.3 与 Theorem 1.1 之间的接口还没有规格。
- [源] Freedman p.435 原文：“the smooth structure necessary for the construction of Casson handles and the consequent application of Theorem 1.1”；p.436 是 Lemma 10.1，p.437 是 Theorem 10.1（Whitney towers）。
- [源] 我在 proper 分支的 HANDOFF 中检索 Casson / Whitney / 10.3，没有找到对应接口。
- 这一项紧迫性较低，因为 Theorem 1.1 还远。

## 3. Casson 剩余组合（有界核查，只依据请求中的描述）

- **[推] 方向正确。**
  - 圆盘以**同一个**平行线为边界，与**同一个**核心相交，同调在核心补集中计算。这与 014 C 的“交换角色”方案一致，不需要 H₁(S³∖C) ≅ ℤ。
  - “kill the longitude that extends over the small disk”的理由成立：只要取的半径足够小，使 G(B(p_k)) 落在管的坐标域内，θ∘G 就能延拓到 B(p_k) 上，于是边界小圈的 longitude 分量为 0。
  - 法向坐标的绕数等于 ε_k，两正两负，总和为 0。
- **[推] 需要核对的一个定义域问题（我没有发现错误）。**
  - 要把四个法向坐标都与**一条公共**子午线比较，需要一根覆盖**整条**核心的管：在 tube∖C ≅ S¹×(D²∖0) 中，不同 θ 处的子午线彼此同伦。
  - 如果只用每个交点附近的局部管，还需要另外沿核心连接各点的论证。
  - [未核] resume-003 的 `SignedClaspTube` 是否覆盖整条核心。
- 我没有读 resume-006/007 的源码，因此不对其符号或补集给出“无错”的保证。

## 未做 / 未核实（汇总）

- 没有编译。没有读的部分：
  - DualCell* 系列与 `NonemptyIndexTwoExample`；
  - `derivedNeighborhoodCell` 的定义体；
  - proper 分支 resume-006 的源码；
  - Casson resume-006/007 的源码。
- 待主控复核的关键推断：
  - (a) recombine 在开锥上是双射，其中反方向的面判据未核；
  - (b) 上因子识别是否保持边界；
  - P1 的余量论证；
  - P3 的包含关系；
  - 第 2 节的优先级判断。
