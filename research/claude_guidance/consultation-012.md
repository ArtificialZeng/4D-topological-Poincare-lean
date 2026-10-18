# Consultation 012 — S2 原始证明、Edwards–Kirby 依赖与当前分工（有界审阅）

日期 2026-10-18。Opus 5.5 最高思考，fast 关闭。只写本文件，未改 Lean、状态文件或旧审阅。未重新编译，未重审 S1。不给完成度百分比，不做路线选择。

**时点说明。** 本审阅依据约 03:05 前读到的文件。写作期间用户转告了三项新进展，我没有审，只作记录：
- 主线 583 模块、13,470 常量，default 5,389 jobs 通过；
- initial-face 提升 4 源已独审并集成；
- 任意 n/sign 的实际 corrected finite marked pair 已在 `FiniteMarkedPair.lean` 关闭，并独审通过（`final-pair-independent/`）。

§3.2 的 Casson 评估写于该关闭之前，只评估方法与原文是否一致。

**页码约定。** Aarhus OCR 中 sheet `21.k` 对应印刷 p.(282+k)，页码印在页底。我目视了 `aarhus_p297.png`（21.15/297）与 `aarhus_p308.png`（21.26/308）来核对。REPORT 写的“Lees 定理在 p.297”是对的。下文 “OCR n” 指 `open_smoothing_source/sources/lashof_aarhus1970_pp282_355.txt` 的行号。

## 0. 结论

1. **Q1 匹配。** `ActualPunctureOpenImmersionInput` 是 Lees 定理（p.297）在 X=∅、Q=ℝ⁴ 时由 π₀ 满射得出的存在性推论。它的前提不强于原文，结论严格更弱。前提已由 S1 seed 实际供给，因此不是空洞命题。条件消费者链是正确的。S2 仍未证。
2. **Q2 依赖。** 本路线有一条显式依赖链：p.305 step 4 → Theorem B（Ch.3，pp.310–317）→ Theorem C（p.312）→ Ch.4（p.318）→ E–K Main Theorem（[1]，p.322）。E–K 在其中只作黑箱。Theorem A 不经过 E–K。
   - 仓库内已核的两条 m=4 开流形证明，都显式消费“多参数 TOP 同痕延拓 / 相对局部可缩”。
   - 这个陈述的来源可以在 E–K 与 Černavskiĭ 之间替换，但**陈述本身未见可省**。
   - 这不等于“所有 S2 证明都必须用 E–K”。
3. **Q3 分工。** 微丛侧与 Casson 侧都在消费真实的深输入，未发现路线性错误，不需要另起捷径。至多三项建议见 §4：
   - O1：E–K/Thm C 的归属与原文锁定；
   - O2：同伦论基础设施；
   - O3：一般情形的全局化，以及 p.308 的未证断言。

## 1. Q1：原文与当前输入

已核事实：
- **Lees 定理（p.297，OCR 445–456；已目视 PNG）。**
  - 设定：Mᵐ、Qᵐ 无边；X 是 M 的闭子集，“as above (possibly empty)”；g 是 X 的某邻域到 Q 的 immersion。
  - 结论：d: 𝓘_g(M,Q) → R_dg(M,Q) 是同伦等价。
  - “as above” 指 p.296（OCR 431–433）的条件：X 紧或为闭局部平坦子流形，且 M−X 的每个分支闭包非紧。
- **X=∅ 时的特化。**
  - 条件化为“M 无紧分支”。实际输入要求 `ConnectedSpace` 与 `NoncompactSpace`，二者合起来蕴含该条件。
  - 一般情形（p.304，OCR 677–700）使用局部有限的可数坐标覆盖，对应 `SecondCountableTopology` 与 `MetrizableSpace`。KS Annex 3 Thm 4.1 也写作 “open (metrizable)”（KS txt 12765–12767）。
  - 这些前提由 `exists_actual_puncture_smoothing_of_open_immersion h p realize`（OpenImmersionConsumer.lean:54）从原 h、p 供给。
- **形式侧。**
  - R(M,Q) 的 0-单形是覆盖某个 f 的微丛映射 τM → τQ。
  - 实际前提是 `GermEquiv (actualPunctureTangent p) (pullback τℝ⁴ f)`，由 S1 的 BMR 经 `toPullbackGermEquiv`（FormalImmersionPullback.lean:21,36）实际构造。
  - 两者是同一数据的两种表述：与标准映射 f*η → η 复合即可互换。
  - 实现 `realize` 时需要反方向的小桥（GermEquiv ⇒ 覆盖 f 的 BMR），这不是深输入。**未核实**：库中是否已有现成声明。
- **结论的弱化。**
  - π₀ 满射给出一个 immersion g，以及 dg 与给定形式数据之间的同伦。
  - Lean 只取 `∃ g, IsLocalHomeomorph g`：不要求 g=f，不要求 proper、单射或满射，也丢掉了同伦。等维 immersion 就是局部同胚。
  - 消费者（:36 起）只用 f = const 0，并且只用 g 的存在性。
- **平滑化。** `LocalHomeomorphSmoothing.exists_euclidean_smooth_structure` 使用 étale atlas，其转移映射在 ℝ⁴ 中为恒等，从而绕开了 Lashof Part II。这在数学上正确，且拓扑不变。
- **冻结。** 三个源文件的 sha256 前缀 7781b7c2…、abd12c2b…、fb7b2f28… 与 `SOURCE_FREEZE.json` 一致。

另有一点需要写清（不是错误）：“只需要 π₀ 满射”并不意味着证明可以停在 π₀ 层面。原因有四：
- p.299 step 1(b) 要用覆盖同伦定理；
- p.301 起（OCR 571–607）的 step 2 用两条 fibration，由底空间与全空间的同伦等价推出纤维的同伦等价；
- p.306 的 Phillips 引理（OCR 749–770）要求 d₁、d₂ 都是 h.e.；
- p.309（OCR 866–867）的 “d_* is an epimorphism on homotopy” 是对所有 π_p 而言的。

详见 O2。

## 2. Q2：Edwards–Kirby 在本路线中的依赖

**按原页列出的显式依赖：**
- p.305（OCR 740–747），一般情形 step 4：“use Theorems A and B for a handle and its boundary and the following lemma (see Phillips [6] Appendix)”。
- p.301 起（OCR 588–607），handle-body step 2：两个 fibration “satisfy the hypothesis of Theorem B … provided k<m”。
- p.311（OCR 944）：“The proof of Theorem B will depend on Lees' Extension Theorem”。
- p.312（OCR 947–962），Theorem C：k-isotopy h: Δᵏ×U → Δᵏ×M 可延拓为紧支撑的 ambient k-isotopy，且在 C 附近与 h 一致。其 Corollary：可以取为在 V 外固定。
- p.312–313，Lemma：Thm B 可约化到 M 为柄 D^p×D^{n−p}、X 为其边界、p<n 的情形。其证明写道 “coordinate neigh by coordinate neigh … handle by handle. We may omit top dimensional handles as before”。p.317（OCR 1124）：“This is where we need p<n”。
- p.318（OCR 1142–1165），Ch.4：“Kirby and Edwards [1] have written up the isotopy extension theorem for 1-isotopies. Since the k-isotopy theorem follows easily from the main theorem of their paper …”。随后给出 Main Theorem of [1] 的陈述，**没有证明**：I(U;M) 中 i 的某邻域 S 可形变进 I(U;C;M)，在 C 的某紧邻域之外不动，且 i 保持固定。
- p.322（OCR 1290–1291）：[1] 是 E–K 的 mimeo。KS 书目给出其发表版 Ann. of Math. 93 (1971) 63–88（KS txt 14204–14205；Annex 3 书目 [17]，txt 13790–13791）。

因此依赖链为：S2-via-Lashof ⇒ Thm B ⇒ Thm C ⇒ E–K Main Theorem。Thm A 的证明（p.296，OCR 419–429）只用微丛覆盖同伦定理，不经过 E–K。

**torus trick。** Lashof 原文没有提到它。仓库中把 E–K 与 torus trick 连起来的原文是 Freedman p.420（txt 2625–2628）：MSP 的证明 “uses the Edwards–Kirby [20] results … and hence, ultimately, the torus trick”。p.413（txt 2357）也有同样的说法。所以如果 Thm C 按 Lashof Ch.4 由 E–K 推出，本路线就间接依赖 torus trick。**未核实**：E–K 原文不在仓库中，其内部证明细节我没有读。

**尚未证明可省、或可替换的部分：**
- **来源可替换，陈述未见可省。**
  - KS txt 1061 在讲 Homeo(M) 的局部可缩时同时引用 [Ce] 与 [EK]。
  - KS Annex 3 §4（txt 12779–12781）说明另一条证明（Gromov 程序）所需的 micro-gibki “follows quickly from the TOP isotopy extension theorem (many-parameter version) or the relative local contractibility theorem of [10][17]”。其中 [10] 为 Černavskiĭ 的 Doklady 1968，[11] 为其 Mat. Sb. 79 (1969) 307–356 版（txt 13772–13780）。
  - 因此仓库内已核的两条 m=4 开情形证明——Lashof 的证明，以及 Siebenmann 所述的 Gromov 程序（Thm 4.1/4.4，txt 12764–12831）——**都**消费这一陈述。
  - **未核实**：Černavskiĭ 的论文能否直接给出 p.318 所用的相对嵌入空间形变形式（原文不在仓库）；我未读过的路线（如 FQ）是否能绕开它。
  - 不能据此宣称“所有 S2 证明都必须用 E–K”。
- **需求形状可以缩小，但内容不会消失。** 由 p.312–313 的约化与 Corollary，Thm C 只需在坐标卡内使用：M 取 ℝ⁴ 的开子集，C 为紧集（柄），带 k 个参数，紧支撑。这样省去了 E–K 中的流形全局化步骤，但 ℝⁿ 上的局部内容（即 E–K 的核心）不变。
- **Freedman fn 13 的作用域。** fn 13（p.412，txt 2326–2329）只说相对版 9.1 “would eliminate the need for Corollary 7.1 or its parent theorem”，作用域是 Thm 1.1 的 Casson 装配。它对 S2 没有任何断言；而且 Freedman 自己的 MSP（p.420）也依赖 E–K。

## 3. Q3：当前分工

**3.1 微丛侧（消费真实需求）。**
- 顶层取 X=∅ 并不能消掉 Thm A。p.299 step 1(b)、p.301 起的 step 2–3、p.305 step 4 都在内部使用 Thm A，相对集合是柄及其边界。
- 原文 Thm A（p.295，OCR 394–415）只针对**同维闭局部平坦子流形 M′**，而不是任意闭集 X。
- 其证明（p.296）需要两样东西：一个在 Λ×M ∪ Δᵏ×U₁ 上为恒等的形变（U₁ 为闭领口），以及覆盖同伦定理。
- 所以 Kan fibration 需要的正是“在同伦静止处，提升也静止”的相对形式。带领口的 codim-0 情形就足够了。
- `exists_initialFace_homotopyLift`（我读时尚在进行中）的形状与带初值的覆盖同伦定理一致，其 docstring 也自认不是完整的相对 A。这与原文一致。
- 用户告知这 4 个源文件已独审并集成，我没有审。

**3.2 Casson 侧（消费真实需求；本评估写于其关闭之前）。**

原文依据：
- Freedman p.393（txt 1559–1564）：顶点的 kink 数等于出边数，因此允许任意有限分支。
- p.394 fn 8（txt 1608–1612）：零标架是唯一使 (k ∪ H₁ ∪ … ∪ H_n, ∂⁻k) 成为 (B⁴, 未打结实心环) 的标架。这要求同一个 parent 的全部 n 个生成元同时填满，正是 `exists_arbitrary_finite_corrected_marked_pair` 的对象。

我读到的方法由以下几部分组成：
- `exists_marked_pair_zero` 与 `exists_marked_pair_one`（FiniteMarkedPairBase.lean:74,86）。
- host 去孔分解：`host_blocks_cover`、`host_overlap_radius`、`disjoint_filledBlocks`、`filledHost_interface`、`isClosedEmbedding_filledBlock`。
- 任意半径的单 kink 标记对（ArbitraryRadiusMarkedPair，sha b315fc63…）。
- host 法向相位：
  - 每个孔周围的绕数为 ∓2（`phaseExponent`），即单 kink 修正的逆；
  - 外圈处等于 n-kink 修正相位的逆（`hostPhase_outer`）；
  - 其余中心的因子在整个局部盘上非零，可以吸收进标准 bidisk 的法向旋转。

这与 fn 8 的标架算术一致：总修正绕数被局部化到各个孔上，外圈绕数等于各孔之和。

我只读了报告与声明头，没有读证明。未发现前提遗漏。用户告知该定理已在 FiniteMarkedPair.lean 关闭并通过独审，我没有审。NEXT_DEEP_INPUT_REVIEW 自己列出的后续义务（C0 与光滑 Whitehead 的识别、5.1 relative mitosis、pp.399–403 的 design、§6 holes/gaps）原文依据正确，这里不重复。

## 4. 至多三项可执行建议

**O1 — 为 Thm B → Thm C → E–K 指派 owner，并锁定 E–K 原文。**
- 依据：p.311、p.312、p.318、p.322。
- 当前分工只列出了 Thm A（微丛侧）与 Casson 侧。B、C、E–K 位于 S2 的存在性路径上，却都没有 owner。E–K 是这条路线上最深的单项，而其原文不在仓库中。
- 建议：
  - 照 Milnor 与 Lashof 的做法锁定 E–K（Ann. Math. 93, 63–88）；可同时锁定 Černavskiĭ Mat. Sb. 79。
  - 先把 p.318 的 Main Theorem 冻结为精确的 Lean 形状；M 取 ℝ⁴ 的开子集即可（见 §2）。
  - 然后由主控决定从哪一个来源去证明它。
- 在锁定之前，S2 的剩余工作量无法估计。

**O2 — 同伦论基础设施（即使只需要存在性）。**
- 依据：p.301 起由 base/total 的 h.e. 推出 fiber 的 h.e.；p.306 的 Phillips 引理；p.309 对所有 π_p 的论述。
- 本地 Mathlib（`formal435/.lake/packages/mathlib`，rev c55e6e78）按名称检索，**找到的**有：
  - `SSet.KanComplex`（KanComplex.lean:41，即 `IsFibrant` 的缩写）；
  - fibration 定义为对 horn 的 RLP（CategoryWithFibrations.lean:81）；
  - `PtSimplex.RelStruct/MulStruct`，文件头写着 “will be used in the definition of homotopy groups of Kan complexes”；
  - `SSet.π₀` 与 `SSet.Homotopy`。
- **未检索到**：Kan 复形的同伦群，以及纤维化的长正合列。拓扑侧只有 `HomotopyGroup.Pi`。这只是检索结果，不是不存在性定理。
- 建议在开始 Thm B 之前，先决定采用哪种表述：
  - 在 SSet 中补齐长正合列与五引理；或者
  - 把 h.e. 改写为“对每个 p，(Dᵖ,∂Dᵖ) 上的相对提升至同伦”。Phillips 引理本身就是这种形式。
- 若采用后者，必须覆盖所有 p，不能只做 p=0。

**O3 — 一般情形的全局化（pp.304–309），以及 p.308 的未证断言。**
- 这部分包括：
  - 在坐标卡内取紧 PL 邻域、导出邻域，并按维数递增加柄（p.304–305）；
  - 把每个顶维柄的小盘 P_j 用 proper path 连到无穷远（p.307）；
  - p.308 step 7：dim ≥ 3 时取互不相交的局部平坦路径与互不相交的平凡法管 ≅ Hᵐ，并同时推离。这一步原文仅作断言，没有证明。
- Thm B 的约化（p.313）也用到 “omit top dimensional handles as before”，但在那里 M 已经位于一个卡内。
- **未核实**：在 TOP 4 维中，沿一条穿过多个卡的射线拼接法管，在换卡处能否初等地完成；原文没有处理这一点。
- 供主控判断的特化（这不是新路线，仍需证明，**未核实**）：
  - 本题中 P = M∖{p} 有一个欧氏 end 卡，即 p 的坐标球去掉中心。
  - 无穷多个 P_j 可以在这一个卡内，用直射线与直管推向 p。
  - 紧部分只有有限个 P_j，可以通过有限次卡内紧支撑推移移入 end 卡。
  - 这样可以避免跨卡的法管。
- 建议：把“可数个离散小盘可同痕推离”冻结为精确的 Lean 形状，并指派 owner。

## 5. 对我旧记录的更正（不改原文件）

- **C1**：我在第四次审计中说“torus trick 被消掉了”，范围过宽。这只对 Thm 1.1 装配中的 Cor 7.1 成立（fn 13，p.412）。S2-Lashof 路线显式依赖 E–K（p.318），Freedman 自己的 MSP 同样依赖（p.420）。
- **C2**：consultation-011.md:118 的 “KS 1977 Annex C” 应改为 **Annex 3**（Siebenmann，ICM 1970 重印；KS txt 104）。同一文件 G2（:106）关于 Gromov 程序的条目应补充一句：其 micro-gibki 同样来自多参数 TOP 同痕延拓 [10][17]（txt 12779–12781）。
- **C3**：准备本审阅时，我一度把页码换算写成 281+k。这只出现在工作笔记里，没有落盘，现已按 PNG 改为 282+k。另外：“where we need p<n” 在 p.317，参考文献在 p.322，Part II 从 p.323 开始。

## 6. 未做 / 未核实汇总

- **未做：**
  - 没有重新编译。
  - 没有审 583 模块主线、initial-face 4 源、`FiniteMarkedPair.lean` 与 `final-pair-independent/`。
  - 没有读 AMS 1971 全文。
  - E–K、Černavskiĭ、Phillips、Haefliger–Poenaru 的原文都不在仓库中。
- **未核实：**
  - GermEquiv⇒BMR 的反向桥是否已存在；
  - Černavskiĭ 能否以精确形式替代 E–K；
  - 跨卡法管能否初等完成；
  - end 卡特化是否可行。
