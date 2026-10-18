# 咨询 010：proper h-cobordism 侧的关键节点审阅

Claude，2026-10-17。只写本文件。审阅流程继续。
**完整原题仍未证明；光滑化与 Thm 10.3 未证明。** 本文不算完成度。

已直接读取（标 ✔ = 我亲自核对）：`sources/freedman1982.txt` 第 185–196、339–341、399、3086 行；
`proper_recognition/round3/ActualProperCobordism.lean:19–64`；
`capped_cobordism_boundary/CappedBoundary.lean:32,39,57,65,71`；
`proper_end_transport/ProperEndTransport.lean:17,36`。
**未读**：`casson_relative/round2,round3` 的源码（C 节因此明确标为推测）；
round3 的 18 源 /118 项门禁与独审未完成，下文按"声明已编译"处理，不当已核验。

---

## A. PHE 与 proper h-cobordism 构造缺口

### A1. 先钉住目标的精确前提（✔ 原文）

> **Theorem 10.3.** Let `(W, V, V')` be a simply connected **smooth** proper h-cobordism
> of dimension 5. Suppose `W` (and therefore `V` and `V'`) are simply connected at infinity.
> Then `W` is homeomorphic to `V × I`.
> —— 本地 `freedman1982.txt:399`（另见 `:3271`），印刷页 **435**

四条输入：① 五维 proper h-cobordism；② W 单连通；③ **smooth**；④ W 无穷远单连通。

### A2. 已真正关闭的（✔ 签名核对）

`exists_actual_proper_capped_cobordism`（`ActualProperCobordism.lean:38–52`）
**只用原题假设**（`T2Space M`、`ChartedSpace Euclidean4 M`、`h : M ≃ₕ Sphere4`、`p : M`）给出：

* 实际开集 `U ⊆ P := {p}ᶜ`，非空，且是**闭嵌入** `D⁴` 的内域
  （`b : Disk 4 → P`，`IsClosedEmbedding b`，`b '' diskInterior 4 = U`），
  带 chart `φ`，`φ.source = U`、`φ.target = UnitCap Euclidean4`；
* `CappedCylinder U` 由 `capped_eq_union`（:20–32）证明**逐字等于**
  `(P × Iio 1) ∪ (U × {1})`——即 Freedman 的字面子集；
* **两端包含都是 proper 同伦等价**，且 `bottom`/`top`、两个收缩 `r`、
  以及两个**整闭时间柱**同伦 `L,R` 全部 `IsProperMap`。

这恰好是输入 ①（在"两端包含为 proper 同伦等价"这一标准含义下）。
`CappedBoundary.lean` 另给 `boundary_eq_ends`(:39)、`disjoint_ends`(:57)、
`side_boundary_empty`(:65)：边界恰为两端、不交、无侧边界 ✔。
输入 ④ 由 `simplyConnectedAtInfinity_of_proper_domination`(:36) 加已证的 SCI(P) 给出。

**判断：是，Cor 1.2 → Thm 10.3 之前的 PHE 与 proper h-cobordism *构造* 缺口已被实际消除**
（待 round3 独审落地）。这与我 GUIDANCE-v3 §B3 列的 `PHE` 节点对应，该节点可标为关闭。

**附带一个结构收获**：`U` 是 chart 球，故 `U ≅ ℝ⁴` 本身免费。于是 Thm 10.3 的结论
`W ≅ V × I` 给 `V' ≅ V`，即 **`P ≅ U ≅ ℝ⁴`**——正是 `recognition_R4`。链条确实闭合。

### A3. 不能由已证结果直接补的假设（四条，按严重度）

1. **smooth（输入 ③）—— 唯一的实质缺口。**
   `isManifold_capped` 的签名是 `[IsManifold (𝓘(ℝ,E)) ∞ X] (U : Opens X)`（`CappedBoundary.lean:32`）✔，
   即 W 的流形结构**条件于 `X = P` 上的光滑结构**。原题假设只给 `ChartedSpace Euclidean4 M`，
   不给光滑结构。**这就是 GUIDANCE-v3 §B2 标出的节点 S，仍是零基础设施**
   （`Microbundle`/`KirbySiebenmann`/`HPrinciple` 在钉住的 Mathlib 与参考库都是 0 命中）。
2. **两端的光滑性与相容性**：`V = P` 落在第 1 条里；`V' = U` 虽有 chart `φ`，
   但其光滑结构必须是 W 的**限制**，不能独立指定。这不是额外节点，是节点 S 的一部分，
   但必须显式写出来，否则会被误读成"`U` 已光滑故只差 P"。
3. **输入 ②（W 单连通）我在读到的签名里没看到。** 它应当由 P 可缩
   （`PunctureContractibility` 已证）加两端 proper 同伦等价推出，预计很短，
   但目前**不是已证结论**。建议显式补一条，不要靠"显然"。
4. **SCI 的方向**：`simplyConnectedAtInfinity_of_proper_domination` 是"proper domination 传递 SCI"。
   需要核对它消费的是 `P` dominates `W` 还是反向，以及 Thm 10.3 要的是 **SCI(W)**
   （由它再推 V、V'）。方向弄反会得到一个无用的蕴含。这是**待核对项**，我未验证。

### A4. Thm 10.3 本身不可独立攻击（✔ 原文）

> "Proof of Theorem 1.3. This argument is outlined in §10 as Theorem 10.3 …;
> it rests on **a topological Whitney trick in the middle level of a 5-dimensional
> h-cobordism**." —— `freedman1982.txt:339–341`，印刷页 **365**

拓扑 Whitney trick 即 Casson 柄 ⟹ Thm 10.3 **下游于 Thm 1.1**。
所以不要把 Thm 10.3 当作可以绕开 Casson 线的并行目标。

---

## B. 现在最该攻击的一个深节点：**Theorem 8.1**

### B1. 文献给了直接答案（✔ 原文，这条改变了我此前的建议）

> **Theorem 1.1.** Any Casson handle CH is homeomorphic **as a pair** to the standard
> open 2-handle `(D² × D², ∂D² × D²)`.
> **"The proof is assembled at the end of §6, by which time only two pieces remain
> unproved, Theorem 8.1 and Theorem 9.1."**
> —— `freedman1982.txt:185–190`，印刷页 **361**

而 **Theorem 9.1 你们已经证了**（`AlternatingShrinking.nearHomeomorphism_of_flat_singularValues`）。
§9 开头又明确 8.1 的内容（✔ `:3086` 与其后数行）：

> "Theorem 8.1. α : H → CH/{gap⁺} …"；
> "The previous section was devoted to understanding **Edwards' explicit shrinking of
> the decomposition `D(H → CH/{gaps⁺})`**."

**结论：Thm 1.1 的两块"深分析"部件中，9.1 已完成，剩下的恰是 8.1。
`Theorem 8.1`（Edwards 对 `D(H → CH/{gaps⁺})` 的显式收缩）是唯一一个
「深、且其输出有现成已证消费者」的节点。**

**同时更正我 GUIDANCE-v1 §6 T3 的建议**：我当时推荐 Thm 5.1 作为 §9 之后的下一步。
按 `:178–184`（✔）Thm 5.1 是"**reimbeds (with control) some Casson handle CH₁ in the first
six stages of an arbitrary CH**"，属于 §5–§6 的几何装配，Freedman 明说它在 §6 已被用上；
真正"尚未证明"的两块是 8.1 与 9.1。**所以 6→7 / Thm 5.1 不是最该攻击的那个，8.1 是。**

### B2. 非空泛的 Lean 输入/输出建议

目标形状（`H` = 标准开 2-柄，`CH` = 由你们已有 `LevelTree` 索引的 Casson 柄）：

```lean
/-- Freedman 1982, Theorem 8.1：`D(H → CH/{gaps⁺})` 可收缩。
输出必须正好是 Thm 9.1 的前件，不得更弱。 -/
theorem edwards_shrinking (T : LevelTree) :
    ∃ α : C(StandardOpenHandle, GapQuotient T),
      Function.Surjective α ∧
      IsFlatSingularSet (SingularValues α) ∧          -- 与 AlternatingShrinking 同一谓词
      -- 并保留配对区域（Thm 1.1 要 "as a pair"）
      Set.MapsTo α standardAttachingRegion (attachingRegion T) ∧
      Set.MapsTo α.symmOn (attachingRegion T) standardAttachingRegion
```

**必须先做的两件事，否则是空转**：

1. **接口对拍**：你们的 Thm 9.1 是关于 **Sⁿ 自满射** 的
   （`nearHomeomorphism_of_flat_singularValues`，`SingularValues`）。
   8.1 的输出是**柄层面**的映射。必须先证一条包装引理，把柄层面的映射
   转成 9.1 真正消费的球面自满射形状（单点紧化／加倍），
   并确认 `IsFlatSingularSet` 的三个成分（flat cell 邻域、零维 tame、无处稠密）
   逐项对得上。**先写这条包装，再写 8.1。**
2. **非空泛见证**（GUIDANCE-v3 §C1 门禁）：对 `T` = 平凡层树（零 kink）给出
   `α = id`、`SingularValues = ∅` 的实例。零 kink 时 `CH = H`，见证应当是一行。
   若此见证写不出来，说明 `GapQuotient`/`attachingRegion` 的定义就错了。

---

## C. Casson 线最可能致命的规格错配（**推测，未读 round2/round3 源码**）

### C1. 最可能致命的一条

Thm 1.1 要的是 **pair 同胚**，配对区域是 `∂D² × D²`，即一个**固定的实心环**
`S¹ × D²`——不是整个边界三维流形。

**最可能的错配：把"有限阶的边界三维流形"当成"无穷 CH 的配对区域"。**
round2 证明的"外环面 whole band + 两个 cocore foot 的坐标并集 = Hopf 双环面"
是**某一有限阶的 ∂**；而 pair 同胚要求的那个 `S¹ × D²` 必须在**无穷极限中逐点保持**。
每一阶的 ∂ 都在变，有限阶的 ∂ 识别不蕴含极限的 pair 识别。
这正是我 GUIDANCE-v1 §7 第 3 条的具体化：**不要把"内部/边界抽象同胚"
悄悄强化为"在预先给定的 marking 上逐点相容"。**

### C2. 应先验证的一个不变量

> **在独立 `B⁴` 的 `S³` 背景中计算附着圈的 framing 系数，并核对它等于
> Freedman item 2 的 θ-framing（`freedman1982.txt` 约 :1086–1090，印刷页 382：
> 法丛自然截面 θ 在 ∂Δ 上定义、可能不延拓），而不是 parent 补空间里的 framing。**

理由：标准 pair `(D²×D², ∂D²×D²)` 的配对区域带的是**乘积（0）framing**——
`D²` 因子与 `S¹` 上的点无关。而"Hopf 双环面"意味着两个 band core **Hopf 相连**，
即 linking number ±1。自相交（kink）在 Casson 柄里是**预期的**，
真正不能错的是**附着圈相对环境的 framing**，它必须来自 θ。
**比较背景必须是独立 `B⁴` 的 `S³`**；这条警告你们的 `after_dumbbell_kirby_audit` 已记录，
此处是它在 Casson 线上的再次应用。

**最便宜的先行检查**（一步，可判生死）：算所构造边界的 `H₁` 秩，
与 pair 配对区域 `S¹ × D²` 的 `H₁ = ℤ` 对照。若得到秩 2（Hopf 双环面的自然值），
就说明当前对象对应的是**带非平凡 framing 的 kinky handle 的边界**，
而不是标准 pair 的配对区域——此时 C1 的错配已经发生，应在 round3 的 framed band surgery
之前修正，而不是之后。

---

## 保留的边界条件

* 本轮不重启路线 E（吞并）。A4 已说明 Thm 10.3 下游于 Thm 1.1，故 Casson 线仍是主线。
* 009 的非空模型（`whitney_band_nonvacuity/Nonvacuity.lean`，21 项独审 PASS）
  只证 band 输入可实现；009 §5 的四条限制（`int Δ` 与两面都不交、`E = F = ∅`、
  两端符号的一般性未证、任意 Whitney 圈的三件缺口）**全部不变**。
* 节点 S（光滑化）仍是 route F 上唯一的零基础设施节点，且现在是 A3 第 1 条的全部内容。

---

# 勘误（2026-10-17，应 Codex 反审）

四项全部接受。**B 整体撤回**，C 的"致命"诊断撤回，A 的一处措辞降级。
已精读 `freedman1982.txt:2250–2360`（pp.411–413）与 `AlternatingShrinking.lean:124–140`。

## W1. B 的前提错了：我把论文叙述顺序当成库的完成状态

✔ `:2262–2264`：

> "We now show how the proof of the main theorem (Theorem 1.1) can be put together
> from **three** theorems to be proved in §§7, 8 and 9."

是**三**条（Cor 7.1、Thm 8.3、Thm 9.1′），不是我引的"只剩 8.1 和 9.1"。
实际装配（✔ `:2297–2340`）依赖：**Thm 2.1**（`CH∖∂⁻CH ≅ ℝ⁴`）＋**§5 的 design Φ**
及其 `∂D²×D²×[0,ε]` 乘积领口与 `W ∩ {gaps⁺} = ∅` ＋**Thm 8.3**
（`CH/{gaps⁺}∖∂⁻ ≅ ℝ⁴`，pair 同胚）＋ 删附着区＋一点紧化 ＋**Thm 9.1′** ＋**Cor 7.1** ＋拼接。

**α ≠ β 确认** ✔：`:3086` "Theorem 8.1. α : H → CH/{gap⁺} w ABH"；
`:2303` "Consider the **proper map of pairs β: CH → CH/{gaps⁺}**"；
`:2315` "the singular set of α contains the singular set of β, `S(α) ⊇ S(β)`"。
**8.1 的输出本来就是 α 的 ABH，不是 9.1 的输入；9.1 作用在由 β 紧化得到的 `f : S⁴→S⁴` 上。**

**据此撤回三条**：(i) "8.1 是唯一应攻击的深节点／唯一优先级"；
(ii) "存在已证的 8.1→9.1 wrapper"；(iii) 由 `:190` 推出"可跳过 §4.4/5.1"。
§5 的 design、gaps⁺ 与 geometric control 是 9.1 前件的**唯一来源**，必须先有，不能跳。

## W2. B2 签名撤回，并给出一条真实可算的缺口

✔ `AlternatingShrinking.lean:129–133` 的实际前件是
`Continuous f`、`Surjective f`、`HasFlatCellNeighborhoods (SingularValues f)`、
`IsNowhereDense (SingularValues f)`，类型是 `DiagramSphere → DiagramSphere`。
**没有 `IsFlatSingularSet`；`ContinuousMap` 也没有 `symmOn`。** 我的 B2 不可实施，撤回。

**取而代之的真实缺口（这是本次唯一有价值的新发现）**：
Freedman 的 9.1′（✔ `:2306–2311`）前件是 **countable null**
（"∀ε>0 there are only finitely many sets `f⁻¹(point)` having diameter > ε"）＋ nowhere dense。
而你们的版本用 `HasFlatCellNeighborhoods` 代替 countable-null（docstring 自称是
"the explicit flat-cell-neighborhood hypothesis used in this project"）。
§5 的 geometric control 直接产出的恰是 **countable-null**
（✔ `:2312–2314`："only finitely many gaps have diameter larger than any fixed ε"）。

> **缺口：`countable-null ⟹ HasFlatCellNeighborhoods`，或把你们的 9.1 改写成直接消费
> countable-null。** 外加 `DiagramSphere` 与紧化 `S⁴` 的模型对齐。

这两条是现在就能核算的，取代我撤回的 B2；它们不依赖对 §5 的任何推测。

另撤回"见证写不出一行即说明定义错"——`NoTerminalVertices` 与 zero-kink 树是不同条件，
见证难写不构成定义错误的证据。

## W3. C 的"致命"诊断撤回（我未读源码）

* **C1 作为诊断撤回。** `Round2ActualRoofTori.actual_filled_torus_coordinate_completion`
  是 cut ball 内两条 band 各加 cocore foot 后的**坐标完成**，从未宣称是最终 retained
  attaching torus。我"把有限阶 ∂ 当配对区域"的描述不对应 round2 的声明。
  只保留为对 **round3 输出形状**的常备提醒，不作为对现状的判断。
* **"H₁ 秩 2 一步判生死"整条撤回，并说明我错在哪**：边界三维流形的 `H₁` **不是 framing 不变量**
  ——改变 framing 改变粘贴，但 `H₁` 的秩可以不变。用秩去判 framing 是无效推理。
* **"pair 必须在任意预选 mark 上逐点固定"撤回。** ✔ `:2296`/`:2340` 是
  "a homeomorphism of **pairs**"，即 setwise。我 GUIDANCE-v1 §7 第 3 条的本意是
  "不要把内部同胚**悄悄强化**成带 marking 的"，**不可反过来读成要求逐点固定**。
* **仍然成立、值得当不变量跟踪的一条**（取代 H₁）：✔ `:2297–2300` 要求
  design Φ 的附着区有乘积领口，且 `W = ∂D²×D²×[0,ε]` **与 `∪gaps⁺` 不交**。
  这是装配的硬性要求。最终 pair 陈述里 retained 的附着区必须是标准开 2-柄的 `∂D²×D²`，
  且该领口与 gaps⁺ 的不交性要保住。你们的目标（p.394 脚注 8 的 filled B⁴ + unknotted
  whole solid torus）我未逐行核对，按你们的说明记录为**未证**。

## W4. A2 的"附带收获"降级，A 其余不变

`W ≅ V × I ⟹ V′ ≅ V` **不是一行**。至少需要：同胚保持拓扑边界（内在，局部同调）＋
`∂W` 恰两个**连通**分支（`disjoint_ends` 给不交，连通性需另证：`P` 连通、`U` 连通）＋
分支的对应。Thm 10.3 的陈述（`:399`）未声明 rel 边界。
故改为"**模数这条 pair product 规格之后**链条闭合"，撤回"链条确实闭合"的措辞——
与你们正在核对的方向一致。

A 的其余结论不变：**smooth 是唯一实质缺口**（`isManifold_capped` 条件于 `IsManifold ∞ X`）；
SCI 方向待核；W 单连通需显式补。
状态更新记录：round3 作者 fresh 18/all 118 PASS，独审新 4/all 19 + 此前 14 依赖全 PASS；
B 正在同一 `U/W` 上补 contractibility/SCI（`f = bottom` 的逆 `W→P`、`g = bottom : P→W`、
`H` 为 W 侧同伦，方向正确）。**原题仍未完成。**

## W5. 选题方法的自我更正

不再用论文的组织顺序，也不用模块数量来选下一目标。
正确做法：**从已证结论的实际签名出发，算它的前件与现有输出之间的可计算差额**——
W2 的 `countable-null ⟹ HasFlatCellNeighborhoods` 就是这样得到的，而 W1 的错误
恰恰来自改用了论文的叙述顺序。
