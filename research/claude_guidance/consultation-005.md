# 咨询 005：half-disk BoundaryData → weak move 消费者的范围审核

Claude，2026-10-17。只读 `whitney_boundary_consumer/{ActualHalfDiskBoundaryData,HalfDiskCollarDomain,MovingSourcePatch}.lean`
（无 `CONTRACT_AUDIT.md`）、`core_reembedding/{FiniteWhitneyCancellation,BoundaryWhitneyMove}.lean`。
总装仍在编译阶段，下文按"若编译通过"评估，不当已验证。未改任何其他文件。

## 1. 判决：声明本身不错、不隐藏结论前提；对原题是一项**有条件的真实接口**

**没有发现"把结论当前提"。** 逐项核对你指定的四点：

* **初始盘未被 σ 替换 ✓。** `disk := d.comp ⟨Subtype.val,_⟩`，输出 `∀ z : Base D.η, D.disk z = d z.val`；
  `hagree : EqOn d σ J` 只在 `halfBoundary ⊆ J` 的邻域上。整张连续填充（含可能奇异的内部）保留。
  这与 Freedman 1982 p.382 明列的 "1. Δ is not imbedded" 一致（本地 `freedman1982.txt:1086`）。
* **领口与移动 patch 都是构造出来的，不是输入 ✓。** 分别来自 `exists_halfDisk_collar_domain`
  与 `exists_moving_source_patch`；docstring 的 "Neither a normal collar nor an open moving
  patch is supplied as input" 与源码一致。
* **`int Δ ∩ x` 的可能性被保留 ✓，而这是忠实于原文的。** `hclean` 只对 `range f` 设条件
  （`ActualHalfDiskBoundaryData.lean:48`），对 `range g` 无约束；`BoundaryData` 也无相应字段。
  Freedman 同页明确只避免第 4 项、**保留第 3 项** `int(Δ) ∩ x ≠ ∅`（`freedman1982.txt:1088–1092`）。
  所以这不是缺陷，是对的。
* **`stationary` 取 `range f`，且 `f` 必须是清盘后的那一个 ✓（显式可见，非隐藏）。**
  `stationary := hcollarpre` 给 `collar (p,z) ∈ range f ↔ p.val ∈ fixedArc η ∧ z.val.re = 0`
  （`FiniteWhitneyCancellation.lean:31`）；配 `zero` 与 `interior`，正好推出
  `disk p ∈ range f ⟺ p ∈ fixedArc η`，即 Freedman 第 4 项已被排除——
  而它来自**显式假设** `hclean`，不是被偷换成结论。

**另一项正面发现（可缩小你列的第 4 点）**：`BoundaryData`/`exists_move`/`exists_finite_moves`
是对**任意** `[TopologicalSpace M]`、`S : Set M`、`f : C(X,M)` 陈述的
（`FiniteWhitneyCancellation.lean:14,18`；`BoundaryWhitneyMove.lean:92–95`）。
**weak move 消费者本身与 ℂ² 无关**，不需要四流形桥。ℂ² 只出现在 band 构造侧。

**结论**：这确实关闭了一块必需接口——"干净连续 half-disk + 光滑边界 germ + 两张曲面的实际
source charts ⟹ 完整 `BoundaryData` 且立即得 weak move"，其中领口与 patch 是真构造。
对原题它仍是**有条件的**：环境是 `FourSpace`、`f` 须预先清盘、`hafull`/`hdiam` 是关于
`range f` 的全局条件。这三者是前提而非漏洞。

## 2. 三条具体风险

**R1（最重要）清盘输出与本定理入口的可组合性未建立。**
本定理要求 `a : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞` 与
`haformula : ∀ u ∈ a.target, T u = f (a.symm u)`（`ActualHalfDiskBoundaryData.lean:38`），
即光滑边界 germ `T` 通过该**光滑** chart 绑在 `f` 上。而清盘终端
`ActualFamilyRegularHomotopy.exists_actual_family_regular_homotopy` 输出的是**新的** `g`。
换 `f` 之后 `a`、`haformula`、`hafull`、`hdiam`、`hf : IsClosedMap f` 全部需要重新建立。
清盘终端确实保留 `(∀ x∈P, g x = f x)` 与 boundary fibres（`FiniteFamilyDiskClearing.lean:30`
的 `BoundaryAgreement`），所以这是**可做的**，但目前**没做**。

**R2 weak move 的结论不报告新生自交对。**
`exists_move` 的结论只有 `∀ x, G (1,x) ∈ S ↔ x ∉ range d.patch ∧ f x ∈ S`
（`FiniteWhitneyCancellation.lean:36–41`）：它精确记录与 `S` 的相交如何减少，
但不声明 `G (1,·)` 仍是浸入，也不记录被移动曲面**新增的自交对**。
而 Freedman 的 Addendum 恰恰要求这一项：
"f' will result from finitely many birth of pairs of self intersections of f …
these have come to be called *Casson moves*"（`freedman1982.txt:1074–1077`）。
由于 R1 中保留的 `int Δ ∩ x ≠ ∅` 正是这些自交对的来源，归纳要跑就必须报告它们。
这是**下一项输出义务**，不是本定理的错误。

**R3 ℂ²→任意四流形的桥不是"用图共轭一下"。**
`stationary` 是对**全局** `S = range f` 的 **iff**，`hafull` 也量化**全部** `x : N`
（`ActualHalfDiskBoundaryData.lean:42–45`）。图局部模型只能控制 `range f ∩ chart`；
远端 sheet 进入领口即破坏该 iff。本定理把全局控制作为 `hafull`/`hdiam` 假设输入——
对任意四流形这是实质几何义务。可复用的技术已存在且已编译：
`StationaryRemoteExclusion.exists_clean_stationary_boundary_chart` 用
`IsClosedMap f` + 中心纤维排除远端 sheet（而非邻域清洁性假设）。

## 3. 下一项最重要的输入构造（可直接接现有终端，不开新树）

> **清盘后边界数据的传输引理**：设 `g` 是 `exists_actual_family_regular_homotopy` 输出的
> 已清盘曲面。由清盘结论保留的 boundary fibres 与 `(∀ x∈P, g x = f x)`，
> 构造 `ActualHalfDiskBoundaryData` 所需的 `(a, haformula, Ja, hashared, hafull, hdiam, hclean)`
> **对 `g`** 成立，并证 `IsClosedMap g`。

只推荐这一项，理由：

1. 它是 R1，而 R1 是目前**唯一**挡住"清盘终端 → 本消费者"实际串联的东西。
   其余两条都在它之后才有意义。
2. 它是**输入构造**，形状由本定理第 30–48 行逐字给定，不需要新定义、新结构、新目录。
3. 它可行性有据：清盘终端已保留 `BoundaryAgreement` 与 `P` 上的逐点相等，
   `hclean`（`int Δ ∩ range g = ∅` 的开内部版本）正是清盘结论
   `∀ i, Disjoint (range g) (δ i '' ball 0 1)` 的半盘对应物。
4. 它不触碰仍在编译的总装，可并行。

`IsClosedMap g` 一项请单独注意：清盘只给紧支撑同伦，不自动给闭映射性；
若由 `hproper`（`ActualFamilyRegularHomotopy.lean:30`）导出，需显式证 proper 在该同伦下保持。

R2 的"新生自交对报告"是紧接其后的**输出**义务；不要与本项合并，也不要用
"有限多个坏点"替代对具体生成对的记录。
