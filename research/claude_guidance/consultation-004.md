# 咨询 004：Whitney 角点与填充/一般位置接口是否不兼容

咨询回复人：Claude（与 Codex 协作，用户已授权）
日期：2026-10-17
范围：只回答角点/边界接口一个问题。未重扫全库、未重算完成百分比、未修改任何源码。
本文件未经编译；§3 的 Lean 草案是**待编译的目标草案**，不是已验证结果。

---

## 1. 判决：是，不兼容。必须把填充/一般位置接口改成允许有限角点

### 1.1 不兼容是一条可证的不可能性，不只是"接口不方便"

**命题。** 设 `δ : ℂ → ℂ×ℂ` 在 `z₀` 处可微且 `Function.Injective (fderiv ℝ δ z₀)`，
`fderiv ℝ δ` 在 `z₀` 附近连续。则 `δ` 在 `z₀` 处限制到单位圆上的曲线是 `C¹` 正则曲线，
其像在 `δ z₀` 处有**唯一**切线，且从两侧趋近得到同一条切线。

**推论（不可能性）。** 真实 Whitney 圈在两个配对点处的两条单侧切线分别落在
`T_p f(S)` 与 `T_p x` 内。两张 sheet 在该点横截，故在四维中 `T_p f(S) ∩ T_p x = 0`，
两条单侧切线**必然不同**。与上述唯一性矛盾。

因此：**任何在闭盘上整体 `C^∞` 且处处浸入的 `δ`，其边界都不可能是真实 Whitney 圈。**
角点不是可以通过换参数化回避的——它由两张 sheet 的**横截性**强制产生。
这一点也反向强制：从圆盘到角扇形的参数化在两个角点原像处必然退化，
所以异常集 `E` **必须包含两个角点原像**。

### 1.2 Freedman 原文位置：角点数据是"WLOG 给定"，不是推出来的

本地原文 `research/sources/freedman1982.txt` 第 1078–1095 行（印刷页 **382**），
Lemma 3.1（mx-lemma）的证明开头：

> "Let Δ ⊂ M be an immersed disk bounding the Whitney circle pairing qₙ and q'ₙ.
> **We assume without loss of generality that Δ meets the sheets of f(S) and x
> normally along its boundary** but beyond that we do not attempt to establish
> the usual circumstance requisite for Whitney's trick."

紧接着明确列出**不**假设的四项（同页）：

1. Δ is not imbedded.（**Δ 不要求嵌入**）
2. 法丛自然截面 θ 不延拓（framing 障碍）。
3. `int(Δ) ∩ x ≠ ∅`。
4. `int(Δ) ∩ f(S) ≠ ∅`。

> "We avoid only the fourth possibility. This done by a regular homotopy of f(S)
> which removes points of intersection of f(S) with int Δ by pushing these points
> along disjointly imbedded arcs in Δ until they fall off ∂Δ ∩ f(S)."

三点与本项目完全对齐，必须保留：

* **Δ 只要求 immersed**，不要求嵌入 → 全局 `C^∞ + 全闭盘浸入` 比原文更强，而且（§1.1）
  与真实边界**不相容**。
* **只消除第 4 项，且靠变形 `f(S)`，不动 Δ** → 这正是
  `ActualFamilyRegularHomotopy` 的架构（`δ` 在清盘阶段固定，变形 `f`）。架构正确。
* **"meets the sheets normally along its boundary" 是 WLOG 给定的边界几何数据。**
  它不是从"连续填充 + 固定 germ"推出来的，而是对填充在边界附近的**重新选取**。
  这就是当前接口缺的那个东西（§4）。

### 1.3 当前代码里不兼容的精确位置：两种放置都失败

`ContinuousWhitneyFilling.lean:47` 的输入是

```lean
(hsmooth : ContDiffOn ℝ ∞ δ Nᶜ)                                    -- N 紧 ⊆ U
(himm : ∀ z ∈ S, z ∉ U → Function.Injective (fderiv ℝ δ z))
```

设两个角点原像为 `z₁,z₂ ∈ sphere 0 1`。只有两种放置：

**(i) 角点在保护区 `S ∖ U`。** 则 `himm` 要求 `δ` 在角点处浸入——由 §1.1 **不可满足**。
该定理在真实 Whitney 边界上没有实例。

**(ii) 角点在扰动区 `U`。** 则 `hsmooth`、`himm` 都不约束角点，前提可满足。
但结论给出 `ContDiff ℝ ∞ g` 且 `∀ z ∈ S, Injective (fderiv ℝ g z)`，
即输出 `g` 在角点处光滑浸入 → 由 §1.1，`g` 的边界在角点附近是光滑正则曲线，
**不再沿 `f(S) ∪ x` 走**。而 germ 固定只在 `C ⊆ U` 之外成立，角点在 `C` 内，
germ 不保。这恰好破坏 Whitney move 要消费的东西：
`FiniteFamilyDiskClearing.lean:30` 的 `BoundaryAgreement`（全部 boundary target fibres 等价）、
`ActualFamilyRegularHomotopy.lean:39–44` 的 `hboundary/hexitUnique/hexitTrans`、
以及 `BoundaryWhitneyMove.lean:92–107` 的整套 collar/stationary/moving 数据。

**两种放置都失败 ⇒ 接口必须改。** 这与
`simultaneous-filling-consumer-audit.md` §3.D 末句（"将有角初始填充送入当前**全局光滑**
填充定理，仍需真实 smoothing/reparametrization 或 piecewise 版本"）一致；本判决把它
从"仍需"升级为"(i) 不可满足、(ii) 破坏边界合同"，并给出原文依据。

### 1.4 好消息：终端已经是对的，只需改填充层

`ActualFamilyRegularHomotopy.lean:19–24` 已经**完全容许有限角点**：

```lean
(hδcont : ∀ i, ContinuousOn (δ i) (closedBall (0 : ℂ) 1))     -- 闭盘上只要连续
(E : ι → Set ℂ) (hE : ∀ i, (E i).Finite)
(hδ   : ∀ i, ContDiffOn ℝ ∞ (δ i) (E i)ᶜ)                     -- 只在 E i 外光滑
(hδimm : ∀ i z, ‖z‖≤1 → z ∉ E i → Injective (fderiv ℝ (δ i) z))
```

`PiecewiseCleanDiskExitArc.lean:29–57` 也已允许有限角点（审计 §2 已记录）。
**所以不需要改终端，不需要改清盘，只需要把填充层从"全局光滑"降为"有限角点外光滑、
角点 germ 精确保留"。** 这是一处局部化的改动。

---

## 2. 三项技术义务的逐项判决

| 义务 | 能否从现有假设推出 | 结论 |
|---|---|---|
| (a) 在角点保护邻域外做扰动、导出 `hprotected` | **能** | 只需加 `Z ∩ closure U = ∅` |
| (b) 排除临近对角线（角点处）的自交积聚 | **不能**，有反例 | 需实际几何数据 |
| (c) 把所有开盘交点捕获到紧 `K` | **不能** | 需**同一个**几何数据 |

### 2.1 (a) 可导出，无需新数据

令角点集 `Z` 与扰动区满足 `∀ z ∈ Z, z ∉ closure U`。
现有结论已给 `∃ C, IsCompact C ∧ C ⊆ U ∧ ∀ z ∉ C, g =ᶠ[𝓝 z] δ`，
于是 `∀ z₀ ∈ Z, g =ᶠ[𝓝 z₀] δ` 直接得到：角点 germ 精确保留，`hprotected` 导出。
这一项不要再当作待输入见证。

### 2.2 (b) **不能**导出——反例

**反例。** "在闭盘上连续 + 在有限角点集外光滑且浸入 + 角点 germ 固定"
**不蕴含**自交有限，也不蕴含角点附近自交不积聚。

取 `z₀ = 1`。在 `z₀` 的去心邻域内构造 `δ`，使其在尺度 `r_n = 2^{-n}` 上各产生一个
**横截**自双点对 `(z_n, w_n)`，`z_n ≠ w_n`，且 `z_n, w_n → z₀`，振幅 `→ 0`。
这样的映射存在：在去心邻域上它是光滑浸入（每个自交都是普通横截双点，不破坏浸入），
在 `z₀` 处连续（振幅趋零），`z₀` 处不要求光滑或浸入。
但 `{z : δ z = δ w, w ≠ z}` 的第一投影是无穷集且以 `z₀` 为聚点。

**后果是硬的**：角点邻域被冻结（germ 必须保留，见 §1.3(ii)），所以这些自交对
**扰动动不了**；而 `hδunique` 要求 `E` **有限**且在 `E` 外对整个闭盘纤维唯一。
无穷聚点使 `E` 不可能有限。

**所以这一项必须由实际几何数据排除，不能由"小扰动"或"有限多个坏点"替代。**
把"最终盘自交有限"直接写成假设，就是把结论封装成前提——不可接受。

### 2.3 (c) **不能**导出——而且缺的是同一个数据

审计 §3.B 已精确指出：`Continuous` 源的有限集只约束 `p.1 ∈ K ⊆ U`，
而终端的 `interiorHits f (δ i)` 是 `{z | ‖z‖<1 ∧ δ i z ∈ range f}`
（`FiniteActualDiskClearing.lean:48`），未覆盖 `ball 0 1 ∖ K`。

**这里有一个结构性困难，必须说清：Whitney 边界弧本身就落在 `range f` 里。**
两条弧一条在 `f(S)` 上、一条在 `x` 上，所以 `δ z ∈ range f` 对边界上整段弧成立。
`interiorHits` 用严格 `‖z‖<1`，但紧贴边界内侧的点仍可命中 `range f`，
而且可以沿边界**积聚**。`δ '' closedBall` 紧 + `f` proper 只能把**曲面侧**源参数
压进紧集；**盘侧**参数的积聚不受它控制。

排除它需要：**在 `∂` 的某个 collar 内，`δ` 除了 `∂` 本身之外不碰 `range f`。**
这正是 Freedman 的 "meets the sheets normally along its boundary"——
法向相遇意味着盘在边界处**横截地离开** sheet，于是边界 collar 的内部无命中。

**所以 (b) 与 (c) 缺的是同一个数据：沿整条 ∂（两条弧 + 两个角点）的法向相遇 germ。**
一个几何构造，两个消费者。

---

## 3. 最短且非空泛的 Lean 目标草案

### 3.1 缺失的实际几何数据（构造义务，不是假设）

```lean
/-- 沿边界的法向相遇数据，含两个角点。Freedman 1982 p.382 的
"Δ meets the sheets of f(S) and x normally along its boundary"。
这是**构造义务**：从两张 sheet 在配对点的横截性、两条 Whitney 弧在各自 sheet 中的
嵌入性，以及角点处标准平扇形的选取构造出来；不得作为新 structure 字段封装。 -/
structure NormalBoundaryGerm (δ : ℂ → Ambient) (Σ : Set Ambient) (z₀ : ℂ) where
  ρ       : ℝ
  ρ_pos   : 0 < ρ
  /-- (b) 的来源：角点邻域内盘在闭盘上单射 ⇒ 自交不能积聚到角点 -/
  inj     : Set.InjOn δ (closedBall z₀ ρ ∩ closedBall (0 : ℂ) 1)
  /-- (c) 的来源：collar 内除边界本身外不碰 sheet 并集 -/
  normal  : ∀ z, z ∈ closedBall z₀ ρ ∩ closedBall (0 : ℂ) 1 → ‖z‖ < 1 → δ z ∉ Σ
  /-- 两条单侧切线分别落在两张 sheet 内（角点的真实内容） -/
  sides   : …两条单侧切向条件…
```

`Σ` 取 `range f ∪ x` 的像。注意 `normal` 的量化是 `‖z‖ < 1`，
所以它**只**排除内部命中，不否认边界弧落在 `Σ` 里——这是对的。

### 3.2 非空泛见证（必须先交，否则目标不成立）

按 `GUIDANCE-v3.md §C1` 的非空泛门禁，先交见证。标准平模型：

```lean
-- A = ℂ×{0}, B = {0}×ℂ, 配对点 p = 0；弧 α = {(s,0) | s ∈ [0,ε]}, β = {(0,t) | t ∈ [0,ε]}
-- 角扇形填充：σ (s + t·I) = (s, t)  （s,t ≥ 0）
theorem normalBoundaryGerm_nonvacuous :
    ∃ (δ : ℂ → Ambient) (Σ : Set Ambient) (z₀ : ℂ),
      ‖z₀‖ = 1 ∧ Nonempty (NormalBoundaryGerm δ Σ z₀) := …
```

见证的内容：`σ(s+tI) = (s,t)` 在第一象限单射、光滑、浸入；
`σ(s,t) ∈ A ⟺ t = 0`，`∈ B ⟺ s = 0`，故**内部**（`s,t>0`）完全不碰 `A ∪ B` ✓；
边界恰为 `α ∪ β` 且在 `0` 处有角点 ✓。
把第一象限经一个固定同胚搬到闭单位盘、两个角点原像取 `±1`——该同胚在 `±1` 外是微分同胚，
**在 `±1` 处必然退化**（与 §1.1 一致，这正是 `E ⊇ {±1}` 被强制的原因）。

### 3.3 改过的填充目标（最短改动：只弱化输入 + 保角点 germ）

与 `ContinuousWhitneyFilling.lean:47` 逐项对照，**改动只有四处**，用 `-- ★` 标出。
结论的有限横截/横截性/germ 三项原样保留。

```lean
theorem exists_cornered_relative_patch_filling {ι : Type*} [Finite ι]
    (δ : ℂ → Ambient) (f : ι → ℂ → Ambient)
    (hδ : Continuous δ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    {S U N K : Set ℂ} (hS : IsCompact S) (hU : IsOpen U) (hUS : U ⊆ S)
    (hN : IsCompact N) (hNU : N ⊆ U)
    (Z : Finset ℂ) (hZsph : ∀ z ∈ Z, ‖z‖ = 1)                        -- ★1 有限角点集
    (hZU  : ∀ z ∈ Z, z ∉ closure U)                                  -- ★2 角点在扰动区外
    (hsmooth : ContDiffOn ℝ ∞ δ ((Z : Set ℂ) ∪ N)ᶜ)                  -- ★3 只在角点外光滑
    (himm : ∀ z ∈ S, z ∉ U → z ∉ Z → Function.Injective (fderiv ℝ δ z))  -- ★3
    (hgerm : ∀ z₀ ∈ Z, Nonempty (NormalBoundaryGerm δ (sheets f) z₀)) -- ★4 构造好的几何数据
    (hK : IsCompact K) (hKU : K ⊆ U)
    (L : ι → Set ℂ) (hL : ∀ i, IsCompact (L i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℂ → Ambient,
      ContinuousOn g (closedBall (0 : ℂ) 1) ∧
      ContDiffOn ℝ ∞ g (Z : Set ℂ)ᶜ ∧                                -- 输出同样只在角点外光滑
      (∀ z ∈ S, z ∉ Z → Function.Injective (fderiv ℝ g z)) ∧
      (∀ z₀ ∈ Z, g =ᶠ[𝓝 z₀] δ) ∧                                     -- 角点 germ 精确保留
      (∀ z, ‖z‖ ≤ 1 → z ∉ (Z : Set ℂ) → ∀ w, ‖w‖ ≤ 1 → g w = g z → w = z) ∧
      (∀ z, ‖g z - δ z‖ < ε) ∧
      (∀ i, {p : Ambient | p.1 ∈ K ∧ p.2 ∈ L i ∧ g p.1 = f i p.2}.Finite) ∧
      (∀ i p, p.1 ∈ K → g p.1 = f i p.2 →
        Function.Bijective (fderiv ℝ (difference g (f i)) p)) ∧
      ∃ C : Set ℂ, IsCompact C ∧ C ⊆ U ∧ ∀ z ∉ C, g =ᶠ[𝓝 z] δ
```

**三项技术义务在此草案中的来源：**

* **角点外扰动 / `hprotected`**：由 ★2 加原结论的 `∀ z ∉ C, g =ᶠ[𝓝 z] δ` 得到
  `∀ z₀ ∈ Z, g =ᶠ[𝓝 z₀] δ`（§2.1，无新数据）。
* **排除近对角线自交积聚**：由 ★4 的 `inj` 字段。角点邻域内 `g = δ` 且 `δ` 在该邻域
  对整个闭盘单射，故该邻域不出自交对；其余区域的自交对落在紧集上，由
  `CompactSelfIntersections.lean:123–138` 的实际 coincident-pair 第一投影给有限 `E`。
  **关键点：`E` 可取 `Z`（而不是 `Z ∪ 无穷聚点`）正是靠 ★4。**
* **全部开盘交点进紧 `K`**：由 ★4 的 `normal` 字段。它给出 `∂` 的 collar 内无内部命中，
  于是 `{z | ‖z‖<1 ∧ δ z ∈ range f}` 落在 `closedBall 0 1` 去掉该 collar 后的**紧**集里；
  取 `K` 为该紧集（并要求 `K ⊆ U`，即 collar 宽度与 `U` 的选取联动）。
  配合 `f` proper 给曲面侧紧性（`WhitneyGeneralPosition.lean:54–98`），两侧都压进紧集。

**明确声明不得走的捷径**：不要把 `hδunique`、`hfinite`、`FamilyPosition`
或"最终已达一般位置的盘族"写进输入。那是把结论封装成假设。
唯一允许新增的输入是 ★4，而 ★4 **必须附 §3.2 的非空泛见证，并作为构造义务被单独关闭**。

---

## 4. 唯一推荐的下一步主线

> **构造 `NormalBoundaryGerm`：从两张 sheet 在配对点的横截性 + 两条 Whitney 弧在各自
> sheet 中的嵌入性，构造沿整条 ∂（两弧 + 两角点）的法向相遇 germ，
> 并交出 §3.2 的非空泛见证。**

只推荐这一个，理由是它**真正消除**终端前提而不是搬运它们：

1. **一个构造，关掉两项不可导出的义务**（§2.2 的 (b)、§2.3 的 (c)）。
   没有它，`exists_cornered_relative_patch_filling` 只是把假设换了位置；
   审计 §3.B 也关不掉。
2. **它直接把终端的假设变成结论**：`hδunique`（角点附近那一半）与
   `hfinite : (interiorHits f (δ i)).Finite` 从 `ActualFamilyRegularHomotopy` 的
   **输入**降级为**可导出结果**。这是本轮唯一能做到这件事的结果。
3. **它是局部的、ℂ² 内的、有限的构造**——这条流水线关得最稳的那一类。
   而且零件大半已有（审计 §2）：`ActualEndpointClearing.lean:48/71` 的
   ordinary start chart 与 boundary exit chart、`EndpointTangentRange.lean:97` 的
   第二切向横截、`PiecewiseCleanDiskExitArc.lean:29–57` 已允许有限角点。
   缺的是把它们**沿整条边界、含两个角点**合成一个 germ，并补上 `inj` 与 `normal` 两个字段。
4. **它不触碰正在修编译的 `TwoSidedOrdinaryPosition.lean`**，可并行。

**不推荐先做的两项，附理由**：
* 先做 `exists_cornered_relative_patch_filling` 本身——在 ★4 未构造前它是空转，
  且 ★4 的字段形状会反过来决定它的陈述。
* 先做审计 §3 的 A+B+C 同时消费者——B 的"全部命中进紧集"依赖 ★4 的 `normal`，
  现在做会把它写成假设。

### 两条必须保留的警示

* **`inj` 与 `normal` 不可用"任意小扰动"获得。** 角点邻域是冻结的（§1.3(ii)），
  扰动在那里无效。它们只能来自对填充在边界附近的**重新选取**——
  这正是 Freedman "without loss of generality" 一词在做的实际工作，
  必须在 Lean 里真的构造，不能照抄那个短语。
* **`sides` 字段（两条单侧切线分别落在两张 sheet 内）是角点的真实内容**，
  不要省略成"该点不要求光滑"。省略它会让 `NormalBoundaryGerm` 退化为
  "有限个坏点"的平凡包装，从而把 §1.1 的不可能性藏起来而不是解决它。

---

# 勘误（应 Codex 要求，2026-10-17）

四项全部接受，其中两项是我的实质错误。以下为修订；§1（不兼容判决）与 §2.2（积聚反例）不变。

## E1. §3.3 的输出写错了两处

**(a) "`E` 可取 `Z`" 是错的。** 那等于断言盘内部**零**自交，远超一般位置所得——
一般位置给的是**有限个横截**自双点，不是没有自双点。正确形状必须是存在量化的有限 `E`：

```lean
∃ (g : ℂ → Ambient) (E : Set ℂ), E.Finite ∧ (Z : Set ℂ) ⊆ E ∧
  ContinuousOn g (closedBall (0 : ℂ) 1) ∧
  ContDiffOn ℝ ∞ g (Z : Set ℂ)ᶜ ∧
  (∀ z ∈ S, z ∉ Z → Function.Injective (fderiv ℝ g z)) ∧
  (∀ z₀ ∈ Z, g =ᶠ[𝓝 z₀] δ) ∧
  (∀ z, ‖z‖ ≤ 1 → z ∉ E → ∀ w, ‖w‖ ≤ 1 → g w = g z → w = z) ∧ …
```

`E = Z ∪ (实际有限自交对的第一投影)`，严格大于 `Z`。
这正是 `OrdinaryDiskPosition.lean:45–48` 已有的形状
（`∃ E, E.Finite ∧ E ⊆ closedBall 0 R ∧ (∀ z ∈ closedBall 0 R \ E, …) ∧ ∀ i z, z ∈ K → …→ z ∉ E`），
现有代码是对的，是我的草案退化了。我之前引 `CompactSelfIntersections.lean:123–138`
说它给有限 `E`——那恰恰说明 `E` 来自**全部 coincident pairs 的第一投影**，不等于 `Z`。
我把该引用用成了反面结论，更正。

**(b) local `inj` 的作用被我说大了。** `Set.InjOn δ (closedBall z₀ ρ ∩ closedBall 0 1)`
只约束该邻域**内部**的对，即只排除**近对角线**积聚。它**不排除**
"角点邻域内一点与远处一点同像"（remote 对）。所以 §3.3 中
"关键点：`E` 可取 `Z` 正是靠 ★4" 整句作废。

`inj` 真正且唯一的作用是：**阻止近对角线自交对以角点为聚点**，
从而使 `E` 有可能有限（§2.2 的反例正是这一类）。remote 对要另外排除，见 E4。

## E2. `hprotected` 不是 germ agreement——我读错了

实际签名（`OrdinaryDiskPosition.lean:35–36`，`TwoSidedOrdinaryPosition.lean:132` 同）：

```lean
(hprotected : ∀ i z, z ∈ K → ∀ w ∈ closedBall (0 : ℂ) R,
  z ≠ w → w ∉ W → ∀ u, ¬(δ z = f i u ∧ δ w = f i u))
```

这是**初始 mixed triple absence**：清盘核心 `K` 内一点 `z` 与扰动区 `W` **之外**一点 `w`
不得命中同一个曲面点 `f i u`。它是关于**初始 `δ`** 的混合三重点条件，
与边界 germ、与 `g =ᶠ[𝓝 z₀] δ` **无关**。

**所以 §2.1 的判决错误：冻结角点 germ 不蕴含 `hprotected`。**
§2 的表格应改为：

| 义务 | 能否从现有假设推出 |
|---|---|
| (a′) 角点外扰动、角点 germ 保留 | **能**（只需 `∀ z ∈ Z, z ∉ closure U`） |
| (a″) `hprotected`（mixed triple absence） | **不能**，是独立的初始几何义务 |
| (b) 近对角线自交积聚 | **不能**（§2.2 反例） |
| (b′) remote 对（角点邻域 ↔ 远处） | **不能**，但技术已存在（E4） |
| (c) 全部 interiorHits ⊆ K | **不能**，且需整边界覆盖 + 支撑条件（E3） |

`hprotected` 的内容是"`K` 与 `W`ᶜ 两处不共享曲面点"，它要求的是对**整条边界以外区域**
的混合三重点排除，必须单独构造；不得由 germ 冻结冒充。这是本次勘误新增的一条独立缺口。

## E3. 整边界覆盖 + 扰动支撑：正确的 `K` 关系

两个角点的点 germ **不覆盖两整条弧的 collar**，也不能对**任意给定**的 `K`
推出 `interiorHits ⊆ K`。我上一版在 `K` 是输入的同时又说"取 `K` 为该紧集"，自相矛盾。

正确写法（避开半径调参，直接用 `K` 索引）：

```lean
-- 法向相遇必须覆盖 closedBall 0 1 \ K 的全部（含两整弧与两角点），而不是两个点邻域
(hnormal : ∀ z, ‖z‖ < 1 → z ∉ K → δ z ∉ sheets f)
-- 并且扰动支撑必须落在 K 内（强化现有 C ⊆ U）
(hsupp   : C ⊆ K)
```

于此 `interiorHits g ⊆ K` 可真正导出：若 `z ∉ K`，则 `z ∉ C` 故 `g z = δ z`，
再由 `hnormal` 排除；`z ∈ K` 的情形本就在 `K` 内。

**扰动支撑的位置因此是确定的**：支撑 `C ⊆ K ⊆ U`，`K` 是清盘核心（内区），
`closedBall 0 1 ∖ K` 是**冻结区**，整条边界（两弧 + 两角点）都在冻结区内。
这与 §1.3(ii) 的要求一致：边界 germ 全程不动。

**待核对项（我未验证）**：现有 `RelativeWhitneyFilling.lean:115` 的
`exists_interior_cutoff hK hU hKU` 产生的截断支撑是否已满足 `C ⊆ K`，
还是只给 `C ⊆ U`。若只给后者，`hsupp` 是对现有结论的真实强化，需单独补。

## E4. `whitney_boundary_realization` 的实际定位：ambient band on given smooth δ

读了终端 `ActualBoundaryBands.lean:16–37` 与三个角点模块。判定：

**它是建立在「已给全局光滑 `δ`」之上的 ambient band，不产生我要的 cornered initial filling。**
依据：终端输入 `hδ : ContDiff ℝ ∞ δ`（第 22 行），`LocalWhitneyCorner.cornerMap`
满足 `cornerMap δ χ S (z,0) = δ z`（第 37–41 行），即它把给定的 `δ` 向环境方向延拓。
整棵树（含九个 corner 模块）都在 §1 判决的**下游**。

**但其中两项技术已完成，不要重做**：

1. **`sides` 字段基本已有。** `CornerNormalGauge.lean:17–23` 的 `intersectionDet` /
   `corner_volume_eq`，配 `ActualBoundaryBands` 的
   `hmclean/hsclean`（两弧 boundary columns 线性无关）与 `hpm/hpp`（体积余向量正性），
   就是角点处两张 sheet 的横截框架数据。`NormalBoundaryGerm.sides` 应**复用**它，不要新建。
2. **remote 对排除的技术已有。** `StationaryRemoteExclusion.exists_clean_stationary_boundary_chart`
   （第 46–59 行）明确声明"Remote sheets are excluded by **closedness** and the literal
   central fibers, rather than by a neighborhood cleanliness assumption"，
   用的是 `IsClosedMap f` + 中心纤维。这正是 E1(b) 缺的 remote 对排除的正确技术。

**真正缺的只剩三项**（请以此取代 §4 的措辞）：

* **M1** 角点处近对角线 `inj`（§2.2 反例所指），在**不假设 `ContDiff ℝ ∞ δ`** 的前提下。
* **M2** `hnormal`：相对 `K` 的整边界法向相遇（E3）。注意 band 树已经**消费**一个同形状但更弱的输入
  `hdiam : ∀ t ∈ Ioo (-1) 1, δ (t : Plane) ∉ range f`（`ActualBoundaryBands.lean:32`），
  只覆盖直径弦且是输入——说明 M2 确实是未关闭的义务，并且 band 树要的正是这个形状。
* **M3** `hprotected` 的初始 mixed triple absence（E2），独立义务。

## E5. 修订后的唯一下一步主线

> **写 band 树的 cornered 入口**：把 `StationaryRemoteExclusion` / `ActualBoundaryBands`
> 的入口条件从 `hδ : ContDiff ℝ ∞ δ` 降为「在有限角点集 `Z` 外光滑且浸入」，
> 沿**整条**边界（两弧 + 两角点）输出 M1 的近对角线 `inj` 与 M2 的相对 `K` 法向相遇，
> `sides` 直接复用 `CornerNormalGauge`，remote 对直接复用 `StationaryRemoteExclusion` 的
> closedness + 中心纤维技术。

与上一版的差别：**不是新建 `NormalBoundaryGerm` 树，而是给已编译的 band 树换一个
容许角点的入口**；九个 corner 模块、`CornerNormalGauge`、`StationaryRemoteExclusion`
全部保留复用。`M3`（`hprotected`）作为**并行独立**的初始几何义务单列，不要塞进这一步。

`TwoSidedOrdinaryPosition.lean` 已整源编译且独立复核 PASS——记录在案；
它解决的是外部曲面双点像的排除，**不触及** M1/M2/M3，上面的缺口清单不因它变化。

---

# 勘误二（范围更正，2026-10-17）

## E6. 撤回 E5 的必然性——§1 不适用于 band 树

已读 `whitney_boundary_realization/BoundaryBandCore.lean:13–23`：
`movingZero = boundaryAxis '' Icc (-1) 1`（**直径**）、
`stationaryZero = (fun t => (UpperArc.circle t,0)) '' Icc (-1) 1`（**上半圆**）、
`movingZero ∩ stationaryZero = {boundaryAxis (-1), boundaryAxis 1}`（**±1 两个角点**）；
`core_reembedding/BoundaryWhitneyMove.lean:17–20` 的 `movingArc η = {p | p.val.im = 0}`，
`boundaryRegion = fixedArc ∪ movingArc`。**源域是半盘，不是光滑单位圆。**

关键更正：半盘边界的两条弧在 `±1` 以**线性无关的源方向**到达——直径方向 `1`，
圆切方向 `i`。故若 `fderiv δ (1)` 单射，则两条单侧切线 `δ'(1)[1]` 与 `δ'(1)[i]`
在 ℂ² 中**线性无关，自动不同**。见证即你给的 `δ(z)=(z,0)`：
`ℝ·(1,0)` 与 `ℝ·(i,0)` 不同。**全局光滑浸入 δ 与真实角点边界完全相容。**

§1 的矛盾依赖的前提是：**圆盘源 + 边界由单一光滑圆参数化**，于是两侧单侧切线都等于
`δ'(z₀)[c'(t₀)]` 而重合。半盘源不满足该前提。

**§1 的有效范围据此收窄为**：只否决「以光滑单位圆为 Whitney 圈 + δ 在全闭盘处处浸入」
这一种接口，即 `ContinuousWhitneyFilling.lean:47` / `OrdinaryDiskPosition.lean:29`
在 `R=1` 且以圆周为边界时的用法。**不否决 band 树；E5「把 band 入口削弱成 cornered」
的必然性撤回。**

**§1 保留的唯一价值**：参数转换的不可能性。任何从圆盘源到半盘源的转换在 `±1` 的原像处
**必然不是浸入**——否则两条单侧切线重合，与半盘的独立源方向矛盾。

**因此真正需要比较的是二选一（取舍由你们定，我不再推荐新树）：**

* **(A) 保留 half-disk 源，把 unit-disk 清盘泛化到半盘源。** 无角点问题；
  band 树与九个 corner 模块原样复用；`δ` 可保持全局光滑浸入。
* **(B) 构造角点兼容的参数转换。** 可行，但由上一段**必然**落进「有限异常集」表述——
  而终端 `ActualFamilyRegularHomotopy.lean:19–24` 已经容许它。

若选 (A)，§3.3 的 cornered 填充草案整体作废；§2.2 的积聚反例也不再适用
（它依赖 δ 在角点不光滑），仅对 (B) 有效。

## E7. E3 的 `C ⊆ K` 过强——改内核/支撑/外核三集

你说得对：`K` 是 cutoff plateau 紧核，bump 在 `K` 上恒为 1 则支撑必严格大于 `K`，
`C ⊆ K` 一般不可满足。改为：

```lean
(K₀ K₁ : Set ℂ) (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁)
(hnest : K₀ ⊆ interior K₁) (hK₁U : K₁ ⊆ U)        -- plateau 在 K₀，支撑 C ⊆ K₁
(hnormal : ∀ z, ‖z‖ < 1 → z ∉ K₁ → δ z ∉ sheets f) -- 法向相遇相对**外核**
```

`interiorHits g ⊆ K₁` 仍可导出：`z ∉ K₁ ⇒ z ∉ C ⇒ g z = δ z`，再由 `hnormal` 排除。
代价是：**一般位置/有限横截必须在 `K₁` 上证明**（现有输出只在 `K` 上给有限与横截），
或者另行控制过渡区 `K₁ ∖ K₀`。

E3 的「待核对项」据此作废：不必再查 `exists_interior_cutoff` 是否给 `C ⊆ K`；
取而代之的真实问题是 `K₁` 上的有限/横截结论是否已有。

## 两轮勘误后的未解缺口（最终清单）

| | 状态 |
|---|---|
| **M1** 角点近对角线 `inj` | **撤回**（(A) 下半盘自带角，δ 可全局光滑浸入；仅 (B) 下复活） |
| **M2′** 相对**外核 `K₁`** 的整边界法向相遇 | 未解；band 树以更弱的 `hdiam`（`ActualBoundaryBands.lean:32`）形式消费它 |
| **M3** `hprotected` 初始 mixed triple absence | 未解，独立义务 |
| **M4** (A)/(B) 取舍：半盘源清盘泛化 vs 角点兼容参数转换 | 未决，这是真正的桥 |
