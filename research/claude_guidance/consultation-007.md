# 咨询 007：H 上先做一般位置 + 末端复合 φ 的方向核验

Claude，2026-10-17。只写本文件。记录：006 参数桥已 Lean 验证（六源/all58 官方 435；Map 436rc1/all33），
`BoundaryData` 消费者实际用到。下文读了 `MixedTriplePosition.lean:44–69,73`、
`OrdinaryDiskPosition.lean:23–51`、`FiniteWhitneyCancellation.lean:18–41`。

## 0. 判决

**方向正确，且它顺带关掉 006 X4 的两条义务**（§3）。
**未发现数学错误。** 但有两处必须修正：
一处**顺序循环风险**（Q1，§1），一处**概念混淆**（Q2，§2）。
hprotected 的 translation 路线本身成立，而且比你们描述的更强（§4）。

## 1. Q1：能否从 whole boundary band 的 clean 数据提取 K —— **不能，会成环**

band 的 `hpre`（`FiniteWhitneyCancellation.lean:31` 的 `stationary` 字段）确实是一条
**iff**：`collar (p,z) ∈ S ↔ p.val ∈ fixedArc η ∧ z.val.re = 0`；配 `zero` 与 `interior`
推出 `disk p ∈ S ⟺ p ∈ fixedArc η`，即**零个内部交点**。那正是你们要的"全部内部交点被捕获"
的极端形式。

**但它不可用**：band（`ActualBoundaryBands`）位于**清盘之后**，而 `hprotected`/`hfinite`
是清盘**之前**的输入。用 band 的 clean 数据去供给清盘入口是顺序循环。
`ActualHalfDiskBoundaryData` 的 `hclean` 正是以 "`f` 已清盘" 为前提的，不能反向使用。

**真正可用的来源，而且两条弧不对称**（这是本次主要发现）：

* **直径侧（moving arc）可导出，不需要一般性论证。** `σ(diameter) ⊂ x`（moving sheet），
  而 `x ∩ f(S)` = 配对交点 = 恰为两个**角点**（即弧端点）。所以**开**直径自动不碰
  `range f`。这就是 band 里 `hdiam : ∀ t ∈ Ioo (-1) 1, σ (t:Plane) ∉ range f` 的几何来源，
  它应当从"两张 sheet 只在有限个双点相交"**证出来**，而不是继续当输入。
* **上半圆侧（stationary arc）不可导出。** `σ(semicircle) ⊂ range f`，所以紧贴内侧的点
  **确实**逼近 `range f`；排除它们需要 `d` 沿该弧与 stationary sheet 的**横截性**
  （局部），加上 `IsClosedMap f` + 中心纤维排除远端 sheet（技术已在
  `StationaryRemoteExclusion`）。**这是 004 E4 的 M2′，仍未关闭，且它是 Q1 的唯一真障碍。**

**"小扰动不在 K 外创造交点"**：需 004 E7 的三集，不能只有一个 K。
内核 `K₀`（plateau）、支撑 `C`、外核 `K₁`，`K₀ ⊆ interior K₁`、`C ⊆ K₁`；
横截性/有限性结论须在 `K₁` 上成立。`K₁` 外 `d` 未动，由上两条排除即可。
**不要把 `C ⊆ K₀` 写进去**（plateau 上恒 1 ⟹ 支撑必严格更大）。

## 2. Q2：boundary image avoidance 能否给出整闭盘纤维唯一性 —— **不能，它只给一个分量**

必须分清三类 coincidence 对：

| 对 | 由谁提供 |
|---|---|
| `K ↔ ∂H`（内核点与边界点同像） | **正是 avoidance** `d(K) ∩ σ(∂H) = ∅` ✓ |
| `K ↔ K`（内部自交对） | 自位置定理（`FiniteWhitneySelfPosition`），输出有限 `E` + `E` 外纤维唯一 |
| `∂H ↔ ∂H`（两个边界点同像） | **都没有**——需 `InjOn σ ∂H` |

所以 avoidance 做**双重功**（hprotected + `hδunique` 的 `K↔∂H` 分量），但**不是**
`hδunique` 的替代。`hδunique : ∀ z, ‖z‖≤1 → z∉E → ∀ w, ‖w‖≤1 → δ w = δ z → w = z`
（`ActualFamilyRegularHomotopy.lean:22`）把 `w` 量化到**整个闭 H**，三类都要。

**第三类是一条本次新发现的缺失条件**：`σ|∂H` 的单射性。
`StationaryRemoteExclusion.exists_clean_stationary_boundary_chart` 把它作为
`hinj : InjOn (fun t => δ (UpperArc.circle t)) (Icc (-1) 1)` **假设**输入；
`ActualBoundaryBands` 从 `haformula`+`hafull` 导出它——但那又在 band 层（§1 的循环）。
清盘之前必须另行给出：它是原 Whitney 圈的性质（两条弧各自嵌入、只在两端点相交），
应从原边界数据证出，**不要当输入**。

**并且请不要**把 avoidance 加强成全盘嵌入：`E ≠ ∅`，一般位置只给有限个**横截**自双点
（004 E1 已更正过一次，这里再确认一遍）。

## 3. Q3：H 上全局光滑 d 再复合 φ —— **确实避掉角点重写，而且关掉 006 X4 两条义务**

* **一般位置全程不见角点** ✓。`S = H`、`W = strictH`、`K ⊆ W`，所有假设/结论都只谈
  `d` 在 `H` 上；`d` 由 `ContinuousWhitneyFilling` 给出**全局 C^∞ 且 H 上浸入**，无角点。
  角点只在末端复合 φ 时进入**源参数**，并成为有限 `E` 的两个元素。
* **006 X4 义务 ①（`d` 侧需 ℂ 去有限集 C^∞）已关闭**：`ContinuousWhitneyFilling` 给的是
  **全局** C^∞ 的 `d`，而 φ 在 `ℂ∖{±1}` C^∞（006 X1），故 `δ = d∘φ` 在 `ℂ∖{±1}` C^∞，
  正好实例化 `hδ : ContDiffOn ℝ ∞ (δ i) (E i)ᶜ`，`E = φ⁻¹(E_d) ∪ {±1}`（φ 双射 ⟹ 有限 ✓）。
* **006 X4 义务 ②（弱化中间定理的全局 `ContDiff`）已不需要**：中间定理现在作用在 `d` 上
  （全局 C^∞），不作用在 `d∘φ` 上。**这正是"先 H 后复合"的核心收益**，原 §6 的 `Ω` 方案彻底作废。
* `hδimm`/`hδunique` 的复合也干净：φ 在 `D̄∖{±1}` 上 `det Dφ = 1/2` 可逆、`D̄→H` 双射，
  故由 `d` 的对应结论直接传过去。

**唯一要核验的事**：把 `closedBall 0 R` 换成任意 compact `S` 时，证明里是否用过球的特殊性质。
请逐项查：凸性/星形性、`S = closedBall` 的半径伸缩、`exists_interior_cutoff` 之外的径向构造。
`H` 满足 `H = closure strictH` 与紧性，这是自然的推广条件；若某处用了凸性，`H` **是凸的** ✓，
所以凸性不会构成障碍。

## 4. Q 之外：hprotected 的 translation 路线成立，而且更强

你们的 bad map `(z,t) ↦ d z − σ(arc t)` 维数 `2+1 = 3 < 4` ✓。可直接复用
`exists_norm_sub_lt_forall_ne_of_finrank_lt`（`MixedTriplePosition.lean:59` 用的同一条），
以 `ι = Fin 2` 索引两条弧，得同一个小 `v`。

**比你们描述的更强的一点**：所需的实为 `d(K) ∩ σ(∂H) = ∅`，这**与 `f` 无关**——
一旦成立，对**所有** `i` 与**所有** `u` 同时给出 `hprotected`
（`OrdinaryDiskPosition.lean:35–36` 的 `¬(δ z = f i u ∧ δ w = f i u)`：无公共值即无解）。
所以这一步不必枚举 `f i`，也不必知道 `range f`。

**两处要注意，否则会写错**：
1. **必须用 cutoff translation**，`d_v = d + χ·v`，`χ ≡ 1` 于 `K₁`、`supp χ ⊂⊂ strictH`。
   直接整体平移会破坏 `∂H` 上的 germ `d = σ`。过渡区 `supp χ ∖ K₁` 不被 avoidance 覆盖，
   但 `hprotected` 只量化 `z ∈ K`，无妨——**前提是 §1 的三集关系成立**。
2. **`MixedTriplePosition.exists_double_separating_cutoffs`（:73）用不上**：它要求
   `p.1 ∈ W ∧ p.2 ∈ W`，而这里 `w ∈ ∂H ∉ W`。这里只能单侧平移，`σ(∂H)` 是冻结靶。
   不要误把 pair 版本套到 interior–boundary 对上。

**稳定性**（你们的 compact disjointness）成立：`d_v(K₁)` 与 `σ(∂H)` 紧且不交 ⟹ 距离 `ρ > 0`；
后续扰动支撑在 `strictH` 内且不动 `∂H`，故 sup 范数 `< ρ` 即保持 ✓。请把 `ρ` 显式取出传给下一步，
不要用"任意小"继承（004 §3.A 已记过同类问题）。

## 5. 最短可执行排序

1. **`σ|∂H` 单射 + 开直径避 `range f`**（§2 第三类 + §1 直径侧）。两者都从原 Whitney 圈
   "两弧各自嵌入、只在两端点相交、两 sheet 只在有限双点相交" 证出。**不要当输入。**
2. **`S` 泛化**：`FiniteWhitneySelfPosition` / `OrdinaryDiskPosition` /
   `TwoSidedOrdinaryPosition` 从 `closedBall 0 R` 改任意 compact `S`，取 `S=H, W=strictH`；
   同时按 §1 引入 `K₀/C/K₁` 三集，并把有限性/横截性结论改到 `K₁` 上。
3. **cutoff translation 给 `hprotected`**（§4），显式输出距离 `ρ`。
4. **M2′：上半圆侧的横截 + 远端排除**（§1）。**这是唯一真障碍**，也是 `hfinite` 与
   `K₁` 存在性的来源。技术复用 `StationaryRemoteExclusion`。
5. 复合 φ，组装终端入口（§3）。

1–3 可并行且不依赖 4；**4 是本轮真正的瓶颈**，建议 2 做完立刻转 4，不要先做 5。

## 6. 尚缺的几何条件（精确清单，取代 004 的 M 清单）

* **M2′**（未关闭，唯一真障碍）：`d` 沿上半圆与 stationary sheet 的横截性，给出
  `∂H` 的某个 collar 内（除弧本身）不碰 `range f`；配远端排除。
* **M5**（本次新增）：`InjOn σ ∂H`，须从原 Whitney 圈证出，不可当输入。
* **M6**（本次新增，可证）：开直径不碰 `range f`，由"两 sheet 只在有限双点相交"导出。
* **M3**（004 E2）：`hprotected` —— 由 §4 关闭，**可从清单移除**（待 Lean 落地）。

---

# 勘误（2026-10-17，应 Codex 反驳）

两项都成立，其中 Y1 是实质错误。只改本文件。

## Y1. §1 错：`exists_actual_boundary_band_map` **不在清盘之后，可前置使用**——撤回

重读 `whitney_boundary_realization/ActualBoundaryBands.lean:16–37`：假设表为
`f, hf : IsClosedMap f`、源 chart `a`、`σ χ T : Plane → FourSpace` 全局 `ContDiff ℝ ∞`、
`hmclean/hsclean`（clean 三列）、`hpm/hpp`（corner 正号）、`htarget/hformula`、
`Ja/hJa/hIJa/hashared`、`hafull`（全部原始 stationary 边界纤维）、`hdiam`。
**没有 `hclean`，没有 `BoundaryData` 输入，没有"已清盘"前提。**
带 `hclean` 的只是最终的 `ActualHalfDiskBoundaryData`。我把两者混为一谈，
由此得出的"band 位于清盘后"与"M2′ 是唯一真障碍"**两条论断都作废**。

### 你们要的那条验证：成立，而且是一行 `normSq` 矛盾

```lean
-- CleanOpenBandMap.lean:17
def stationaryModel : Set FourSpace := {p | Complex.normSq p.1 = 1 ∧ p.2.re = 0}
```

band 的结论含 `(∀ p : ↥(U∪V), F p ∈ range f ↔ p.val ∈ stationaryModel)`
与 `(∀ z, ∀ hz : (z,0) ∈ U∪V, F ⟨(z,0),hz⟩ = σ z)`。取 `p.val = (z,0)`，`z ∈ strictH`：

* `z ∈ strictH ⟹ ‖z‖ < 1 ⟹ Complex.normSq z < 1`，故 `Complex.normSq z = 1` 为假；
* 于是 `(z,0) ∉ stationaryModel`；
* 由 iff 得 `F ⟨(z,0),hz⟩ ∉ range f`；
* 由零截面等式得 **`σ z ∉ range f`**。 ∎

所以 `B = {(z,0) ∈ U∪V} ∩ J` 内、`d = σ` 时，`strictH ∩ B` **确实无外部交点**，
`K = H ∖ B` 紧且捕获全部旧 interior hits。**你们的前置 band 路线成立。**

**两条弧的不对称已经编码在 `stationaryModel` 里**（我 §1 那个观察的正确位置）：
`UpperArc.circle t = ⟨2t/(1+t²),(1-t²)/(1+t²)⟩` 的 `normSq ≡ 1`
（`(4t²+(1-t²)²)/(1+t²)² = (1+t²)²/(1+t²)² = 1`），故上半圆零截面落在 `stationaryModel` 内；
而 `boundaryAxis t = ((t:Plane),0)` 的 `normSq = t²`，**只在 `t = ±1` 等于 1**，
故开直径零截面不在 `stationaryModel` 内。该不对称不需要我额外论证。

### §1 中仍然成立、请保留的部分

* **`hdiam` 仍是 band 的输入**（第 32 行），不是它的输出。我 §6 的 **M6**
  （由"两 sheet 只在有限双点相交"导出开直径避 `range f`）仍是供给 `hdiam` 的正当途径。
* **band 自身的输入仍需整体构造**：`σ/χ/T` 的全局光滑、clean 三列、corner 正号、
  源 chart、`hafull`。这些是原始几何的构造义务，**不能写成原题已供给**。
* **nested 支持 / 间隙稳定仍需要**：`K₀`（plateau）/ `C`（支撑）/ `K₁`（外核），
  `C ⊆ K₁`、`K₀ ⊆ interior K₁`，结论在 `K₁` 上；并把紧不交距离 `ρ` **显式**取出传给下一步，
  不要用"任意小"继承。

## Y2. §3 错：不可用**全局** φ 预像

006 X4 已勘误 φ 只在 `D̄ → H` 双射（新公式的 `√T` 依赖 `y`，全局单射可能丢失）。
我 §3 又写 `E = φ⁻¹(E_d) ∪ {±1}` 并以"φ 双射"论证有限性——**错**，
非单射映射下有限集的全局预像不必有限。

**正确做法就是你们已编译的那个**：`Enew = corners ∪ ψ '' E_old`。
它的有限性是**函数像的有限性**，不需要任何单射性 ✓。可用的推导是：
`ψ ∘ φ = id` 成立于 `D̄∖{±1}`（那里 `θ ≡ 1`），故
`z ∈ D̄∖{±1}` 且 `z ∉ ψ '' E_old ⟹ φ z ∉ E_old`（否则 `z = ψ(φ z) ∈ ψ '' E_old`）。
**只用局部逆，不用全局双射。**

`hδsmooth` 也确认按你们的方式即可：`d` 全局 `ContDiff ℝ ∞` + φ 在 `ℂ∖{±1}` 光滑
⟹ `δ = d∘φ` 在 `ℂ∖{±1}` 光滑；而 `{±1} ⊆ Enew` 故 `(Enew)ᶜ ⊆ ℂ∖{±1}`，
于是 `ContDiffOn ℝ ∞ δ (Enew)ᶜ` ✓。**`ψ '' E_old` 一项只服务于浸入与纤维唯一性
（都只量化闭盘），与全局光滑无关。**

## Y3. 两处措辞更正

* 我 §2 末"请不要把 avoidance 加强成全盘嵌入"是多余提醒：你们一直只让 avoidance 供
  `hprotected`，从未混淆。删去该句。
* 同处"`E ≠ ∅`"是错的：`finite_self_position` 独立给有限 `E`，**`E` 可能为空**。
  正确表述只是"`E` 有限"，不含非空断言。

## Y4. 修正后的缺口清单（取代 §6）

* **M2′ 的 stationary 侧：由前置 band 供给，关闭**（Y1）。不再是障碍。
* **M5**（`InjOn σ ∂H`）：§2 的第三类 coincidence 仍需要它。注意 `ActualBoundaryBands`
  的 `hafull` 在 band 内部导出 `InjOn (fun t => σ (UpperArc.circle t)) (Icc (-1) 1)`，
  即**上半圆一侧已可由 band 输入覆盖**；仍缺的是直径侧与两弧交叉的单射性。
* **M6**（开直径避 `range f`，即供给 `hdiam`）：仍需，由"两 sheet 只在有限双点相交"导出。
* **M7（本次新增，替代原 M2′ 的地位）**：band 自身输入的整体构造——
  `σ/χ/T` 全局光滑、clean 三列、corner 正号、源 chart、`hafull`。**这是现在真正的前置瓶颈。**
* **M3**（`hprotected`）：由 §4 的 cutoff translation 关闭（待 Lean 落地）。

§5 的排序据此修正：第 4 步（"M2′ 上半圆横截 + 远端排除"）**删除**，
替换为 **M7：构造 band 的输入**；其余顺序不变，且 1–3 仍可与 M7 并行。
