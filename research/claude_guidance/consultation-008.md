# 咨询 008：从前置 band 消去 ExitData 的规格审核

Claude，2026-10-17。只写本文件。记录：`CompactCapturedOrdinaryPosition.lean` 已官方 435 + 独审通过，
nested capture 已完成；`HalfDiskWholeInteriorFilling.lean` 初版已编译（仍在迭代）。
读了 `FiniteActualDiskClearing.lean:24–61`（StartData/ExitData/Position）、
`MovingBoundaryChart.lean:29–31`、`CleanDiskExitArc.lean:15`、`CleanOpenBandMap.lean:17`、
`UpperArcCoordinates.lean:15,17`。

## 0. 判决

**可以消去 ExitData 的额外输入。** 五个字段中有四个由 band 的现成假设**逐字对应**，
第五个（`transverse`）由 `hsclean` 加一条初等可逆性给出。
**`q` 必须在 upperArc 上不是选择，是被 `ExitData` 本身强制的**（§1）。
剩下两项真实义务（§3）+ 三个方向/定向陷阱（§4）。
**`Position.normal` 仍须独立 normal data，没有被消掉**（§5，附反例）。

## 1. `q ∈ upperArc` 是强制的（先确认你们的判断）

`ExitData` 有 `zero_mem : 0 ∈ chart.target`、`center : param 0 = δ q`、
`formula : ∀ x ∈ chart.source, f x = param (chart x)`。三者合起来给
`f (chart.symm 0) = param 0 = δ q`，即 **`δ q ∈ range f` 被 `ExitData` 自身蕴含**。
由 `hdiam`（开直径避 `range f`）得 `q` 不能在开直径上；角点 `±1` 处 `d∘φ` 不可微。
故 **`q` 只能取 upperArc 的非角点**。exit 必在 stationary 面上，与你们的判断一致。

## 2. 可直接复用的对应（四个字段逐字命中）

取 `t₀ ∈ Ioo (-1) 1`，`q := UpperArc.circle t₀`，`chart := a` 平移 `w ↦ w - t₀`，
`param := fun w => T (w + t₀)`。

| ExitData 字段 | 由谁供给 | 备注 |
|---|---|---|
| `smooth` | `hT : ContDiff ℝ ∞ T` | ✓ |
| `center : param 0 = δ q` | **`hashared t₀`**（需 `t₀ ∈ Ja`，由 `Icc (-1) 1 ⊆ Ja`） | 逐字 ✓ |
| `formula` | **`haformula`**：`x ∈ a.source ⟹ T (a x) = f (a.symm (a x)) = f x` | 逐字 ✓ |
| `unique` | **`hafull t₀`**：`f x = σ(circle t₀) ⟹ x ∈ a.source ∧ a x = t₀ ⟹ x = chart.symm 0` | 逐字 ✓ |
| `transverse` | **`hsclean t₀`** + §2.1 | 需一条初等引理 |
| `boundary` | `hashared` + **参数化重整**（§3 A） | 唯一真缺口 |

**这同时回答"whole stationary fiber unique"**：就是 `hafull`，它已经量化**全部** `x : N`，
不是局部版本。不需要另造。

### 2.1 `transverse` 的完整链（唯一需要补的初等引理）

```lean
def boundaryColumns (δ χ : Plane → FourSpace) (t : ℝ) : Fin 3 → FourSpace :=
  ![fderiv ℝ δ (t:Plane) 1, fderiv ℝ δ (t:Plane) Complex.I, fderiv ℝ χ (t:Plane) Complex.I]
```

`hsclean t₀ : LinearIndependent ℝ (boundaryColumns (σ ∘ UpperArc.radial) T t₀)` 直接给

> `fderiv ℝ T t₀ Complex.I ∉ LinearMap.range (fderiv ℝ (σ ∘ UpperArc.radial) t₀)`。

要换成 `ExitData.transverse` 的 `range (fderiv ℝ δ q)`，只需
**`fderiv ℝ UpperArc.radial (t₀ : ℂ)` 可逆**。这条是初等的：
`radial z = (1+z.im) • circle z.re`，在实轴上
`∂_x = circle' t₀`、`∂_y = circle t₀`；而 `‖circle t‖ = 1` ⟹ `circle' t ⊥ circle t`，
两者皆非零 ⟹ 线性无关 ⟹ 可逆 ✓。于是
`range (fderiv (σ∘radial) t₀) = range (fderiv σ (circle t₀)) = range (fderiv δ q)`
（后一步用 `d = σ` 于 `q` 的邻域）。**建议把这条可逆性单独立为引理，它会被多处用到。**

## 3. 两项仍需的真实义务

**A（主要缺口）`boundary` 的参数化重整。**
`boundaryCurve q u = q * exp (u·I)`（`CleanDiskExitArc.lean:15`）是**单位圆**的旋转参数，
而 `hashared` 给的是 `T (t:ℂ) = σ (UpperArc.circle t)`，用的是 `UpperArc.circle`。
故需一条 germ 级引理：存在 C^∞ 的 `s`，`s 0 = t₀`、`s' 0 ≠ 0`，且

> `∀ᶠ u : ℝ in 𝓝 0, φ (boundaryCurve (ψ q) u) = UpperArc.circle (s u)`。

然后把 `param`/`chart` 同时预复合一个保实轴、定 `0` 的 germ 微分同胚吸收 `s`。
可行性有据：006 §3(d) 给**上**半圆 ↦ H 的上半圆（故 `ψ q` 落在上单位半圆，不是直径侧 ✓），
`det Dφ = 1/2 ≠ 0` 于 `D̄∖{±1}` ⟹ 切向非退化 ⟹ `s' 0 ≠ 0` ✓。
**但这条目前不存在，必须写。它是消去 ExitData 的唯一实质工作。**

**B `hqother` 不被供给。** 终端要 `hqother : δ i (q i) ∉ otherDisks δ i`。
upperArc 是一维、`E` 有限 ⟹ `q ∉ E` 可选 ✓；但 `{t | σ (circle t) ∈ otherDisks}`
的有限性／可避性**没有**来源。需单独的一维 avoidance（与 007 §4 同一类，维数 1+2 = 3 < 4）。

**模型对齐（不是义务，但会卡编译）**：band 的 `a : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞`
带一般 `I : ModelWithCorners ℝ Plane H`，而 `ExitData.chart` 要
`PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) N ℂ ∞`。调用 band 时直接取 `I := 𝓘(ℝ,ℂ)`
（`FiniteActualDiskClearing` 的 variable 块本来就是 `[IsManifold 𝓘(ℝ,ℂ) ∞ N]` 无边）。

## 4. 定向/framing 陷阱（三条，都真实）

1. **`hpm/hpp` 把 co-orientation 钉死了。** 两者都是 `0 < volumeCovector (boundaryColumns σ χ (∓1)) (fderiv T (∓1) I)`，
   即两个角点处的 4×4 行列式同号为正。若下游重选 `UpperArc.circle` 的定向（`t ↦ -t`）
   或 `χ` 的法向符号，**其中一个会翻号**。arc 参数化定向与 `χ` 法向符号在 band 之后**不自由**。
2. **好消息：内点 `t₀` 不需要新的符号条件。** `hsclean` 在整个 `Icc (-1) 1` 上给三列线性无关，
   故相应行列式连续且不为零；由区间连通性其符号**沿弧恒定**，由 `hpm/hpp` 定号。
   不要在 `t₀` 处另加正性假设。
3. **`boundary` 对定向敏感，`transverse` 不敏感。**
   `transverse` 是"某向量不属于某子空间"，`I ↦ -I` 不改变它 ✓。
   但 `boundary` 要求实轴的 germ 与 `boundaryCurve q u` **同向**；若 §3A 的 `s' 0 < 0`，
   必须把 `chart` 复合 `w ↦ -w`（这会把 `I ↦ -I`，由上一句无害）。
   **修法明确，但必须显式做，否则 germ 等式方向错。**

## 5. `Position.normal` 仍须独立 normal data —— 附反例

你们的提醒正确，这里给出精确反例，请勿把它当已消掉。

`Position.normal : ∃ F, F.Finite ∧ (∀ x∉F, ∀ y, f y = f x → y = x) ∧ ∀ x∈F, DoubleDifferentialData f (f x)`。
它在两点上都**不**由"proper + 浸入 + 两两自横截"推出：

* **不只有 double point（反例）。** 现有 `hself` 形如
  `∀ p, p.1≠p.2 → δ p.1 = δ p.2 → Bijective (fderiv (difference δ δ) p)`，是**两两**横截。
  三个 2-平面在 ℝ⁴ 中可以两两横截：取 `ℝ²→ℝ²` 线性映射 `0, I, 2I` 的图
  `P_A = {(v,Av)}`；`P_A ∩ P_B = ker(A-B)` 方向，差 `I, 2I, I` 全可逆 ⟹ 两两只交于 0。
  故存在**三重点**而每对都横截。**两两自横截不排除三重点**，`DoubleDifferentialData` 不被蕴含。
* **`F.Finite` 也不自动。** proper + 浸入 + 两两横截只给双点集**离散且闭**；
  非紧 `N` 中的闭离散集可以是**无穷**的。有限性需要紧性/捕获型输入
  （你们刚完成的 nested capture 是正确的来源，但要显式接上）。

## 6. 最短实际签名

```lean
theorem exitData_of_band_upperArc
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo (-1:ℝ) 1)
    (f : N → Ambient) (σ T : ℂ → Ambient) (hT : ContDiff ℝ ∞ T)
    (a : PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) N ℂ ∞)
    (hatarget : ∀ t ∈ Icc (-1:ℝ) 1, (t:ℂ) ∈ a.target)
    (haformula : ∀ u ∈ a.target, T u = f (a.symm u))
    (hafull : ∀ t ∈ Icc (-1:ℝ) 1, ∀ x, f x = σ (UpperArc.circle t) →
      x ∈ a.source ∧ a x = (t:ℂ))
    (Ja : Set ℝ) (hIJa : Icc (-1:ℝ) 1 ⊆ Ja)
    (hashared : ∀ t ∈ Ja, T (t:ℂ) = σ (UpperArc.circle t))
    (hsclean : ∀ t ∈ Icc (-1:ℝ) 1,
      LinearIndependent ℝ (boundaryColumns (σ ∘ UpperArc.radial) T t))
    (d : ℂ → Ambient) (hdσ : ∀ᶠ z in 𝓝 (UpperArc.circle t₀), d z = σ z)
    (hreparam : ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ s 0 = t₀ ∧ fderiv ℝ s 0 1 ≠ 0 ∧
      ∀ᶠ u : ℝ in 𝓝 0,
        φ (boundaryCurve (ψ (UpperArc.circle t₀)) u) = UpperArc.circle (s u)) :
    Nonempty (ExitData f (d ∘ φ) (ψ (UpperArc.circle t₀)))
```

证明顺序：`radial` 可逆（§2.1）→ `transverse`；`hashared` → `center`；
`haformula` → `formula`；`hafull` → `unique`；`hreparam` + `hashared` → `boundary`（含 §4.3 的定向翻转）。
**`hreparam` 应当立刻被一条独立定理替换掉**（§3A），它是本轮唯一实质新工作；
`hqother`（§3B）与 `Position.normal`（§5）保持为**未关闭**，不要并入本定理。

---

# 勘误（2026-10-17，应 Codex 指正）

五项全部接受。只改本文件。§6 的签名与 §3A 的 `boundary` 重整义务保留不变。

## Z1. §2.1 两处更正

**(a) 不要新建引理——它已存在。** 我核对了
`UpperArcCoordinates.lean:100–112`：`derivative`、`hasFDerivAt_radial (t)`、
`derivative_injective (t)` 都已证好。§2.1 末"建议把这条可逆性单独立为引理"**删除**，
改为**直接复用** `hasFDerivAt_radial` + `derivative_injective`。
我重证 `circle' ⊥ circle` 的那段是多余的。

**(b) `range (D(d∘φ)) = range (Dσ)` 不能只由 `d = σ` 写等号。** 链式法则给
`D(d∘φ)(z) = Dd(φ z) ∘ Dφ(z)`，故

```
range (D(d∘φ)(z)) = (Dd (φ z)) '' (range (Dφ z))
```

要它等于 `range (Dd (φ z)) = range (Dσ (φ z))`，必须 **`Dφ z` 满射（即双射）**，
这由 006 已证的「φ 在 `D̄∖{±1}` 上 `det Dφ = 1/2`」提供——**必须显式引用该结论**，
`d = σ` 只负责把 `Dd` 换成 `Dσ`。§2.1 的等号链据此补一步。

## Z2. §4.2 整段推导不成立——删除

三个向量在 ℝ⁴ 中线性无关**不定义任何 4×4 行列式的符号**；没有独立的第四列，
`hsclean` 推不出我写的"沿弧 4×4 符号恒定"。**§4.2 作废。**
而 `ExitData.transverse` 只是"某向量不属于某二维子空间"，**与任何符号无关**，
所以删掉这段不影响 §2/§6 的链条——这正是应当采取的处理。

同时更正 §4.1 的措辞：`χ ↦ -χ`（法向取反）使 `boundaryColumns σ χ t` 的第三列
`Dχ(t) I ↦ -Dχ(t) I`，于是 `hpm` 与 `hpp` 的行列式**两端同时翻号**，
不是我写的"其中一个"。至于 arc 定向 `t ↦ -t` 的效果我没有实算，**不作断言**。
保留的只有一条：`hpm/hpp` 把 co-orientation 钉死，band 之后不要重选 `χ` 的法向符号。

## Z3. §4.3 `w ↦ -w` 不是必选操作

`s' 0 < 0` 时，精确 germ 可以**直接由包含 `s` 的那个局部坐标吸收**
（§3A 本来就要预复合一个保实轴、定 `0` 的 germ 微分同胚，`s` 的符号一并进去）。
是否另外复合 `w ↦ -w` **取决于具体坐标构造**，不是必须做的一步。
原文"必须把 `chart` 复合 `w ↦ -w`"改为："若所选坐标未吸收符号，可再复合 `w ↦ -w`；
`transverse` 对 `I ↦ -I` 不敏感，故该复合无害。"

## Z4. §5 两处更正

**(a) nested capture 不直接供给 `Position.normal` 的全局有限性。** 我在 §5 末写
"你们刚完成的 nested capture 是正确的来源"——不准确：
`CompactCapturedOrdinaryPosition` 捕获的是**辅助盘对 `f` 的交点**，
不是 `f` **自身**的全部双点。`N` 非紧时 `Position.normal` 的 `F.Finite`
仍需**独立的原始输入或独立的全局捕获**。该句改为此表述。

**(b) 三平面例子的地位要降一级。** `0, I, 2I` 的图两两横截，这是**线性代数层面**
说明"两两自横截 ⟹ 只有 double point"这个蕴含关系**不成立**，
因此 `DoubleDifferentialData` 不能被免费推出。
它**不是**此处连通 `ℂ` 源的已构造全局反例——它对应局部多片或源不连通的情形。
原文不应读作"存在三重点的构造"。§5 的结论（`normal` 仍须独立数据）不变，
但依据降为"蕴含关系未成立 + 闭离散集可无穷"，不含构造性断言。

## Z5. §1 删去多余断言

排除 `q` 取在角点，现由 `Enew ⊇ corners` 加 `hqE : q ∉ E` 即可。
§1 末"角点 `±1` 处 `d∘φ` 不可微"是多余的新断言，**删除**。
§1 保留的仍是那条真正强制的推理：`zero_mem + center + formula ⟹ δ q ∈ range f`，
配 `hdiam` 排除开直径 ⟹ `q` 在 upperArc 上。

## 保留不变

* **§3A 的 `boundary` 参数化重整**仍是本轮唯一实质新工作；记录你们将**实际生成**它，
  而不是把 `hreparam` 长期作为假设。
* **§3B `hqother`** 与 **§5 `Position.normal`** 保持未关闭，不并入 §6 的定理。
* §2 的四个逐字对应（`hashared`/`haformula`/`hafull`/`hsclean`）与 §6 签名不变。
