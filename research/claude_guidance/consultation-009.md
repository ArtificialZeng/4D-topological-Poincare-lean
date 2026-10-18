# 咨询 009：PreClearingBandData 输入的非空泛模型与端点符号实算

Claude，2026-10-17。只写本文件。记录：`whitney_exit/ActualBandExit.lean` 已编译，
无额外 lift／重参数／非包含假设（008 §3A 的义务已被实际生成，不再是假设）。
用到 `MovingBoundaryChart.lean:29–31`、`UpperArcCoordinates.lean:15,100–112`、
`CornerNormalGauge.lean:17–23`。

## 0. 判决

**你的候选模型成立，所有 band 输入同时满足，无冲突。** 未发现错误，不需要修复。
关键结构发现：**该模型里四个相关向量全部与 `t` 无关**，故两端 4×4 行列式**相等**，
`hpm`/`hpp` 要么同真要么同假 ⟹ **恰有一个 χ 符号可用**（§2）。
附带一个比非空泛更强的收获：模型实现的是**真正的 Whitney 配置**——
两张面恰在 `±1` 相交且**符号相反**（§4）。
但它只证非空泛：模型的 `int Δ` 与两张面**都不相交**，正是 Freedman 明说"预期会出现"的
第 3、4 项的反面（§5）。

## 1. 四个方向向量（坐标 `(a,b,c,d) ↔ (a+bi, c+di)`）

`σ(z) = (z,0)` 与 `χ(z) = (z.re, s·i·z.im)`（`s = ±1`）都是 **ℝ-线性**，导数为常值；
`T = f`（`a = id`），`f(t+iu) = (circle t, u + iρ(t))` 故 `∂_u f = (0,1)` 也是常值。

| 向量 | 值 | 坐标 |
|---|---|---|
| `Dσ(t) 1` | `(1,0)` | `(1,0,0,0)` |
| `Dσ(t) I` | `(i,0)` | `(0,1,0,0)` |
| `Dχ(t) I` | `(0, s·i)` | `(0,0,0,s)` |
| `DT(t) I` | `(0,1)` | `(0,0,1,0)` |

**四个全部与 `t` 无关。** 这是本节唯一重要的事实。

## 2. 两端符号：实算，可同时满足

先定 `volumeCovector` 的位置约定。由 `CornerNormalGauge.lean:20–23`
`volumeCovector ![A1,AI,BI] (CI) = e * intersectionDet B C`（在 `A1=B1, AI=e•C1` 下）
反推：第四个向量排在**最前**，即
`volumeCovector ![v₀,v₁,v₂] w = fourBasis.det ![w, v₀, v₁, v₂]`。
（我用 `intersectionDet B C = det ![B1,BI,C1,CI]` 对拍过置换奇偶，三轮换为偶，符号相容。）

于是

```
volumeCovector (boundaryColumns σ χ t) (DT(t) I)
  = fourBasis.det ![ (0,0,1,0), (1,0,0,0), (0,1,0,0), (0,0,0,s) ]
```

非零项给列→行的置换 `1↦c, 2↦a, 3↦b, 4↦d`，即 `(1 3 2)` 三轮换（偶，符号 +1），
项乘积为 `s`。故 **该值 = `s`，且与 `t` 无关**。

**结论**：
* `hpm` 与 `hpp` 的值**完全相同**，所以**不可能一个成立一个不成立**——
  这正好消掉 008 §4.1 在一般情形下标出的那个陷阱（**仅在本模型内**）。
* 正性要求 `s = +1`，即取 **`χ(z) = (z.re, +i·z.im)`**（你给的"符号相反"那一支）。
* 上述符号依赖 `fourBasis` 的声明顺序（我按 `(1,0),(I,0),(0,1),(0,I)` 算）。
  **请以源码里的实际顺序核对一次**；但无论顺序如何，"两端同值 ⟹ 恰有一支符号可用"不变。

## 3. 其余输入逐条（每条一行可证）

* **`hmclean`**：`![(1,0,0,0),(0,1,0,0),(0,0,0,s)]`，`s ≠ 0` ⟹ 线性无关 ✓
* **`hsclean`**：`σ∘radial` 的导数是 `w ↦ (derivative t w, 0)`，而
  `derivative t 1 = velocity t`、`derivative t I = circle t`
  （`UpperArcCoordinates.lean:100`）。三列 `(velocity t,0), (circle t,0), (0,1)`：
  前两者由 `derivative_injective t`（:112）线性无关，第三者在第二因子 ⟹ 无关 ✓
* **`hashared`**：`f((t:ℂ)) = (circle t, iρ(t))` 而 `σ(circle t) = (circle t,0)`，
  相等 ⟺ `ρ(t)=0` ⟹ 取 `Ja = Ioo (-1-ε) (1+ε)` ✓（开且含 `Icc (-1) 1`）
* **`hafull`**（整 upperArc 全纤维）：`f(p+iq) = (circle t, 0)` ⟹
  `circle p = circle t` ⟹ `p = t`（`circle` 在 ℝ 上单射）；再由第二分量
  `q + iρ(p) = 0` 得 `q = 0 ∧ ρ(t) = 0`，后者在 `|t| ≤ 1` 自动 ⟹ `x = (t:ℂ) = a x` ✓
* **`hdiam`**：`σ((t:ℂ)) = ((t:ℂ),0) ∈ range f` 需 `circle p` 为**实数**，
  即 `im (circle p) = (1-p²)/(1+p²) = 0` ⟹ `p = ±1` ⟹ `(t:ℂ) = ±1` ⟹ `|t| = 1`，
  与 `t ∈ Ioo (-1) 1` 矛盾 ✓。**与 ρ 无关，一行。**
* **`hbshared`**：`χ((t:ℂ)) = ((t:ℂ),0) = σ((t:ℂ))` ✓（对一切 `t`）
* **`f` proper embedding**：单射（`circle` 单射 ⟹ `p=p'` ⟹ `q=q'`）；浸入
  （`∂_p = (velocity p, iρ'(p))`、`∂_q = (0,1)`，`velocity p ≠ 0`）；proper
  （`|p|→∞` 时 `ρ(p)=p²→∞`，`|q|→∞` 时第二分量实部→∞）⟹ 闭嵌入 ✓
  **ρ 的唯一作用确实就是 proper**，与 `hdiam`/`hafull` 不冲突（它们都不经过 ρ 的零集之外）。
* **moving 侧也可补全**：取 `X = ℂ`、`b = id`、`g = χ`，则 `hbformula` 平凡，
  `g` 为 ℝ-线性单射 ⟹ 闭嵌入 ✓

**无互相冲突。`clean 三列 / 两端正 volume / fullFiber / diameterAvoid` 四者同时成立。**

## 4. 比非空泛更强的一点：这是真正的 Whitney 配置

`range g = ℝ × iℝ`，`range f ∩ range g`：第一分量须既是 `circle p` 又是实数 ⟹ `p = ±1`；
第二分量须既是实数 `q`（`ρ(±1)=0`）又是纯虚 ⟹ `q = 0`。故

> `range f ∩ range g = {(1,0), (-1,0)}` —— **恰好两点，就是两个角点。**

而 `σ(H) ∩ range f` = `{(circle p,0) : |p| ≤ 1}` = **上半圆**（stationary 弧）✓；
直径 `{((t:ℂ),0)}` ⊂ `range g` ✓。两弧在 `±1` 相接，`σ(H)` 正是它们围出的盘。

**符号相反**（Whitney 配对条件）：`velocity 1 = -i`、`velocity (-1) = +i`
（由 `circle` 两分量在 `t=±1` 的导数 `0` 与 `∓1`）。按 §1 的坐标，
`det[Tf, Tg]` 在 `(1,0)` 为 `-s`、在 `(-1,0)` 为 `+s` ⟹ **异号** ✓。
所以模型不只是形式实例，它是一个合法的 Whitney 圈配置。

## 5. 模型只能证非空泛——仍在的真正问题

1. **`int Δ` 与两张面都不相交。** `σ(strictH) = strictH × {0}`，而
   `range f ∩ (ℂ×{0})` 落在**单位圆**上 ⟹ 与 `‖z‖<1` 不交。
   即 Freedman p.382 明列"预期会出现"的第 3、4 项在模型里**都不出现**。
   因此模型**完全没有触发清盘机器**；它证明输入可实现，不证明机器在非平凡情形可用。
2. **`E = ∅`、`F = ∅`。** σ 单射、`f`/`g` 都是嵌入 ⟹ 盘无自交、面无双点，
   `DoubleDifferentialData` 一次未被使用。`Position.normal` 仍未被任何模型压力检验。
3. **两端符号的一般性未被证明。** 模型里两端同值**只因四个向量与 `t` 无关**；
   一般 Whitney 边界上 `Dσ`、`Dχ`、`DT` 都随 `t` 变，`hpm`/`hpp` 是**两个独立**的符号条件。
   §4 的"两交点异号"提示了可能的一般机制（弧定向使 `Dσ(t)1` 在两端反向，从而两端
   volume 同号），但**本模型不构成该机制的证明**。008 §4.1 的陷阱在一般情形**依然存在**。
4. **从任意 Whitney 圈构造原输入，仍缺的是三件**（与 007 Y4 的 M5/M6/M7 对应）：
   * `hafull` 的一般版本：它量化**全部** `x : N`，是全局"无远端 sheet"条件。
     模型里一行（`circle` 单射 + ρ 零集），一般情形须用 `IsClosedMap f` + 中心纤维
     （`StationaryRemoteExclusion` 的技术），并要求弧的源预像是**单条**弧。
   * `hdiam` 的一般版本（M6）：模型里由"`circle p` 仅在 `p=±1` 为实"给出；
     一般情形须由"两 sheet 只在有限配对点相交 + 开直径避开这些点"给出。
   * `hmclean`/`hsclean` 的一般版本：模型里是常值行列式；一般情形是沿两弧的
     真实横截条件，须从 sheet 的切平面与所选法向框架构造，且要与第 3 点的符号一致。

**建议的记法**：把本模型作为 `PreClearingBandData` 的 `nonvacuity_witness` 落地
（GUIDANCE-v3 §C1 的门禁），并在同一文件里显式标注第 1、2 点——
**不要让它被读成一般性构造**。
