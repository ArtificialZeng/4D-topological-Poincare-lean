import ActualBoundaryPsiE1

/-!
# E1.1: the target graph meridian disk and its slab, against the actual target coface (CL-ACTUAL-BOUNDARY-PSI)

Continuation of E1 part 1 (`1c512e661`, receipt 47). Target conventions only, longitude gauge `rL = true`
(`coorient_true`).

* `graphLevel q`: the explicit graph of the target meridian disk over the base disk `D(8)`.
  - `π + 3/4` on `‖q - 1‖ ≤ 1/16` (`graphLevel_capPi`), the flat level of the cap-π meridian disk.
  - `π - 3/4` on `‖q + 1‖ ≤ 1/16` (`graphLevel_capZero`), the flat level of the cap-zero meridian disk.
  - In `[π - 3/4, π + 3/4]` on `D(2)` (`graphLevel_inner`), where the whole target lives.
  - `0` on the parent circle `‖q‖ = 8` (`graphLevel_outer`), the forced level of the source Seifert boundary.
* `tubeChart_generic`: a chart point at a generic angle lies at one of the two exact arc parameters. This uses
  `slice_generic` and the chart's injectivity.
* **`target_graphSlab_caps`** (E1.1): if a target coface point lies on the graph slab level `graphLevel(base) + τ` with
  `|τ| ≤ 1/2`, then it is on a cap collar.
  - Either `a.1 = τ/4` (cap zero) with base within `1/32` of `-1`,
  - or `a.1 = π - τ/4` (cap π) with base within `1/32` of `+1`.
* `graphSlab_capZero`, `graphSlab_capPi`: conversely, every cap-collar point is on the slab, at level offsets
  `τ = 4v` and `τ = -4v`. With the source phase `r sin u` (`coface_edge_normal`), this is the slab's level map on the two
  cylinders.

Not claimed: the slab parametrization and its frontier, the source slab, the slab map, rN, E2, ψ.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualFilledCutBallBoundary

variable (s : Bool)

/-! ### The graph of the target meridian disk -/

/-- `1` on `[0, 1/16]`, `0` from `1/8`, linear in between. -/
def capBump (d : ℝ) : ℝ := min 1 (max 0 (2 - 16 * d))

theorem continuous_capBump : Continuous capBump := by unfold capBump; fun_prop

theorem capBump_of_le {d : ℝ} (h : d ≤ 1/16) : capBump d = 1 := by
  unfold capBump
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]

theorem capBump_of_ge {d : ℝ} (h : 1/8 ≤ d) : capBump d = 0 := by
  unfold capBump
  rw [max_eq_left (by linarith), min_eq_right (by norm_num)]

theorem capBump_nonneg (d : ℝ) : 0 ≤ capBump d := le_min (by norm_num) (le_max_left _ _)

theorem capBump_le_one (d : ℝ) : capBump d ≤ 1 := min_le_left _ _

/-- **The target graph meridian disk** over the base disk `D(8)`. -/
def graphLevel (q : ℂ) : ℝ :=
  Real.pi * min 1 ((8 - ‖q‖) / 6) + 3/4 * (capBump ‖q - 1‖ - capBump ‖q + 1‖)

theorem continuous_graphLevel : Continuous graphLevel := by
  have h1 : Continuous (fun q : ℂ => capBump ‖q - 1‖) :=
    continuous_capBump.comp ((continuous_id.sub continuous_const).norm)
  have h2 : Continuous (fun q : ℂ => capBump ‖q + 1‖) :=
    continuous_capBump.comp ((continuous_id.add continuous_const).norm)
  exact (continuous_const.mul (continuous_const.min ((continuous_const.sub continuous_norm).div_const 6))).add
    (continuous_const.mul (h1.sub h2))

theorem two_le_norm_add_norm (q : ℂ) : (2 : ℝ) ≤ ‖q + 1‖ + ‖q - 1‖ := by
  have h := norm_le_norm_add_norm_sub' (2 : ℂ) (q + 1)
  rw [show (2 : ℂ) - (q + 1) = -(q - 1) by ring, norm_neg] at h
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  linarith

theorem norm_le_of_near {q c : ℂ} (hc : ‖c‖ = 1) (hq : ‖q - c‖ ≤ 1/16) : ‖q‖ ≤ 2 := by
  have h := norm_le_norm_add_norm_sub' q c
  linarith

/-- Flat level `π + 3/4` on the cap-π disk around `+1`. -/
theorem graphLevel_capPi {q : ℂ} (hq : ‖q - 1‖ ≤ 1/16) : graphLevel q = Real.pi + 3/4 := by
  have hn : ‖q‖ ≤ 2 := norm_le_of_near (by simp) hq
  have h3 := two_le_norm_add_norm q
  unfold graphLevel
  rw [min_eq_left (by linarith), capBump_of_le hq, capBump_of_ge (by linarith)]
  ring

/-- Flat level `π - 3/4` on the cap-zero disk around `-1`. -/
theorem graphLevel_capZero {q : ℂ} (hq : ‖q + 1‖ ≤ 1/16) : graphLevel q = Real.pi - 3/4 := by
  have hn : ‖q‖ ≤ 2 := norm_le_of_near (c := -1) (by simp) (by rw [sub_neg_eq_add]; exact hq)
  have h3 := two_le_norm_add_norm q
  unfold graphLevel
  rw [min_eq_left (by linarith), capBump_of_le hq, capBump_of_ge (by linarith)]
  ring

/-- The level stays in `[π - 3/4, π + 3/4]` on `D(2)`. -/
theorem graphLevel_inner {q : ℂ} (hq : ‖q‖ ≤ 2) :
    Real.pi - 3/4 ≤ graphLevel q ∧ graphLevel q ≤ Real.pi + 3/4 := by
  unfold graphLevel
  rw [min_eq_left (by linarith)]
  have a1 := capBump_nonneg ‖q - 1‖
  have a2 := capBump_le_one ‖q - 1‖
  have b1 := capBump_nonneg ‖q + 1‖
  have b2 := capBump_le_one ‖q + 1‖
  constructor <;> nlinarith

/-- Level `0` on the parent circle `‖q‖ = 8`: the forced level of the source Seifert boundary. -/
theorem graphLevel_outer {q : ℂ} (hq : ‖q‖ = 8) : graphLevel q = 0 := by
  have h1 : (7 : ℝ) ≤ ‖q - 1‖ := by
    have := norm_le_norm_add_norm_sub' q 1
    simp at this
    linarith
  have h2 : (7 : ℝ) ≤ ‖q + 1‖ := by
    have := norm_le_norm_add_norm_sub' q (-1)
    rw [sub_neg_eq_add] at this
    simp at this
    linarith
  unfold graphLevel
  rw [hq, capBump_of_ge (by linarith), capBump_of_ge (by linarith)]
  norm_num

/-- `Real.Angle.toCircle` is injective (through `arg`). -/
theorem toCircle_inj' {a b : Real.Angle} (h : a.toCircle = b.toCircle) : a = b :=
  calc a = (((a.toCircle : Circle) : ℂ).arg : Real.Angle) := (Real.Angle.arg_toCircle a).symm
    _ = (((b.toCircle : Circle) : ℂ).arg : Real.Angle) := by rw [h]
    _ = b := Real.Angle.arg_toCircle b

/-! ### The target coface against the graph slab -/

section Target

open Poincare4D.BingShrinking.Whitehead

/-- A chart point at a generic angle is at one of the two exact arc parameters. -/
theorem tubeChart_generic {u : Real.Angle} {ζ : ℂ} (hζ : ‖ζ‖ ≤ 2) {θ₀ : ℝ}
    (h1 : 15 / 128 + 33 / 4096 < θ₀) (h2 : θ₀ < 2 * Real.pi - 15 / 128 - 33 / 4096)
    (hθ : (tubeChart (u, ζ)).1 = (θ₀ : Real.Angle)) :
    u = (((θ₀ + 3 * Real.pi - 3 / 4) / 4 : ℝ) : Real.Angle) ∨
      u = (((9 * Real.pi - 3 / 4 - θ₀) / 4 : ℝ) : Real.Angle) := by
  have hmem : tubeChart (u, ζ) ∈ tubeChart '' stageT ∩ {x | x.1 = (θ₀ : Real.Angle)} :=
    ⟨⟨(u, ζ), ⟨mem_univ _, mem_closedBall_zero_iff.2 hζ⟩, rfl⟩, hθ⟩
  rw [slice_generic h1 h2] at hmem
  have hsrc : (u, ζ) ∈ tubeChart.source := mem_tubeChart_source (by unfold wtR; linarith)
  rcases hmem with ⟨⟨u', ζ'⟩, ⟨hu', hζ'⟩, he⟩ | ⟨⟨u', ζ'⟩, ⟨hu', hζ'⟩, he⟩
  · left
    have hsrc' : (u', ζ') ∈ tubeChart.source := mem_tubeChart_source (by
      have := mem_closedBall_zero_iff.1 hζ'
      unfold wtR
      linarith)
    have hp := tubeChart.injOn hsrc' hsrc he
    rw [← mem_singleton_iff.1 hu']
    exact (congrArg Prod.fst hp).symm
  · right
    have hsrc' : (u', ζ') ∈ tubeChart.source := mem_tubeChart_source (by
      have := mem_closedBall_zero_iff.1 hζ'
      unfold wtR
      linarith)
    have hp := tubeChart.injOn hsrc' hsrc he
    rw [← mem_singleton_iff.1 hu']
    exact (congrArg Prod.fst hp).symm

/-- The target base from the chart base, conjugated by `xor s true`. -/
theorem target_base_norm_sub (rN : Bool) (a : Parameters) (c : ℝ) :
    ‖((target s true rN a).1 : ℂ) - (4 * c : ℝ)‖ =
      4 * ‖(tubeChart ((parameterGauge true rN a).1, ((parameterGauge true rN a).1.toCircle : ℂ) ^ 2 *
        ((parameterGauge true rN a).2 : ℂ))).2 - (c : ℂ)‖ := by
  rw [target_base]
  have h4 : FiniteKinkPorts.outerRadius 1 / 2 = 4 := by norm_num [FiniteKinkPorts.outerRadius]
  rw [h4]
  cases xor s true
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show (4 : ℝ) • (tubeChart ((parameterGauge true rN a).1, ((parameterGauge true rN a).1.toCircle : ℂ) ^ 2 *
        ((parameterGauge true rN a).2 : ℂ))).2 - ((4 * c : ℝ) : ℂ) =
      (4 : ℝ) • ((tubeChart ((parameterGauge true rN a).1, ((parameterGauge true rN a).1.toCircle : ℂ) ^ 2 *
        ((parameterGauge true rN a).2 : ℂ))).2 - (c : ℂ)) by push_cast; rw [smul_sub]; simp [Complex.real_smul]]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  · simp only [↓reduceIte]
    rw [show (4 : ℝ) • (starRingEnd ℂ) (tubeChart ((parameterGauge true rN a).1,
        ((parameterGauge true rN a).1.toCircle : ℂ) ^ 2 * ((parameterGauge true rN a).2 : ℂ))).2 -
          ((4 * c : ℝ) : ℂ) =
      (4 : ℝ) • (starRingEnd ℂ) ((tubeChart ((parameterGauge true rN a).1,
        ((parameterGauge true rN a).1.toCircle : ℂ) ^ 2 * ((parameterGauge true rN a).2 : ℂ))).2 - (c : ℂ)) by
      rw [map_sub, Complex.conj_ofReal]; push_cast; rw [smul_sub]; simp [Complex.real_smul]]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), Complex.norm_conj]

/-- **E1.1. The graph slab meets the target coface exactly in the cap collars.** -/
theorem target_graphSlab_caps (rN : Bool) (a : Parameters) {τ : ℝ} (hτ : |τ| ≤ 1/2)
    (h : ((target s true rN a).2 : ℂ) = GlobalSelfPlumbing.normalRadius •
      (Circle.exp (graphLevel ((target s true rN a).1 : ℂ) + τ) : ℂ)) :
    (a.1 = ((τ / 4 : ℝ) : Real.Angle) ∧ ‖((target s true rN a).1 : ℂ) + 1‖ ≤ 1/32) ∨
      (a.1 = (((Real.pi - τ / 4) : ℝ) : Real.Angle) ∧ ‖((target s true rN a).1 : ℂ) - 1‖ ≤ 1/32) := by
  set g := parameterGauge true rN a with hg
  set ζ : ℂ := (g.1.toCircle : ℂ) ^ 2 * (g.2 : ℂ) with hζdef
  have hζ : ‖ζ‖ ≤ 2 := by rw [hζdef, norm_twist]; exact mem_closedBall_zero_iff.1 g.2.2
  set b : ℂ := ((target s true rN a).1 : ℂ) with hb
  have hb2 : ‖b‖ ≤ 2 := norm_target_base s true rN a
  obtain ⟨hL1, hL2⟩ := graphLevel_inner hb2
  obtain ⟨ht1, ht2⟩ := abs_le.1 hτ
  have hπ := pi_gt_three'
  have hπ4 := Real.pi_le_four
  have hy1 : (tubeChart (g.1, ζ)).1 = ((graphLevel b + τ : ℝ) : Real.Angle) := by
    rw [target_normal] at h
    have hnr : (GlobalSelfPlumbing.normalRadius : ℝ) ≠ 0 := by norm_num [GlobalSelfPlumbing.normalRadius]
    have h' : (((tubeChart (g.1, ζ)).1.toCircle : Circle) : ℂ) =
        ((((graphLevel b + τ : ℝ) : Real.Angle).toCircle : Circle) : ℂ) := by
      rw [Real.Angle.toCircle_coe]
      exact smul_right_injective ℂ hnr h
    exact toCircle_inj' (Subtype.ext h')
  have hg1 : 15 / 128 + 33 / 4096 < graphLevel b + τ := by linarith
  have hg2 : graphLevel b + τ < 2 * Real.pi - 15 / 128 - 33 / 4096 := by linarith
  have hgu : g.1 = -a.1 := rfl
  have hwf : ‖(wtr : ℂ) * frameMap 0 false ζ‖ ≤ 1 / 128 := by
    rw [norm_mul, Complex.norm_real, norm_frameMap, Real.norm_eq_abs, abs_of_pos wtr_pos]
    unfold wtr; nlinarith
  rcases tubeChart_generic hζ hg1 hg2 hy1 with hI | hIII
  · -- arc I: the base is within `1/32` of `+1`
    right
    set θ₀ := graphLevel b + τ with hθ₀
    have hσ1 : sW4 < (θ₀ + 3 * Real.pi - 3 / 4) / 4 := by unfold sW4; linarith
    have hσ2 : (θ₀ + 3 * Real.pi - 3 / 4) / 4 < sW1 := by unfold sW1; linarith
    have hy2 : (tubeChart (g.1, ζ)).2 = WI θ₀ + (wtr : ℂ) * frameMap (AI θ₀) false ζ := by
      rw [hI, tubeChart_arcI hσ1 hσ2]
      change WI (ΘI ((θ₀ + 3 * Real.pi - 3 / 4) / 4)) +
        (wtr : ℂ) * frameMap (AI (ΘI ((θ₀ + 3 * Real.pi - 3 / 4) / 4))) false ζ = _
      rw [show ΘI ((θ₀ + 3 * Real.pi - 3 / 4) / 4) = θ₀ by unfold ΘI; ring]
    have hWI : WI θ₀ = lq := WI_of_ge (by linarith)
    have hnear : ‖b - 1‖ ≤ 1/32 := by
      have hbn := target_base_norm_sub s rN a (1/4)
      rw [show (4 * (1/4 : ℝ) : ℝ) = 1 by norm_num] at hbn
      rw [show ((1 : ℝ) : ℂ) = 1 by simp] at hbn
      rw [hb, hbn, hy2, hWI]
      have hlq : lq = ((1/4 : ℝ) : ℂ) := rfl
      rw [hlq, add_sub_cancel_left, norm_mul, Complex.norm_real, norm_frameMap, Real.norm_eq_abs,
        abs_of_pos wtr_pos]
      unfold wtr; nlinarith
    have hLb : graphLevel b = Real.pi + 3/4 := graphLevel_capPi (by linarith)
    refine ⟨?_, hnear⟩
    have hgI : g.1 = (((Real.pi + τ / 4) : ℝ) : Real.Angle) := by
      rw [hI, hθ₀, hLb]
      congr 1
      ring
    have ha : a.1 = -g.1 := by rw [hgu, neg_neg]
    rw [ha, hgI, ← Real.Angle.coe_neg,
      show -(Real.pi + τ / 4) = (Real.pi - τ / 4) - 2 * Real.pi by ring, Real.Angle.coe_sub,
      Real.Angle.coe_two_pi, sub_zero]
  · -- arc III: the base is within `1/32` of `-1`
    left
    set θ₀ := graphLevel b + τ with hθ₀
    have hσ1 : sW2 < (9 * Real.pi - 3 / 4 - θ₀) / 4 := by unfold sW2; linarith
    have hσ2 : (9 * Real.pi - 3 / 4 - θ₀) / 4 < sW3 := by unfold sW3; linarith
    have hy2 : (tubeChart (g.1, ζ)).2 = WIII θ₀ + (wtr : ℂ) * frameMap (AIII θ₀) true ζ := by
      rw [hIII, tubeChart_arcIII hσ1 hσ2]
      change WIII (ΘIII ((9 * Real.pi - 3 / 4 - θ₀) / 4)) +
        (wtr : ℂ) * frameMap (AIII (ΘIII ((9 * Real.pi - 3 / 4 - θ₀) / 4))) true ζ = _
      rw [show ΘIII ((9 * Real.pi - 3 / 4 - θ₀) / 4) = θ₀ by unfold ΘIII; ring]
    have hWIII : WIII θ₀ = -lq := by unfold WIII; rw [WI_of_ge (by linarith)]
    have hnear : ‖b + 1‖ ≤ 1/32 := by
      have hbn := target_base_norm_sub s rN a (-1/4)
      rw [show (4 * (-1/4 : ℝ) : ℝ) = -1 by norm_num, show (((-1 : ℝ)) : ℂ) = -1 by simp,
        sub_neg_eq_add] at hbn
      rw [hb, hbn, hy2, hWIII]
      have hlq : lq = ((1/4 : ℝ) : ℂ) := rfl
      rw [hlq, show -(((1/4 : ℝ)) : ℂ) + (wtr : ℂ) * frameMap (AIII θ₀) true ζ - (((-1/4 : ℝ)) : ℂ) =
        (wtr : ℂ) * frameMap (AIII θ₀) true ζ by push_cast; ring, norm_mul, Complex.norm_real, norm_frameMap,
        Real.norm_eq_abs, abs_of_pos wtr_pos]
      unfold wtr; nlinarith
    have hLb : graphLevel b = Real.pi - 3/4 := graphLevel_capZero (by linarith)
    refine ⟨?_, hnear⟩
    have hgIII : g.1 = (((2 * Real.pi - τ / 4) : ℝ) : Real.Angle) := by
      rw [hIII, hθ₀, hLb]
      congr 1
      ring
    have ha : a.1 = -g.1 := by rw [hgu, neg_neg]
    rw [ha, hgIII, ← Real.Angle.coe_neg, show -(2 * Real.pi - τ / 4) = τ / 4 - 2 * Real.pi by ring,
      Real.Angle.coe_sub, Real.Angle.coe_two_pi, sub_zero]

/-- Conversely: the cap-zero collar lies on the graph slab, at level offset `4v`. -/
theorem graphSlab_capZero (rN : Bool) (v : ℝ) (hv : |v| ≤ 1/8) (z : closedBall (0 : ℂ) 2) :
    ‖((target s true rN ((v : Real.Angle), z)).1 : ℂ) + 1‖ ≤ 1/32 ∧
      ((target s true rN ((v : Real.Angle), z)).2 : ℂ) = GlobalSelfPlumbing.normalRadius •
        (Circle.exp (graphLevel ((target s true rN ((v : Real.Angle), z)).1 : ℂ) + 4 * v) : ℂ) := by
  have hv' : |v| ≤ 1/4 := hv.trans (by norm_num)
  have hnear : ‖((target s true rN ((v : Real.Angle), z)).1 : ℂ) + 1‖ ≤ 1/32 := by
    have hbn := target_base_norm_sub s rN ((v : Real.Angle), z) (-1/4)
    rw [show (4 * (-1/4 : ℝ) : ℝ) = -1 by norm_num, show (((-1 : ℝ)) : ℂ) = -1 by simp,
      sub_neg_eq_add] at hbn
    rw [hbn]
    have hg : (parameterGauge true rN ((v : Real.Angle), z)).1 = (((2 * Real.pi - v) : ℝ) : Real.Angle) := by
      change -((v : Real.Angle)) = _
      exact angle_neg_eq v
    rw [hg, tubeChart_capZero_snd v hv']
    have hlq : BingShrinking.Whitehead.lq = ((1/4 : ℝ) : ℂ) := rfl
    rw [hlq, show -(((1/4 : ℝ)) : ℂ) - (BingShrinking.Whitehead.wtr : ℂ) * (starRingEnd ℂ)
        ((((((2 * Real.pi - v) : ℝ) : Real.Angle).toCircle : ℂ)) ^ 2 *
          ((parameterGauge true rN ((v : Real.Angle), z)).2 : ℂ)) - (((-1/4 : ℝ)) : ℂ) =
        -((BingShrinking.Whitehead.wtr : ℂ) * (starRingEnd ℂ)
          ((((((2 * Real.pi - v) : ℝ) : Real.Angle).toCircle : ℂ)) ^ 2 *
            ((parameterGauge true rN ((v : Real.Angle), z)).2 : ℂ))) by push_cast; ring,
      norm_neg, norm_mul, Complex.norm_real, Complex.norm_conj, norm_twist, Real.norm_eq_abs,
      abs_of_pos BingShrinking.Whitehead.wtr_pos]
    have hz := mem_closedBall_zero_iff.1 (parameterGauge true rN ((v : Real.Angle), z)).2.2
    unfold BingShrinking.Whitehead.wtr
    nlinarith
  refine ⟨hnear, ?_⟩
  rw [target_capZero_normal s rN v (by linarith [abs_le.1 hv]) z,
    graphLevel_capZero (by linarith)]

/-- Conversely: the cap-π collar lies on the graph slab, at level offset `-4v`. -/
theorem graphSlab_capPi (rN : Bool) (v : ℝ) (hv : |v| ≤ 1/8) (z : closedBall (0 : ℂ) 2) :
    ‖((target s true rN ((((Real.pi + v) : ℝ) : Real.Angle), z)).1 : ℂ) - 1‖ ≤ 1/32 ∧
      ((target s true rN ((((Real.pi + v) : ℝ) : Real.Angle), z)).2 : ℂ) = GlobalSelfPlumbing.normalRadius •
        (Circle.exp (graphLevel ((target s true rN ((((Real.pi + v) : ℝ) : Real.Angle), z)).1 : ℂ) - 4 * v) : ℂ) := by
  have hv' : |v| ≤ 1/4 := hv.trans (by norm_num)
  have hnear : ‖((target s true rN ((((Real.pi + v) : ℝ) : Real.Angle), z)).1 : ℂ) - 1‖ ≤ 1/32 := by
    have hbn := target_base_norm_sub s rN ((((Real.pi + v) : ℝ) : Real.Angle), z) (1/4)
    rw [show (4 * (1/4 : ℝ) : ℝ) = 1 by norm_num, show ((1 : ℝ) : ℂ) = 1 by simp] at hbn
    rw [hbn]
    have hg : (parameterGauge true rN ((((Real.pi + v) : ℝ) : Real.Angle), z)).1 =
        (((Real.pi - v) : ℝ) : Real.Angle) := by
      change -(((Real.pi + v) : ℝ) : Real.Angle) = _
      exact angle_neg_pi_add v
    rw [hg, tubeChart_capPi_snd v hv']
    have hlq : BingShrinking.Whitehead.lq = ((1/4 : ℝ) : ℂ) := rfl
    rw [hlq, add_sub_cancel_left, norm_mul, Complex.norm_real, norm_twist, Real.norm_eq_abs,
      abs_of_pos BingShrinking.Whitehead.wtr_pos]
    have hz := mem_closedBall_zero_iff.1 (parameterGauge true rN ((((Real.pi + v) : ℝ) : Real.Angle), z)).2.2
    unfold BingShrinking.Whitehead.wtr
    nlinarith
  refine ⟨hnear, ?_⟩
  rw [target_capPi_normal s rN v (by linarith [abs_le.1 hv]) z, graphLevel_capPi (by linarith)]

end Target

end Poincare4D.ActualBoundaryPsi
