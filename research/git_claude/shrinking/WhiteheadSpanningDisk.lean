import WhiteheadTube

/-!
# The longitude clasp disk of the original Whitehead tube (route 1, first milestone)

Freedman 1982, §6, p. 407: "Each inclusion `b^j_k ⊂ b^j_{k-1,k}` is null homotopic so there is a collection of
immersed disks `Δ^j_k` with `∂Δ^j_k = c^j_k`, the core circle of `b^j_k`. A standard argument in 3-manifold topology
moves these disks by regular homotopy (relative to their boundaries) so that all double points (intersections and self
intersections) are simply clasps … in our situation, ramified Whitehead links in `S¹ × D²` and most obvious choices for
`Δ^j_k` are of this form already."

This file gives that disk for the ORIGINAL unshifted chart `tubeChart` of `WhiteheadTube` (no strand shift, no meridian
plane), in the 3-dimensional level `Real.Angle × ℂ`. Root's candidate (CL-WHITEHEAD-LONGITUDE-DISK):
`Ω = {(s, t) | |t| ≤ 1 ∧ a - d √(1 - t²) ≤ s ≤ b + d √(1 - t²)}` with `a = θB = -15/128`, `b = 2π + θA = 2π + 15/128`,
`d = wtε / 4 = 1/128`, and `Δ (s, t) = ((s : Angle), t · WI s)`. Here `s` is the unwrapped TARGET angle, not the source
parameter of the chart. Proved:

* `continuous_spanMap`; `spanMap_image_subset` (the image lies in `S¹ × D²(1/4)`), `spanMap_lift_mem_solidTorus`
  (every level slice `|y| ≤ 2` of it lies in the 4-dimensional parent `solidTorus 2`);
* `spanMap_image_spanEdge`: the image of the explicit edge `spanEdge = Ω \ spanInner` is EXACTLY the original core
  longitude `Set.range fun u => tubeChart (u, 0)`. Piecewise, with the original parametrizations `ΘI`, `ΘIII`, `φA`,
  `φB`: the side `t = 1` is arc I, `t = -1` is arc III, the right cap is hook A, the left cap is hook B
  (`tubeChart_zero_arcI`, `tubeChart_zero_arcIII`, `tubeChart_zero_hookA`, `tubeChart_zero_hookB`);
* `spanMap_eq_iff`: the exact collision law on `Ω` — two points have equal images iff they are equal or they are
  `(r, 0)` and `(r + 2π, 0)` with `r ∈ [-1/8, 1/8]`; `spanMap_doubleLocus`: the image double locus is the clasp arc
  `{((r : Angle), 0) | r ∈ [-1/8, 1/8]}`; `clasp_lower_end`, `clasp_upper_end`, `clasp_middle`: at `r = -1/8` the lower
  preimage lies on the edge and the upper one in `spanInner`, at `r = 1/8` the reverse, in between both lie in
  `spanInner`; `injOn_spanEdge`; `not_injOn_spanDomain`;
* the local clasp structure: `spanMap_image_inter_claspWindow` — in the slab `|θ| ≤ 1/4` the image is exactly the union
  of two explicit half-strips, `claspSheetLow` in the plane `Re w = 0` cut off by hook B and `claspSheetUp` in the
  plane `Im w = 0` cut off by hook A (`claspSheetLow_subset`, `claspSheetUp_subset`), and
  `claspSheetLow_inter_claspSheetUp`: the two sheets meet exactly along the clasp arc.

Not claimed here: `spanInner = interior Ω`, `spanEdge = frontier Ω`, compactness of `Ω` and a homeomorphism of `Ω` with
the closed 2-disk (the generic capsule producer DS047, not duplicated); smoothness of `Δ`; any embedded disk (`Δ` is not
injective), radial height, collar removal, local flatness, Cantor condition or properties (1)–(4) of p. 407.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead

open Set Metric Real

/-! ### The capsule and the spanning map -/

/-- Left end `a = θB = -15/128` of the straight sides. -/
def spanA : ℝ := -(15 / 128)
/-- Right end `b = 2π + θA = 2π + 15/128` of the straight sides. -/
def spanB : ℝ := 2 * π + 15 / 128
/-- Depth `d = wtε / 4 = 1/128` of the half-ellipse caps. -/
def spanD : ℝ := 1 / 128

/-- The cap offset `d √(1 - t²)` at height `t`. -/
def spanCap (t : ℝ) : ℝ := spanD * Real.sqrt (1 - t ^ 2)

/-- **The capsule** `Ω` (root's literal formula). -/
def spanDomain : Set (ℝ × ℝ) := {p | |p.2| ≤ 1 ∧ spanA - spanCap p.2 ≤ p.1 ∧ p.1 ≤ spanB + spanCap p.2}

/-- The strict inequalities. -/
def spanInner : Set (ℝ × ℝ) := {p | |p.2| < 1 ∧ spanA - spanCap p.2 < p.1 ∧ p.1 < spanB + spanCap p.2}

/-- The explicit edge: the sides `t = ±1` and the two half-ellipse caps. -/
def spanEdge : Set (ℝ × ℝ) := spanDomain \ spanInner

/-- **The spanning map** `Δ (s, t) = ((s : Angle), t · WI s)`. -/
def spanMap (p : ℝ × ℝ) : Real.Angle × ℂ := ((p.1 : Real.Angle), (p.2 : ℂ) * WI p.1)

theorem spanMap_apply (s t : ℝ) : spanMap (s, t) = ((s : Real.Angle), (t : ℂ) * WI s) := rfl

theorem mem_spanDomain {p : ℝ × ℝ} :
    p ∈ spanDomain ↔ |p.2| ≤ 1 ∧ spanA - spanCap p.2 ≤ p.1 ∧ p.1 ≤ spanB + spanCap p.2 := Iff.rfl

theorem mem_spanInner {p : ℝ × ℝ} :
    p ∈ spanInner ↔ |p.2| < 1 ∧ spanA - spanCap p.2 < p.1 ∧ p.1 < spanB + spanCap p.2 := Iff.rfl

theorem mem_spanEdge {p : ℝ × ℝ} : p ∈ spanEdge ↔ p ∈ spanDomain ∧ p ∉ spanInner := Iff.rfl

theorem spanD_pos : 0 < spanD := by norm_num [spanD]

theorem spanCap_nonneg (t : ℝ) : 0 ≤ spanCap t := mul_nonneg spanD_pos.le (Real.sqrt_nonneg _)

theorem spanCap_le (t : ℝ) : spanCap t ≤ spanD := by
  have h : Real.sqrt (1 - t ^ 2) ≤ 1 := by
    calc Real.sqrt (1 - t ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
      _ = 1 := Real.sqrt_one
  calc spanCap t = spanD * Real.sqrt (1 - t ^ 2) := rfl
    _ ≤ spanD * 1 := mul_le_mul_of_nonneg_left h spanD_pos.le
    _ = spanD := mul_one _

theorem spanCap_zero : spanCap 0 = spanD := by simp [spanCap]

theorem spanCap_of_abs_eq_one {t : ℝ} (ht : |t| = 1) : spanCap t = 0 := by
  have h : t ^ 2 = 1 := by rw [← sq_abs, ht, one_pow]
  simp [spanCap, h]

theorem spanDomain_bounds {p : ℝ × ℝ} (hp : p ∈ spanDomain) : -(1 / 8) ≤ p.1 ∧ p.1 ≤ 2 * π + 1 / 8 := by
  have h := spanCap_le p.2
  obtain ⟨_, h1, h2⟩ := mem_spanDomain.1 hp
  simp only [spanA, spanB, spanD] at h h1 h2
  constructor <;> linarith

theorem spanInner_subset : spanInner ⊆ spanDomain := fun _ hp =>
  mem_spanDomain.2 ⟨(mem_spanInner.1 hp).1.le, (mem_spanInner.1 hp).2.1.le, (mem_spanInner.1 hp).2.2.le⟩

/-! ### Continuity and the parent solid torus -/

theorem continuous_spanMap : Continuous spanMap :=
  (Real.Angle.continuous_coe.comp continuous_fst).prodMk
    ((Complex.continuous_ofReal.comp continuous_snd).mul (continuous_WI.comp continuous_fst))

theorem norm_WI_le (θ : ℝ) : ‖WI θ‖ ≤ 1 / 4 := by
  have h := Complex.norm_le_abs_re_add_abs_im (WI θ)
  have h0 : 0 ≤ kapS θ := clamp01_nonneg _
  have h1 : kapS θ ≤ 1 := clamp01_le_one _
  rw [WI_re, WI_im, abs_of_nonneg (show (0 : ℝ) ≤ kapS θ / 4 by linarith),
    abs_of_nonneg (show (0 : ℝ) ≤ (1 - kapS θ) / 4 by linarith)] at h
  linarith

theorem norm_spanMap_snd_le {p : ℝ × ℝ} (hp : |p.2| ≤ 1) : ‖(spanMap p).2‖ ≤ 1 / 4 := by
  show ‖(p.2 : ℂ) * WI p.1‖ ≤ 1 / 4
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |p.2| * ‖WI p.1‖ ≤ 1 * (1 / 4) := mul_le_mul hp (norm_WI_le _) (norm_nonneg _) zero_le_one
    _ = 1 / 4 := one_mul _

/-- **Parent containment**: the image lies in the solid torus `S¹ × D²(1/4)` of the 3-dimensional level. -/
theorem spanMap_image_subset :
    spanMap '' spanDomain ⊆ (univ : Set Real.Angle) ×ˢ closedBall (0 : ℂ) (1 / 4) := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨mem_univ _, mem_closedBall_zero_iff.2 (norm_spanMap_snd_le (mem_spanDomain.1 hp).1)⟩

/-- Every level slice `|y| ≤ 2` of the image lies in the 4-dimensional parent `solidTorus 2`. -/
theorem spanMap_lift_mem_solidTorus {p : ℝ × ℝ} (hp : p ∈ spanDomain) {y : ℝ} (hy : |y| ≤ 2) :
    (((spanMap p).1, y, (spanMap p).2) : Ambient) ∈ solidTorus 2 := by
  rw [mem_solidTorus]
  show ‖((y, (spanMap p).2) : ℝ × ℂ)‖ ≤ 2
  rw [norm_prod_le_iff, Real.norm_eq_abs]
  exact ⟨hy, (norm_spanMap_snd_le (mem_spanDomain.1 hp).1).trans (by norm_num)⟩

/-! ### The original core longitude, piece by piece -/

theorem frameMap_apply_zero (α : ℝ) (cj : Bool) : frameMap α cj 0 = 0 := by
  unfold frameMap
  cases cj <;> simp

theorem arcMap_zero (W : ℝ → ℂ) (A : ℝ → ℝ) (cj : Bool) (θ : ℝ) :
    arcMap W A cj θ 0 = ((θ : Real.Angle), W θ) := by
  simp [arcMap, frameMap_apply_zero]

/-- Arc I of the core is the side `t = 1`. -/
theorem tubeChart_zero_arcI {σ : ℝ} (h1 : sW4 < σ) (h2 : σ < sW1) :
    tubeChart ((σ : Real.Angle), 0) = spanMap (ΘI σ, 1) := by
  have hp := pi_gt'
  rw [tubeChart_apply, spanMap_apply, Complex.ofReal_one, one_mul]
  rcases le_or_gt σ mI with h | h
  · rw [tubeF_Ia (p := ((σ : Real.Angle), (0 : ℂ))) (s := σ) rfl h1 h,
      pIa_apply (x := ((σ : Real.Angle), (0 : ℂ))) (s := σ) rfl
        (by rw [cIa_eq]; unfold sW4 at h1; linarith) (by rw [cIa_eq]; unfold mI at h; linarith),
      arcMap_zero]
  · rw [tubeF_Ib (p := ((σ : Real.Angle), (0 : ℂ))) (s := σ) rfl h h2,
      pIb_apply (x := ((σ : Real.Angle), (0 : ℂ))) (s := σ) rfl
        (by rw [cIb_eq]; unfold mI at h; linarith) (by rw [cIb_eq]; unfold sW1 at h2; linarith),
      arcMap_zero]

/-- Arc III of the core is the side `t = -1`. -/
theorem tubeChart_zero_arcIII {σ : ℝ} (h1 : sW2 < σ) (h2 : σ < sW3) :
    tubeChart ((σ : Real.Angle), 0) = spanMap (ΘIII σ, -1) := by
  have hp := pi_gt'
  have e : (((-1 : ℝ)) : ℂ) * WI (ΘIII σ) = WIII (ΘIII σ) := by simp [WIII]
  rw [tubeChart_apply, spanMap_apply, e]
  rcases le_or_gt σ mIII with h | h
  · rw [tubeF_IIIa (p := ((σ : Real.Angle), (0 : ℂ))) (s := σ) rfl h1 h,
      pIIIa_apply (x := ((σ : Real.Angle), (0 : ℂ))) (s := σ) rfl
        (by rw [cIIIa_eq]; unfold sW2 at h1; linarith) (by rw [cIIIa_eq]; unfold mIII at h; linarith),
      arcMap_zero]
  · rw [tubeF_IIIb (p := ((σ : Real.Angle), (0 : ℂ))) (s := σ) rfl h h2,
      pIIIb_apply (x := ((σ : Real.Angle), (0 : ℂ))) (s := σ) rfl
        (by rw [cIIIb_eq]; unfold mIII at h; linarith) (by rw [cIIIb_eq]; unfold sW3 at h2; linarith),
      arcMap_zero]

theorem φA_mem {σ : ℝ} (h1 : sW1 ≤ σ) (h2 : σ ≤ sW2) : -(π / 2) ≤ φA σ ∧ φA σ ≤ π / 2 := by
  have hk := κH_pos
  have hm := κH_mul_LH
  have h3 : σ - cA ≤ LH / 2 := by rw [sW2_eq] at h2; linarith
  have h4 : -(LH / 2) ≤ σ - cA := by unfold cA; linarith
  have h5 := mul_le_mul_of_nonneg_left h3 hk.le
  have h6 := mul_le_mul_of_nonneg_left h4 hk.le
  unfold φA
  constructor <;> nlinarith

theorem φB_mem {σ : ℝ} (h1 : sW3 ≤ σ) (h2 : σ ≤ sW4 + 2 * π) : -(π / 2) ≤ φB σ ∧ φB σ ≤ π / 2 := by
  have hk := κH_pos
  have hm := κH_mul_LH
  have h3 : σ - cB ≤ LH / 2 := by rw [sW4_eq] at h2; linarith
  have h4 : -(LH / 2) ≤ σ - cB := by unfold cB; linarith
  have h5 := mul_le_mul_of_nonneg_left h3 hk.le
  have h6 := mul_le_mul_of_nonneg_left h4 hk.le
  unfold φB
  constructor <;> nlinarith

theorem abs_sub_cA_le {σ : ℝ} (h1 : sW1 ≤ σ) (h2 : σ ≤ sW2) : -π < σ - cA ∧ σ - cA ≤ π := by
  have hp := pi_gt'
  have h3 : σ - cA ≤ LH / 2 := by rw [sW2_eq] at h2; linarith
  have h4 : -(LH / 2) ≤ σ - cA := by unfold cA; linarith
  unfold LH at h3 h4
  constructor <;> linarith

theorem abs_sub_cB_le {σ : ℝ} (h1 : sW3 ≤ σ) (h2 : σ ≤ sW4 + 2 * π) : -π < σ - cB ∧ σ - cB ≤ π := by
  have hp := pi_gt'
  have h3 : σ - cB ≤ LH / 2 := by rw [sW4_eq] at h2; linarith
  have h4 : -(LH / 2) ≤ σ - cB := by unfold cB; linarith
  unfold LH at h3 h4
  constructor <;> linarith

/-- Hook A of the core is the right cap `s = b + d √(1 - t²)` (`t = sin (φA σ)`). -/
theorem tubeChart_zero_hookA {σ : ℝ} (h1 : sW1 ≤ σ) (h2 : σ ≤ sW2) :
    tubeChart ((σ : Real.Angle), 0) = spanMap (spanB + spanCap (Real.sin (φA σ)), Real.sin (φA σ)) := by
  obtain ⟨hφ1, hφ2⟩ := φA_mem h1 h2
  obtain ⟨hc1, hc2⟩ := abs_sub_cA_le h1 h2
  have hcos : spanCap (Real.sin (φA σ)) = spanD * Real.cos (φA σ) := by
    rw [spanCap, ← Real.cos_eq_sqrt_one_sub_sin_sq hφ1 hφ2]
  have hW : WI (spanB + spanD * Real.cos (φA σ)) = lq := by
    apply WI_of_ge
    have := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hφ1 hφ2
    have hp := pi_gt'
    unfold spanB spanD
    linarith
  rw [tubeChart_apply, hcos, spanMap_apply, hW,
    tubeF_HA (p := ((σ : Real.Angle), (0 : ℂ))) (s := σ) rfl h1 h2,
    pHA_apply (x := ((σ : Real.Angle), (0 : ℂ))) (s := σ) rfl hc1 hc2]
  refine Prod.ext ?_ ?_
  · show (θA : Real.Angle) + ((wtε * ((1 / 4 + wtr * (0 : ℂ).re) * Real.cos (φA σ)) : ℝ) : Real.Angle) =
      ((spanB + spanD * Real.cos (φA σ) : ℝ) : Real.Angle)
    rw [← Real.Angle.coe_add, show spanB + spanD * Real.cos (φA σ) =
        (θA + wtε * ((1 / 4 + wtr * (0 : ℂ).re) * Real.cos (φA σ))) + 2 * π by
          simp only [Complex.zero_re]; unfold spanB spanD θA wtε; ring,
      Real.Angle.coe_add _ (2 * π), Real.Angle.coe_two_pi, add_zero]
  · show ((((1 / 4 + wtr * (0 : ℂ).re) * Real.sin (φA σ) : ℝ) : ℂ) + ((wtr * (0 : ℂ).im : ℝ) : ℂ) * Complex.I) =
      ((Real.sin (φA σ) : ℝ) : ℂ) * lq
    simp only [Complex.zero_re, Complex.zero_im, mul_zero, add_zero, Complex.ofReal_zero, zero_mul, lq]
    push_cast
    ring

/-- Hook B of the core is the left cap `s = a - d √(1 - t²)` (`t = sin (φB σ)`). -/
theorem tubeChart_zero_hookB {σ : ℝ} (h1 : sW3 ≤ σ) (h2 : σ ≤ sW4 + 2 * π) :
    tubeChart ((σ : Real.Angle), 0) = spanMap (spanA - spanCap (Real.sin (φB σ)), Real.sin (φB σ)) := by
  obtain ⟨hφ1, hφ2⟩ := φB_mem h1 h2
  obtain ⟨hc1, hc2⟩ := abs_sub_cB_le h1 h2
  have hcos : spanCap (Real.sin (φB σ)) = spanD * Real.cos (φB σ) := by
    rw [spanCap, ← Real.cos_eq_sqrt_one_sub_sin_sq hφ1 hφ2]
  have hW : WI (spanA - spanD * Real.cos (φB σ)) = liq := by
    apply WI_of_le
    have := Real.cos_nonneg_of_neg_pi_div_two_le_of_le hφ1 hφ2
    unfold spanA spanD
    linarith
  rw [tubeChart_apply, hcos, spanMap_apply, hW,
    tubeF_HB (p := ((σ : Real.Angle), (0 : ℂ))) (s := σ) rfl h1 h2,
    pHB_apply (x := ((σ : Real.Angle), (0 : ℂ))) (s := σ) rfl hc1 hc2]
  refine Prod.ext ?_ ?_
  · show (θB : Real.Angle) + ((-wtε * ((1 / 4 + wtr * (0 : ℂ).re) * Real.cos (φB σ)) : ℝ) : Real.Angle) =
      ((spanA - spanD * Real.cos (φB σ) : ℝ) : Real.Angle)
    rw [← Real.Angle.coe_add]
    congr 1
    simp only [Complex.zero_re]
    unfold θB spanA spanD wtε
    ring
  · show ((((1 / 4 + wtr * (0 : ℂ).re) * Real.sin (φB σ) : ℝ) : ℂ) * Complex.I - ((wtr * (0 : ℂ).im : ℝ) : ℂ)) =
      ((Real.sin (φB σ) : ℝ) : ℂ) * liq
    simp only [Complex.zero_re, Complex.zero_im, mul_zero, add_zero, Complex.ofReal_zero, sub_zero, liq]
    push_cast
    ring

/-! ### The boundary identity -/

/-- Every point of the original core is the image of an edge point. -/
theorem tubeChart_zero_mem_image (u : Real.Angle) : tubeChart (u, 0) ∈ spanMap '' spanEdge := by
  have hp := pi_gt'
  obtain ⟨σ, hs1, hs2, rfl⟩ : ∃ σ : ℝ, sW4 < σ ∧ σ ≤ sW4 + 2 * π ∧ (σ : Real.Angle) = u :=
    ⟨sOf u, (sOf_mem u).1, (sOf_mem u).2, coe_sOf u⟩
  rcases lt_or_ge σ sW1 with h1 | h1
  · refine ⟨(ΘI σ, 1), mem_spanEdge.2 ⟨mem_spanDomain.2 ⟨by norm_num, ?_, ?_⟩, fun h => ?_⟩,
      (tubeChart_zero_arcI hs1 h1).symm⟩
    · show spanA - spanCap 1 ≤ ΘI σ
      rw [spanCap_of_abs_eq_one abs_one]; unfold spanA ΘI; unfold sW4 at hs1; linarith
    · show ΘI σ ≤ spanB + spanCap 1
      rw [spanCap_of_abs_eq_one abs_one]; unfold spanB ΘI; unfold sW1 at h1; linarith
    · have h' := (mem_spanInner.1 h).1
      norm_num at h'
  · rcases le_or_gt σ sW2 with h2 | h2
    · refine ⟨(spanB + spanCap (Real.sin (φA σ)), Real.sin (φA σ)),
        mem_spanEdge.2 ⟨mem_spanDomain.2 ⟨abs_sin_le_one _, ?_, le_rfl⟩, fun h => ?_⟩,
        (tubeChart_zero_hookA h1 h2).symm⟩
      · have := spanCap_nonneg (Real.sin (φA σ))
        show spanA - spanCap (Real.sin (φA σ)) ≤ spanB + spanCap (Real.sin (φA σ))
        unfold spanA spanB; linarith
      · exact lt_irrefl _ (mem_spanInner.1 h).2.2
    · rcases lt_or_ge σ sW3 with h3 | h3
      · refine ⟨(ΘIII σ, -1), mem_spanEdge.2 ⟨mem_spanDomain.2 ⟨by norm_num, ?_, ?_⟩, fun h => ?_⟩,
          (tubeChart_zero_arcIII h2 h3).symm⟩
        · show spanA - spanCap (-1) ≤ ΘIII σ
          rw [spanCap_of_abs_eq_one (by norm_num)]; unfold spanA ΘIII; unfold sW3 at h3; linarith
        · show ΘIII σ ≤ spanB + spanCap (-1)
          rw [spanCap_of_abs_eq_one (by norm_num)]; unfold spanB ΘIII; unfold sW2 at h2; linarith
        · have h' := (mem_spanInner.1 h).1
          norm_num at h'
      · refine ⟨(spanA - spanCap (Real.sin (φB σ)), Real.sin (φB σ)),
          mem_spanEdge.2 ⟨mem_spanDomain.2 ⟨abs_sin_le_one _, le_rfl, ?_⟩, fun h => ?_⟩,
          (tubeChart_zero_hookB h3 hs2).symm⟩
        · have := spanCap_nonneg (Real.sin (φB σ))
          show spanA - spanCap (Real.sin (φB σ)) ≤ spanB + spanCap (Real.sin (φB σ))
          unfold spanA spanB; linarith
        · exact lt_irrefl _ (mem_spanInner.1 h).2.1

/-- Every edge point is carried onto the original core. -/
theorem exists_tubeChart_zero_eq {p : ℝ × ℝ} (hp : p ∈ spanEdge) :
    ∃ u : Real.Angle, tubeChart (u, 0) = spanMap p := by
  have hπ := pi_gt'
  obtain ⟨s, t⟩ := p
  obtain ⟨hd, hni⟩ := mem_spanEdge.1 hp
  obtain ⟨ht, hl, hu⟩ := mem_spanDomain.1 hd
  simp only at ht hl hu
  have ht' := abs_le.1 ht
  have hφ1 := Real.neg_pi_div_two_le_arcsin t
  have hφ2 := Real.arcsin_le_pi_div_two t
  have hk := κH_pos
  have hm := κH_mul_LH
  have hq1 : Real.arcsin t / κH ≤ LH / 2 := by rw [div_le_iff₀ hk]; nlinarith
  have hq2 : -(LH / 2) ≤ Real.arcsin t / κH := by rw [le_div_iff₀ hk]; nlinarith
  by_cases hA : s = spanA - spanCap t
  · refine ⟨((cB + Real.arcsin t / κH : ℝ) : Real.Angle), ?_⟩
    have e : φB (cB + Real.arcsin t / κH) = Real.arcsin t := by
      have e' : κH * (cB + Real.arcsin t / κH - cB) = κH * (Real.arcsin t / κH) := by ring
      unfold φB
      rw [e', mul_comm, div_mul_cancel₀ _ hk.ne']
    rw [tubeChart_zero_hookB (by unfold cB; linarith) (by rw [sW4_eq]; linarith), e,
      Real.sin_arcsin ht'.1 ht'.2, hA]
  · by_cases hB : s = spanB + spanCap t
    · refine ⟨((cA - Real.arcsin t / κH : ℝ) : Real.Angle), ?_⟩
      have e : φA (cA - Real.arcsin t / κH) = Real.arcsin t := by
        have e' : -κH * (cA - Real.arcsin t / κH - cA) = κH * (Real.arcsin t / κH) := by ring
        unfold φA
        rw [e', mul_comm, div_mul_cancel₀ _ hk.ne']
      rw [tubeChart_zero_hookA (by unfold cA; linarith) (by rw [sW2_eq]; linarith), e,
        Real.sin_arcsin ht'.1 ht'.2, hB]
    · have hl' : spanA - spanCap t < s := lt_of_le_of_ne hl (fun h => hA h.symm)
      have hu' : s < spanB + spanCap t := lt_of_le_of_ne hu hB
      have habs : |t| = 1 :=
        le_antisymm ht (not_lt.1 fun h => hni (mem_spanInner.2 ⟨h, hl', hu'⟩))
      rw [spanCap_of_abs_eq_one habs] at hl' hu'
      rcases (abs_eq zero_le_one).1 habs with rfl | rfl
      · refine ⟨(((s + 3 * π - 3 / 4) / 4 : ℝ) : Real.Angle), ?_⟩
        have e : ΘI ((s + 3 * π - 3 / 4) / 4) = s := by unfold ΘI; ring
        rw [tubeChart_zero_arcI (by unfold sW4; unfold spanA at hl'; linarith)
          (by unfold sW1; unfold spanB at hu'; linarith), e]
      · refine ⟨(((9 * π - 3 / 4 - s) / 4 : ℝ) : Real.Angle), ?_⟩
        have e : ΘIII ((9 * π - 3 / 4 - s) / 4) = s := by unfold ΘIII; ring
        rw [tubeChart_zero_arcIII (by unfold sW2; unfold spanB at hu'; linarith)
          (by unfold sW3; unfold spanA at hl'; linarith), e]

/-- **Boundary identity**: the explicit edge of the capsule is carried EXACTLY onto the original core longitude
`u ↦ tubeChart (u, 0)`. -/
theorem spanMap_image_spanEdge :
    spanMap '' spanEdge = Set.range fun u : Real.Angle => tubeChart (u, 0) := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨u, hu⟩ := exists_tubeChart_zero_eq hp
    exact ⟨u, hu⟩
  · rintro ⟨u, rfl⟩
    exact tubeChart_zero_mem_image u

/-! ### The exact collision law and the clasp arc -/

theorem re_add_im_mul_WI (s t : ℝ) : ((t : ℂ) * WI s).re + ((t : ℂ) * WI s).im = t / 4 := by
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, ← mul_add, WI_re_add_im]
  ring

theorem lq_re_eq : lq.re = 1 / 4 := by simp [lq]
theorem lq_im_eq : lq.im = 0 := by simp [lq]
theorem liq_re_eq : liq.re = 0 := by simp [liq]
theorem liq_im_eq : liq.im = 1 / 4 := by simp [liq]

theorem spanMap_clasp_eq (r : ℝ) : spanMap (r, 0) = ((r : Real.Angle), 0) := by
  simp [spanMap_apply]

theorem spanMap_clasp_shift_eq (r : ℝ) : spanMap (r + 2 * π, 0) = ((r : Real.Angle), 0) := by
  rw [spanMap_apply, Complex.ofReal_zero, zero_mul, Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]

/-- **The exact collision law**: two points of the capsule have the same image iff they are equal or they are
`(r, 0)` and `(r + 2π, 0)` with `r ∈ [-1/8, 1/8]`. -/
theorem spanMap_eq_iff {p q : ℝ × ℝ} (hp : p ∈ spanDomain) (hq : q ∈ spanDomain) :
    spanMap p = spanMap q ↔ p = q ∨ ∃ r ∈ Icc (-(1 / 8) : ℝ) (1 / 8),
      (p = (r, 0) ∧ q = (r + 2 * π, 0)) ∨ (q = (r, 0) ∧ p = (r + 2 * π, 0)) := by
  constructor
  · intro h
    have h1 : (p.1 : Real.Angle) = q.1 := congrArg Prod.fst h
    have h2 : (p.2 : ℂ) * WI p.1 = (q.2 : ℂ) * WI q.1 := congrArg Prod.snd h
    have ht : p.2 = q.2 := by
      have e := congrArg (fun z : ℂ => z.re + z.im) h2
      simp only [re_add_im_mul_WI] at e
      linarith
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h1
    obtain ⟨hp1, hp2⟩ := spanDomain_bounds hp
    obtain ⟨hq1, hq2⟩ := spanDomain_bounds hq
    have hπ := pi_gt'
    have hπ0 : (0 : ℝ) ≤ π := by linarith
    have hk1 : k < 2 := by
      by_contra hc
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast not_lt.1 hc
      nlinarith [mul_le_mul_of_nonneg_left hk' hπ0]
    have hk2 : -2 < k := by
      by_contra hc
      have hk' : (k : ℝ) ≤ -2 := by exact_mod_cast not_lt.1 hc
      nlinarith [mul_le_mul_of_nonneg_left hk' hπ0]
    interval_cases k
    · push_cast at hk
      have hWp : WI p.1 = liq := WI_of_le (by linarith)
      have hWq : WI q.1 = lq := WI_of_ge (by linarith)
      rw [hWp, hWq] at h2
      have e := congrArg Complex.re h2
      rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, liq_re_eq, lq_re_eq] at e
      have hq0 : q.2 = 0 := by linarith
      refine Or.inr ⟨p.1, ⟨hp1, by linarith⟩, Or.inl ⟨Prod.ext rfl (ht.trans hq0), Prod.ext ?_ hq0⟩⟩
      show q.1 = p.1 + 2 * π
      linarith
    · left
      push_cast at hk
      exact Prod.ext (by linarith) ht
    · push_cast at hk
      have hWp : WI p.1 = lq := WI_of_ge (by linarith)
      have hWq : WI q.1 = liq := WI_of_le (by linarith)
      rw [hWp, hWq] at h2
      have e := congrArg Complex.re h2
      rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, liq_re_eq, lq_re_eq] at e
      have hp0 : p.2 = 0 := by linarith
      refine Or.inr ⟨q.1, ⟨hq1, by linarith⟩, Or.inr ⟨Prod.ext rfl (ht.symm.trans hp0), Prod.ext ?_ hp0⟩⟩
      show p.1 = q.1 + 2 * π
      linarith
  · rintro (rfl | ⟨r, -, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · rfl
    · exact (spanMap_clasp_eq r).trans (spanMap_clasp_shift_eq r).symm
    · exact (spanMap_clasp_shift_eq r).trans (spanMap_clasp_eq r).symm

theorem clasp_mem_spanDomain {r : ℝ} (hr : r ∈ Icc (-(1 / 8) : ℝ) (1 / 8)) :
    (r, (0 : ℝ)) ∈ spanDomain ∧ (r + 2 * π, (0 : ℝ)) ∈ spanDomain := by
  have hπ := pi_gt'
  obtain ⟨h1, h2⟩ := hr
  refine ⟨mem_spanDomain.2 ⟨by simp, ?_, ?_⟩, mem_spanDomain.2 ⟨by simp, ?_, ?_⟩⟩ <;>
    simp only [spanCap_zero, spanA, spanB, spanD] <;> linarith

theorem clasp_ne (r : ℝ) : ((r, (0 : ℝ)) : ℝ × ℝ) ≠ (r + 2 * π, 0) := by
  intro h
  have h1 : r = r + 2 * π := congrArg Prod.fst h
  linarith [Real.pi_pos]

/-- **The image double locus** is exactly the clasp arc `{((r : Angle), 0) | r ∈ [-1/8, 1/8]}`. -/
theorem spanMap_doubleLocus :
    {x : Real.Angle × ℂ | ∃ p ∈ spanDomain, ∃ q ∈ spanDomain, p ≠ q ∧ spanMap p = x ∧ spanMap q = x} =
      (fun r : ℝ => ((r : Real.Angle), (0 : ℂ))) '' Icc (-(1 / 8)) (1 / 8) := by
  ext x
  constructor
  · rintro ⟨p, hp, q, hq, hne, rfl, hqx⟩
    rcases (spanMap_eq_iff hp hq).1 hqx.symm with h | ⟨r, hr, ⟨rfl, -⟩ | ⟨-, rfl⟩⟩
    · exact absurd h hne
    · exact ⟨r, hr, (spanMap_clasp_eq r).symm⟩
    · exact ⟨r, hr, (spanMap_clasp_shift_eq r).symm⟩
  · rintro ⟨r, hr, rfl⟩
    have hm := clasp_mem_spanDomain hr
    exact ⟨_, hm.1, _, hm.2, clasp_ne r, spanMap_clasp_eq r, spanMap_clasp_shift_eq r⟩

/-- At the end `r = -1/8` of the clasp arc the lower preimage lies on the edge, the upper one strictly inside. -/
theorem clasp_lower_end :
    ((-(1 / 8) : ℝ), (0 : ℝ)) ∈ spanEdge ∧ ((-(1 / 8) + 2 * π : ℝ), (0 : ℝ)) ∈ spanInner := by
  have hπ := pi_gt'
  refine ⟨mem_spanEdge.2 ⟨(clasp_mem_spanDomain ⟨le_rfl, by norm_num⟩).1, fun h => ?_⟩,
    mem_spanInner.2 ⟨by simp, ?_, ?_⟩⟩
  · have h' := (mem_spanInner.1 h).2.1
    simp only [spanCap_zero, spanA, spanD] at h'
    norm_num at h'
  · simp only [spanCap_zero, spanA, spanD]; linarith
  · simp only [spanCap_zero, spanB, spanD]; linarith

/-- At the end `r = 1/8` of the clasp arc the lower preimage lies strictly inside, the upper one on the edge. -/
theorem clasp_upper_end :
    ((1 / 8 : ℝ), (0 : ℝ)) ∈ spanInner ∧ ((1 / 8 + 2 * π : ℝ), (0 : ℝ)) ∈ spanEdge := by
  have hπ := pi_gt'
  refine ⟨mem_spanInner.2 ⟨by simp, ?_, ?_⟩,
    mem_spanEdge.2 ⟨(clasp_mem_spanDomain ⟨by norm_num, le_rfl⟩).2, fun h => ?_⟩⟩
  · simp only [spanCap_zero, spanA, spanD]; linarith
  · simp only [spanCap_zero, spanB, spanD]; linarith
  · have h' := (mem_spanInner.1 h).2.2
    simp only [spanCap_zero, spanB, spanD] at h'
    linarith

/-- Strictly inside the clasp arc both preimages lie strictly inside the capsule. -/
theorem clasp_middle {r : ℝ} (hr : r ∈ Ioo (-(1 / 8) : ℝ) (1 / 8)) :
    (r, (0 : ℝ)) ∈ spanInner ∧ (r + 2 * π, (0 : ℝ)) ∈ spanInner := by
  have hπ := pi_gt'
  obtain ⟨h1, h2⟩ := hr
  refine ⟨mem_spanInner.2 ⟨by simp, ?_, ?_⟩, mem_spanInner.2 ⟨by simp, ?_, ?_⟩⟩ <;>
    simp only [spanCap_zero, spanA, spanB, spanD] <;> linarith

theorem eq_of_clasp_mem_spanEdge {r : ℝ} (hr : r ∈ Icc (-(1 / 8) : ℝ) (1 / 8))
    (h : (r, (0 : ℝ)) ∈ spanEdge) : r = -(1 / 8) := by
  have hπ := pi_gt'
  obtain ⟨h1, h2⟩ := hr
  refine le_antisymm (not_lt.1 fun hlt => (mem_spanEdge.1 h).2 (mem_spanInner.2 ⟨by simp, ?_, ?_⟩)) h1
  · simp only [spanCap_zero, spanA, spanD]; linarith
  · simp only [spanCap_zero, spanB, spanD]; linarith

theorem eq_of_clasp_shift_mem_spanEdge {r : ℝ} (hr : r ∈ Icc (-(1 / 8) : ℝ) (1 / 8))
    (h : (r + 2 * π, (0 : ℝ)) ∈ spanEdge) : r = 1 / 8 := by
  have hπ := pi_gt'
  obtain ⟨h1, h2⟩ := hr
  refine le_antisymm h2 (not_lt.1 fun hlt => (mem_spanEdge.1 h).2 (mem_spanInner.2 ⟨by simp, ?_, ?_⟩))
  · simp only [spanCap_zero, spanA, spanD]; linarith
  · simp only [spanCap_zero, spanB, spanD]; linarith

/-- No two distinct edge points collide: the boundary is mapped injectively. -/
theorem injOn_spanEdge : InjOn spanMap spanEdge := by
  intro p hp q hq hpq
  rcases (spanMap_eq_iff (mem_spanEdge.1 hp).1 (mem_spanEdge.1 hq).1).1 hpq with
    h | ⟨r, hr, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact h
  · exfalso
    linarith [eq_of_clasp_mem_spanEdge hr hp, eq_of_clasp_shift_mem_spanEdge hr hq]
  · exfalso
    linarith [eq_of_clasp_mem_spanEdge hr hq, eq_of_clasp_shift_mem_spanEdge hr hp]

/-- `Δ` is not injective on the capsule: an immersed, not an embedded, disk. -/
theorem not_injOn_spanDomain : ¬ InjOn spanMap spanDomain := by
  intro h
  have hm := clasp_mem_spanDomain (r := 0) ⟨by norm_num, by norm_num⟩
  exact clasp_ne 0 (h hm.1 hm.2 ((spanMap_clasp_eq 0).trans (spanMap_clasp_shift_eq 0).symm))

/-! ### Local structure at the clasp -/

/-- The closed slab `|θ| ≤ 1/4` around the clasp arc. -/
def claspWindow : Set (Real.Angle × ℂ) := {x | |x.1.toReal| ≤ 1 / 4}

/-- The lower clasp sheet: a half-strip of the plane `Re w = 0`, cut off by hook B. -/
def claspSheetLow : Set (Real.Angle × ℂ) :=
  (fun p : ℝ × ℝ => ((p.1 : Real.Angle), (p.2 : ℂ) * liq)) ''
    {p | |p.1| ≤ 1 / 4 ∧ |p.2| ≤ 1 ∧ spanA - spanCap p.2 ≤ p.1}

/-- The upper clasp sheet: a half-strip of the plane `Im w = 0`, cut off by hook A. -/
def claspSheetUp : Set (Real.Angle × ℂ) :=
  (fun p : ℝ × ℝ => ((p.1 : Real.Angle), (p.2 : ℂ) * lq)) ''
    {p | |p.1| ≤ 1 / 4 ∧ |p.2| ≤ 1 ∧ p.1 ≤ θA + spanCap p.2}

theorem toReal_coe_of_abs_le {s : ℝ} (hs : |s| ≤ 1 / 4) : (s : Real.Angle).toReal = s := by
  have hπ := pi_gt'
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  exact Real.Angle.toReal_coe_eq_self_iff.2 ⟨by linarith, by linarith⟩

/-- **Local clasp structure**: in the slab `|θ| ≤ 1/4` the image of `Δ` is exactly the union of the two sheets. -/
theorem spanMap_image_inter_claspWindow :
    spanMap '' spanDomain ∩ claspWindow = claspSheetLow ∪ claspSheetUp := by
  have hπ := pi_gt'
  unfold claspSheetLow claspSheetUp claspWindow
  ext x
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hw⟩
    obtain ⟨hb1, hb2⟩ := spanDomain_bounds hp
    obtain ⟨ht, hl, hu⟩ := mem_spanDomain.1 hp
    have hw' : |(p.1 : Real.Angle).toReal| ≤ 1 / 4 := hw
    have hr : (((p.1 : Real.Angle).toReal : ℝ) : Real.Angle) = p.1 := Real.Angle.coe_toReal _
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hr.symm
    obtain ⟨hr1, hr2⟩ := abs_le.1 hw'
    have hπ0 : (0 : ℝ) ≤ π := by linarith
    have hk1 : k < 2 := by
      by_contra hc
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast not_lt.1 hc
      nlinarith [mul_le_mul_of_nonneg_left hk' hπ0]
    have hk2 : -1 < k := by
      by_contra hc
      have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast not_lt.1 hc
      nlinarith [mul_le_mul_of_nonneg_left hk' hπ0]
    interval_cases k
    · push_cast at hk
      have hpr : p.1 = (p.1 : Real.Angle).toReal := by linarith
      left
      refine ⟨p, ⟨by rw [hpr]; exact hw', ht, hl⟩, ?_⟩
      show ((p.1 : Real.Angle), (p.2 : ℂ) * liq) = ((p.1 : Real.Angle), (p.2 : ℂ) * WI p.1)
      rw [WI_of_le (by linarith)]
    · push_cast at hk
      right
      refine ⟨((p.1 : Real.Angle).toReal, p.2), ⟨hw', ht, ?_⟩, ?_⟩
      · show (p.1 : Real.Angle).toReal ≤ θA + spanCap p.2
        unfold θA
        unfold spanB at hu
        linarith
      · show ((((p.1 : Real.Angle).toReal : ℝ) : Real.Angle), (p.2 : ℂ) * lq) =
          ((p.1 : Real.Angle), (p.2 : ℂ) * WI p.1)
        rw [hr, WI_of_ge (by linarith)]
  · rintro (⟨⟨s, t⟩, ⟨hs, ht, hl⟩, rfl⟩ | ⟨⟨r, t⟩, ⟨hr, ht, hu⟩, rfl⟩)
    · simp only at hs ht hl
      obtain ⟨hs1, hs2⟩ := abs_le.1 hs
      refine ⟨⟨(s, t), mem_spanDomain.2 ⟨ht, hl, ?_⟩, ?_⟩, ?_⟩
      · have := spanCap_nonneg t
        show s ≤ spanB + spanCap t
        unfold spanB
        linarith
      · show ((s : Real.Angle), (t : ℂ) * WI s) = ((s : Real.Angle), (t : ℂ) * liq)
        rw [WI_of_le (by linarith)]
      · show |(s : Real.Angle).toReal| ≤ 1 / 4
        rw [toReal_coe_of_abs_le hs]
        exact hs
    · simp only at hr ht hu
      obtain ⟨hr1, hr2⟩ := abs_le.1 hr
      refine ⟨⟨(r + 2 * π, t), mem_spanDomain.2 ⟨ht, ?_, ?_⟩, ?_⟩, ?_⟩
      · have := spanCap_nonneg t
        show spanA - spanCap t ≤ r + 2 * π
        unfold spanA
        linarith
      · show r + 2 * π ≤ spanB + spanCap t
        unfold spanB
        unfold θA at hu
        linarith
      · show (((r + 2 * π : ℝ) : Real.Angle), (t : ℂ) * WI (r + 2 * π)) = ((r : Real.Angle), (t : ℂ) * lq)
        rw [WI_of_ge (by linarith), Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero]
      · show |(r : Real.Angle).toReal| ≤ 1 / 4
        rw [toReal_coe_of_abs_le hr]
        exact hr

theorem claspSheetLow_subset : claspSheetLow ⊆ {x | x.2.re = 0} := by
  rintro _ ⟨p, -, rfl⟩
  show ((p.2 : ℂ) * liq).re = 0
  rw [Complex.re_ofReal_mul, liq_re_eq, mul_zero]

theorem claspSheetUp_subset : claspSheetUp ⊆ {x | x.2.im = 0} := by
  rintro _ ⟨p, -, rfl⟩
  show ((p.2 : ℂ) * lq).im = 0
  rw [Complex.im_ofReal_mul, lq_im_eq, mul_zero]

/-- The two clasp sheets meet exactly along the clasp arc. -/
theorem claspSheetLow_inter_claspSheetUp :
    claspSheetLow ∩ claspSheetUp = (fun r : ℝ => ((r : Real.Angle), (0 : ℂ))) '' Icc (-(1 / 8)) (1 / 8) := by
  unfold claspSheetLow claspSheetUp
  ext x
  constructor
  · rintro ⟨⟨⟨s, t⟩, ⟨hs, ht, hl⟩, rfl⟩, ⟨⟨r, t'⟩, ⟨hr, ht', hu⟩, he⟩⟩
    simp only at hs ht hl hr ht' hu
    have h1 : (r : Real.Angle) = s := congrArg Prod.fst he
    have h2 : (t' : ℂ) * lq = (t : ℂ) * liq := congrArg Prod.snd he
    have e1 := congrArg Complex.re h2
    have e2 := congrArg Complex.im h2
    rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, lq_re_eq, liq_re_eq] at e1
    rw [Complex.im_ofReal_mul, Complex.im_ofReal_mul, lq_im_eq, liq_im_eq] at e2
    have ht0' : t' = 0 := by linarith
    have ht0 : t = 0 := by linarith
    have hrs : r = s := by
      have := congrArg Real.Angle.toReal h1
      rwa [toReal_coe_of_abs_le hr, toReal_coe_of_abs_le hs] at this
    subst ht0 ht0' hrs
    rw [spanCap_zero] at hl hu
    refine ⟨r, ⟨?_, ?_⟩, ?_⟩
    · unfold spanA spanD at hl
      linarith
    · unfold θA spanD at hu
      linarith
    · show ((r : Real.Angle), (0 : ℂ)) = ((r : Real.Angle), ((0 : ℝ) : ℂ) * liq)
      simp
  · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
    have habs : |r| ≤ 1 / 4 := abs_le.2 ⟨by linarith, by linarith⟩
    refine ⟨⟨(r, 0), ⟨habs, by simp, ?_⟩, ?_⟩, ⟨(r, 0), ⟨habs, by simp, ?_⟩, ?_⟩⟩
    · show spanA - spanCap 0 ≤ r
      rw [spanCap_zero]
      unfold spanA spanD
      linarith
    · show ((r : Real.Angle), ((0 : ℝ) : ℂ) * liq) = ((r : Real.Angle), (0 : ℂ))
      simp
    · show r ≤ θA + spanCap 0
      rw [spanCap_zero]
      unfold θA spanD
      linarith
    · show ((r : Real.Angle), ((0 : ℝ) : ℂ) * lq) = ((r : Real.Angle), (0 : ℂ))
      simp

end Poincare4D.BingShrinking.Whitehead
