import ActualBoundaryPsiOpenBook

/-!
# CP2.2: the slab tiling over a page point

Same task (CL-ACTUAL-BOUNDARY-PSI), CP2 design `CP2-GLUING-DESIGN.md`, step ST.

* **`hidden_inside`**: the hidden part of every tilted level lies strictly inside the tube. For `θ ∈ levelRange` and
  `eL θ < x < eR θ`, `x² + levelHgt θ x² < ρ²`.
  * On `[ρ/2, eR θ)` the level is `hR θ = ρ sin vR`, and `x < eR θ = ρ cos vR`.
  * On `|x| < ρ/2` the level is a convex combination of `hR`, `hL`, and `|vR|, |vL| < π/3` gives `sin² ≤ 3/4`.
* `exists_level`: IVT for the strictly increasing continuous `θ ↦ levelHgt θ x`.
* `exists_levelStrR/left`: IVT for the level stretch on the kept strip edges.
* **`slabPhase_cover`**: a slab-phase point over a page point is a slab point over a kept page point, or a point of
  the closed small tube.

Not claimed: the source cover itself (the combination with the open book), the target side, CP2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Topology
open DifferentialGeometry.Topology

variable (s : Bool)

/-! ### The hidden part of a level is inside the tube -/

theorem sq_hR_le {θ : ℝ} (hθ : θ ∈ levelRange) : hR s θ ^ 2 ≤ 3 / 4 * rho s ^ 2 := by
  have hc := half_le_cos_of_abs_le (abs_vR_le hθ)
  have hsc := Real.sin_sq_add_cos_sq (vR θ)
  have hs2 : Real.sin (vR θ) ^ 2 ≤ 3 / 4 := by nlinarith
  unfold hR
  rw [mul_pow]
  nlinarith [sq_nonneg (rho s)]

theorem sq_hL_le {θ : ℝ} (hθ : θ ∈ levelRange) : hL s θ ^ 2 ≤ 3 / 4 * rho s ^ 2 := by
  have hc := half_le_cos_of_abs_le (abs_vL_le hθ)
  have hsc := Real.sin_sq_add_cos_sq (vL θ)
  have hs2 : Real.sin (vL θ) ^ 2 ≤ 3 / 4 := by nlinarith
  unfold hL
  rw [mul_pow]
  nlinarith [sq_nonneg (rho s)]

theorem sq_convex_le {a b c M : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ha : a ^ 2 ≤ M) (hb : b ^ 2 ≤ M) :
    (c * a + (1 - c) * b) ^ 2 ≤ M := by
  have hM : 0 ≤ M := (sq_nonneg a).trans ha
  have hconv : (c * a + (1 - c) * b) ^ 2 ≤ c * a ^ 2 + (1 - c) * b ^ 2 := by
    nlinarith [sq_nonneg (a - b), mul_nonneg hc0 (sub_nonneg.2 hc1)]
  nlinarith

/-- **The hidden part of every tilted level lies strictly inside the tube.** -/
theorem hidden_inside {θ : ℝ} (hθ : θ ∈ levelRange) {x : ℝ} (h1 : eL s θ < x) (h2 : x < eR s θ) :
    x ^ 2 + levelHgt s θ x ^ 2 < rho s ^ 2 := by
  have hρ := rho_pos s
  have heR : eR s θ ≤ rho s := by unfold eR; nlinarith [Real.cos_le_one (vR θ)]
  have heL := eL_ge s θ
  rcases le_or_gt (rho s / 2) x with hx | hx
  · -- the right horizontal part
    rw [levelHgt_right s θ hx (by linarith [rho_lt_rhoOne s])]
    have hsc := Real.sin_sq_add_cos_sq (vR θ)
    have hx0 : 0 ≤ x := by linarith
    have hxe : x ^ 2 < eR s θ ^ 2 := by nlinarith
    unfold eR at hxe; unfold hR
    nlinarith
  · rcases le_or_gt x (-(rho s / 2)) with hx' | hx'
    · -- the left horizontal part
      rw [levelHgt_left s θ (by linarith [rho_lt_rhoOne s]) hx']
      have hsc := Real.sin_sq_add_cos_sq (vL θ)
      have hx0 : x ≤ 0 := by linarith
      have hxe : x ^ 2 < eL s θ ^ 2 := by nlinarith
      unfold eL at hxe; unfold hL
      nlinarith
    · -- the middle: a convex combination of the two heights
      have hxb : |x| ≤ rhoOne s := abs_le.2 ⟨by linarith [rho_lt_rhoOne s], by linarith [rho_lt_rhoOne s]⟩
      have hl : levelHgt s θ x = sigC s x * hR s θ + (1 - sigC s x) * hL s θ := by
        rw [levelHgt_eq_convex, betaC_of_le s hxb]; ring
      rw [hl]
      have hm := sq_convex_le (sigC_mem s x).1 (sigC_mem s x).2 (sq_hR_le s hθ) (sq_hL_le s hθ)
      have hx2 : x ^ 2 < rho s ^ 2 / 4 := by nlinarith
      linarith

/-! ### Intermediate values -/

theorem continuous_levelHgt_θ (x : ℝ) : Continuous (fun θ => levelHgt s θ x) :=
  (continuous_levelHgt s).comp (continuous_id.prodMk continuous_const)

/-- Every height between the ceiling and the floor level is a level height. -/
theorem exists_level (x : ℝ) {φ : ℝ} (h1 : levelHgt s thC x ≤ φ) (h2 : φ ≤ levelHgt s thF x) :
    ∃ θ ∈ levelRange, levelHgt s θ x = φ := by
  obtain ⟨θ, hθ, he⟩ := intermediate_value_Icc thC_lt_thF.le (continuous_levelHgt_θ s x).continuousOn ⟨h1, h2⟩
  exact ⟨θ, hθ, he⟩

/-- The stretch of the right kept strip edge covers `[eR θ, ρ₁]`. -/
theorem exists_levelStrR (θ : ℝ) {x : ℝ} (h1 : eR s θ ≤ x) (h2 : x ≤ rhoOne s) :
    ∃ x' ∈ Icc (rho s) (rhoOne s), levelStr s θ x' = x := by
  have hc : ContinuousOn (fun y => levelStr s θ y) (Icc (rho s) (rhoOne s)) :=
    ((continuous_levelStr s).comp (continuous_const.prodMk continuous_id)).continuousOn
  have h0 : levelStr s θ (rho s) = eR s θ := levelStr_rho s θ
  have h1' : levelStr s θ (rhoOne s) = rhoOne s := levelStr_of_ge s θ le_rfl
  obtain ⟨x', hx', he⟩ := intermediate_value_Icc (rho_lt_rhoOne s).le hc (show x ∈ Icc _ _ by rw [h0, h1']; exact ⟨h1, h2⟩)
  exact ⟨x', hx', he⟩

/-- The stretch of the left kept strip edge covers `[-ρ₁, eL θ]`. -/
theorem exists_levelStrL (θ : ℝ) {x : ℝ} (h1 : -rhoOne s ≤ x) (h2 : x ≤ eL s θ) :
    ∃ x' ∈ Icc (-rhoOne s) (-rho s), levelStr s θ x' = x := by
  have hc : ContinuousOn (fun y => levelStr s θ y) (Icc (-rhoOne s) (-rho s)) :=
    ((continuous_levelStr s).comp (continuous_const.prodMk continuous_id)).continuousOn
  have h0 : levelStr s θ (-rho s) = eL s θ := levelStr_neg_rho s θ
  have h1' : levelStr s θ (-rhoOne s) = -rhoOne s := levelStr_of_le s θ le_rfl
  obtain ⟨x', hx', he⟩ := intermediate_value_Icc (by linarith [rho_lt_rhoOne s] : -rhoOne s ≤ -rho s) hc
    (show x ∈ Icc _ _ by rw [h0, h1']; exact ⟨h1, h2⟩)
  exact ⟨x', hx', he⟩


/-! ### Heights near the tube -/

theorem levelHgt_near (θ : ℝ) {x : ℝ} (h : |x| ≤ rhoOne s) :
    levelHgt s θ x = sigC s x * hR s θ + (1 - sigC s x) * hL s θ := by
  rw [levelHgt_eq_convex, betaC_of_le s h]; ring

theorem convex_lt_of_lt {a b c m : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ha : a ≤ m) (hb : b ≤ m) :
    c * a + (1 - c) * b ≤ m := by
  have e1 := mul_le_mul_of_nonneg_left ha hc0
  have e2 := mul_le_mul_of_nonneg_left hb (sub_nonneg.2 hc1)
  linarith

theorem levelHgt_thC_neg {x : ℝ} (h : |x| ≤ rhoOne s) : levelHgt s thC x < 0 := by
  rw [levelHgt_near s thC h]
  have h1 := hR_thC_neg s
  have h2 := hL_thC_neg s
  have hc := sigC_mem s x
  have := convex_lt_of_lt hc.1 hc.2 (le_max_left (hR s thC) (hL s thC)) (le_max_right (hR s thC) (hL s thC))
  have hm : max (hR s thC) (hL s thC) < 0 := max_lt h1 h2
  linarith

theorem levelHgt_thF_pos {x : ℝ} (h : |x| ≤ rhoOne s) : 0 < levelHgt s thF x := by
  rw [levelHgt_near s thF h]
  have h1 := hR_thF_pos s
  have h2 := hL_thF_pos s
  have hc := sigC_mem s x
  have := convex_lt_of_lt hc.1 hc.2 (show -hR s thF ≤ max (-hR s thF) (-hL s thF) from le_max_left _ _)
    (show -hL s thF ≤ max (-hR s thF) (-hL s thF) from le_max_right _ _)
  have hm : max (-hR s thF) (-hL s thF) < 0 := max_lt (by linarith) (by linarith)
  linarith

theorem abs_levelHgt_near_le (θ : ℝ) {x : ℝ} (h : |x| ≤ rhoOne s) : |levelHgt s θ x| ≤ rho s := by
  rw [levelHgt_near s θ h]
  have h1 := abs_le.mp (abs_hR_le s θ)
  have h2 := abs_le.mp (abs_hL_le s θ)
  have hc := sigC_mem s x
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1.1 hc.1, mul_le_mul_of_nonneg_left h1.2 hc.1,
    mul_le_mul_of_nonneg_left h2.1 (sub_nonneg.2 hc.2), mul_le_mul_of_nonneg_left h2.2 (sub_nonneg.2 hc.2)]

theorem sqrt_le_rho (x : ℝ) : Real.sqrt (rho s ^ 2 - x ^ 2) ≤ rho s := by
  have hρ := rho_pos s
  rw [Real.sqrt_le_left hρ.le]; nlinarith [sq_nonneg x]

theorem floorH_le_rho {x : ℝ} (h : |x| ≤ rhoOne s) : floorH s x ≤ rho s :=
  max_le (abs_le.mp (abs_levelHgt_near_le s thF h)).2 (sqrt_le_rho s x)

theorem neg_rho_le_ceilH (x : ℝ) : -rho s ≤ ceilH s x :=
  le_min (neg_rho_le_levelHgt_thC s x) (neg_rho_le_ceilBump s x)

theorem sqrt_zero_of_le {x : ℝ} (h : rho s ≤ |x|) : Real.sqrt (rho s ^ 2 - x ^ 2) = 0 := by
  apply Real.sqrt_eq_zero_of_nonpos
  have hρ := rho_pos s
  nlinarith [sq_abs x, abs_nonneg x]

/-- On the kept strip near the tube the floor and ceiling are the extreme levels. -/
theorem floorH_kept {x : ℝ} (h1 : rho s ≤ |x|) (h2 : |x| ≤ rhoOne s) : floorH s x = levelHgt s thF x := by
  unfold floorH; rw [sqrt_zero_of_le s h1]; exact max_eq_left (levelHgt_thF_pos s h2).le

theorem ceilH_kept {x : ℝ} (h1 : rho s ≤ |x|) (h2 : |x| ≤ rhoOne s) : ceilH s x = levelHgt s thC x := by
  unfold ceilH ceilBump; rw [sqrt_zero_of_le s h1]
  apply min_eq_left
  have := levelHgt_thC_neg s h2
  have hρ := rho_pos s
  have : 0 ≤ 2 * max 0 (|x| - rho s) / rho s := div_nonneg (by positivity) hρ.le
  linarith

theorem ceilBump_shadow {x : ℝ} (h : |x| < rho s) : ceilBump s x = -Real.sqrt (rho s ^ 2 - x ^ 2) := by
  unfold ceilBump; rw [max_eq_left (by linarith)]; simp

/-- Between the extreme levels, outside the open tube. -/
theorem level_range_of_out {x φ : ℝ} (hx : |x| < rhoOne s) (hφ1 : ceilH s x ≤ φ) (hφ2 : φ ≤ floorH s x)
    (hout : rho s ^ 2 < x ^ 2 + φ ^ 2) : levelHgt s thC x ≤ φ ∧ φ ≤ levelHgt s thF x := by
  rcases le_or_gt (rho s) |x| with hk | hk
  · rw [ceilH_kept s hk hx.le] at hφ1; rw [floorH_kept s hk hx.le] at hφ2; exact ⟨hφ1, hφ2⟩
  · have hρ := rho_pos s
    have hsq := Real.sq_sqrt (show 0 ≤ rho s ^ 2 - x ^ 2 by nlinarith [sq_abs x, abs_nonneg x])
    have hs0 := Real.sqrt_nonneg (rho s ^ 2 - x ^ 2)
    rcases le_or_gt φ 0 with hφ | hφ
    · -- below the tube
      have hlt : φ < -Real.sqrt (rho s ^ 2 - x ^ 2) := by nlinarith
      refine ⟨?_, hφ.trans (levelHgt_thF_pos s hx.le).le⟩
      unfold ceilH at hφ1
      rw [ceilBump_shadow s hk] at hφ1
      rcases min_le_iff.mp (le_refl (min (levelHgt s thC x) (-Real.sqrt (rho s ^ 2 - x ^ 2)))) with hm | hm
      · rcases le_total (levelHgt s thC x) (-Real.sqrt (rho s ^ 2 - x ^ 2)) with hle | hle
        · rw [min_eq_left hle] at hφ1; exact hφ1
        · rw [min_eq_right hle] at hφ1; linarith
      · rcases le_total (levelHgt s thC x) (-Real.sqrt (rho s ^ 2 - x ^ 2)) with hle | hle
        · rw [min_eq_left hle] at hφ1; exact hφ1
        · rw [min_eq_right hle] at hφ1; linarith
    · -- above the tube
      have hgt : Real.sqrt (rho s ^ 2 - x ^ 2) < φ := by nlinarith
      refine ⟨(levelHgt_thC_neg s hx.le).le.trans hφ.le, ?_⟩
      unfold floorH at hφ2
      rcases le_total (levelHgt s thF x) (Real.sqrt (rho s ^ 2 - x ^ 2)) with hle | hle
      · rw [max_eq_right hle] at hφ2; linarith
      · rw [max_eq_left hle] at hφ2; exact hφ2


/-! ### The slab tiling -/

theorem kept_of_chart (z : loopCircle) (x : Strip s) (h : rho s ≤ |(x : ℝ)|) : pageChart s (z, x) ∈ keptPage s :=
  fun y hy => by rw [pageChart_injective s hy]; exact h

theorem kept_of_far {p : Page s} (hp : p ∉ pageChart s '' supportSet s) : p ∈ keptPage s := fun y hy => by
  have := rhoTr_lt_abs_of_not_mem s y (fun hm => hp ⟨y, hm, hy⟩)
  linarith [rho_lt_rhoOne s, rhoOne_lt_rhoTr s]

theorem norm_sq_strip (a b : ℝ) : ‖((a : ℂ) + (b : ℂ) * Complex.I)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring

/-- **The slab tiling over a page point**: a slab-phase point is a slab point over a kept page point, or a point of
the closed small tube. -/
theorem slabPhase_cover (p : Page s) {φ : ℝ} (h1 : ceilAt s p ≤ φ) (h2 : φ ≤ floorAt s p) :
    (∃ θ ∈ levelRange, ∃ k ∈ keptPage s,
      CassonNormalProduct.boundaryAction s (φ, (p : GlobalPlumbingBoundaryDefs.BoundarySpace s)) = slabMap s θ k) ∨
    (∃ z : loopCircle, ∃ w : ℂ, ∃ hw : ‖w‖ ≤ rhoTwo s, ‖w‖ ≤ rho s ∧
      CassonNormalProduct.boundaryAction s (φ, (p : GlobalPlumbingBoundaryDefs.BoundarySpace s)) = tubeAt s z w hw) := by
  by_cases hsup : p ∈ pageChart s '' supportSet s
  · obtain ⟨⟨z, x⟩, -, rfl⟩ := hsup
    rw [ceilAt_chart] at h1
    rw [floorAt_chart] at h2
    simp only at h1 h2
    set X := (x : ℝ) with hXdef
    by_cases hX : rhoOne s ≤ |X|
    · -- away from the tube the slab is the pure flow at a level height
      left
      have hk : rho s ≤ |X| := (rho_lt_rhoOne s).le.trans hX
      have hc : ceilH s X = levelHgt s thC X := by
        rcases le_or_gt |X| (rhoTr s) with ht | ht
        · unfold ceilH ceilBump
          rw [sqrt_zero_of_le s hk]
          apply min_eq_left
          have hl : levelHgt s thC X ≤ 1 / 4 := by
            rw [levelHgt_eq_convex]
            have hb := betaC_mem s X
            have hσ := sigC_mem s X
            have h3 := hR_thC_neg s
            have h4 := hL_thC_neg s
            have := convex_lt_of_lt hσ.1 hσ.2 (show hR s thC ≤ 0 from h3.le) (show hL s thC ≤ 0 from h4.le)
            rw [thC_eq] at this ⊢
            nlinarith [mul_le_mul_of_nonneg_left this hb.1]
          have hρ := rho_pos s
          have hb2 : 1 ≤ 2 * max 0 (|X| - rho s) / rho s := by
            rw [le_div_iff₀ hρ, max_eq_right (by linarith)]
            have : rhoOne s = 3 * rho s / 2 := rfl
            linarith
          linarith
        · rw [ceilH_of_ge s ht.le, levelHgt_of_ge s _ ht.le]
      have hf : floorH s X = levelHgt s thF X := by
        unfold floorH; rw [sqrt_zero_of_le s hk]
        apply max_eq_left
        rw [levelHgt_eq_convex]
        have hb := betaC_mem s X
        have hσ := sigC_mem s X
        have h3 := hR_thF_pos s
        have h4 := hL_thF_pos s
        have hθ : 0 ≤ thF := thF_pos.le
        nlinarith [mul_nonneg hb.1 (add_nonneg (mul_nonneg hσ.1 h3.le) (mul_nonneg (sub_nonneg.2 hσ.2) h4.le)),
          mul_nonneg (sub_nonneg.2 hb.2) hθ]
      rw [hc] at h1; rw [hf] at h2
      obtain ⟨θ, hθ, he⟩ := exists_level s X h1 h2
      refine ⟨θ, hθ, pageChart s (z, x), kept_of_chart s z x hk, ?_⟩
      unfold slabMap
      have hs : stripStr s θ x = x := Subtype.ext (levelStr_of_abs_ge s θ hX)
      rw [pageStr_chart, hs, pageHgt_chart]
      simp only
      rw [he]
    · -- near the tube: the tube chart
      have hX' : |X| < rhoOne s := not_le.mp hX
      have hφlo : -rho s ≤ φ := (neg_rho_le_ceilH s X).trans h1
      have hφhi : φ ≤ rho s := h2.trans (floorH_le_rho s hX'.le)
      have hw : ‖((X : ℂ) + (φ : ℂ) * Complex.I)‖ ≤ rhoTwo s := norm_strip_point_le s hX'.le (abs_le.2 ⟨hφlo, hφhi⟩)
      have hflow : CassonNormalProduct.boundaryAction s (φ, ((pageChart s (z, x) : Page s) :
          GlobalPlumbingBoundaryDefs.BoundarySpace s)) = tubeAt s z ((X : ℂ) + (φ : ℂ) * Complex.I) hw := by
        rw [pageChart_val_tubeAt]
        exact boundaryAction_tubeAt s φ z _ _ _ _ rfl
      by_cases hin : ‖((X : ℂ) + (φ : ℂ) * Complex.I)‖ ≤ rho s
      · right; exact ⟨z, _, hw, hin, hflow⟩
      · left
        have hout : rho s < ‖((X : ℂ) + (φ : ℂ) * Complex.I)‖ := not_le.mp hin
        have hsq : rho s ^ 2 < X ^ 2 + φ ^ 2 := by
          rw [← norm_sq_strip]; nlinarith [rho_pos s]
        obtain ⟨hr1, hr2⟩ := level_range_of_out s hX' h1 h2 hsq
        obtain ⟨θ, hθ, he⟩ := exists_level s X hr1 hr2
        have hvis : eR s θ ≤ X ∨ X ≤ eL s θ := by
          by_contra hc
          rw [not_or] at hc
          have := hidden_inside s hθ (not_le.mp hc.2) (not_le.mp hc.1)
          rw [he] at this; linarith
        rcases hvis with hR' | hL'
        · obtain ⟨x', hx', hstr⟩ := exists_levelStrR s θ hR' (abs_le.mp hX'.le).2
          have hx'm : x' ∈ Ioo (-rhoTwo s) (rhoTwo s) :=
            ⟨by linarith [hx'.1, rho_pos s, rhoTr_lt_rhoTwo s], by linarith [hx'.2, rhoOne_lt_rhoTr s, rhoTr_lt_rhoTwo s]⟩
          refine ⟨θ, hθ, pageChart s (z, ⟨x', hx'm⟩), kept_of_chart s z ⟨x', hx'm⟩
            (by rw [abs_of_pos (by linarith [hx'.1, rho_pos s])]; exact hx'.1), ?_⟩
          rw [slabMap_right s hθ z ⟨x', hx'm⟩ hx'.1 hx'.2, hflow]
          have hh : hR s θ = φ := by
            rw [← he, levelHgt_right s θ ((eR_ge s hθ).trans hR') (abs_le.mp hX'.le).2]
          congr 1
          simp only [hstr, hh]
        · obtain ⟨x', hx', hstr⟩ := exists_levelStrL s θ (abs_le.mp hX'.le).1 hL'
          have hx'm : x' ∈ Ioo (-rhoTwo s) (rhoTwo s) :=
            ⟨by linarith [hx'.1, rhoOne_lt_rhoTr s, rhoTr_lt_rhoTwo s], by linarith [hx'.2, rho_pos s, rhoTr_lt_rhoTwo s]⟩
          refine ⟨θ, hθ, pageChart s (z, ⟨x', hx'm⟩), kept_of_chart s z ⟨x', hx'm⟩
            (by rw [abs_of_neg (by linarith [hx'.2, rho_pos s])]; linarith [hx'.2]), ?_⟩
          rw [slabMap_left s hθ z ⟨x', hx'm⟩ hx'.1 hx'.2, hflow]
          have hh : hL s θ = φ := by
            rw [← he, levelHgt_left s θ (abs_le.mp hX'.le).1 (hL'.trans (eL_le s hθ))]
          congr 1
          simp only [hstr, hh]
  · -- far from the strip: the pure flow
    left
    rw [ceilAt_of_not_mem_support s hsup] at h1
    rw [floorAt_of_not_mem_support s hsup] at h2
    refine ⟨φ, ⟨by rw [← thC_eq]; exact h1, by rw [← thF_eq]; exact h2⟩, p, kept_of_far s hsup, ?_⟩
    rw [slabMap_far s φ hsup]

end Poincare4D.ActualBoundaryPsi
