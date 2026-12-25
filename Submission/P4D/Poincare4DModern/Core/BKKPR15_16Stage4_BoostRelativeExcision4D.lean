import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_A4_RelativeExcision4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ModelMoves4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CollarChart4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Genuine Transverse Hopf-Link Model Excision & Parabola Collar Homeomorphism (`Boost`)

Fixes a topological sign obstruction in `BKKPR15_16_A4_RelativeExcision4D.lean`'s
`a4ModelObstacle` and builds the unconditional relative collar excision theorem directly on
A4's genuine transverse parabola-lens Whitney sheets (`parabSheetF`, `parabSheetG`):

1. **Obstruction in `a4ModelObstacle` (`a4ModelSheet0_separable_from_a4ModelSheet1`)**:
   In `a4ModelObstacle`, `a4ModelSheet0` has `v₁ ≥ 0` while `a4ModelSheet1` has `v₁ ≤ 0`, so an
   arbitrarily small vertical shift `v₁ ↦ v₁ + η` separates them completely (`lk = 0`, non-transverse
   touch). Thus no homeomorphism can send genuine transverse Hopf-link sheets (`parabSheetF ∪ parabSheetG`,
   `lk = ±1`) to `a4ModelObstacle`.
2. **Corrected Genuine Transverse Hopf-Link Model (`boostFlatObstacle λ`, `λ ≥ 4`)**:
   - `boostFlatSheet0 λ := {p | p.2 0 = 0 ∧ p.2 1 = max 0 (λ * p.1.1 1)}`
   - `boostFlatSheet1 λ := {p | p.2 2 = 0 ∧ p.2 1 = max 0 (-λ * p.1.1 1)}`
   Here `v₁(Sheet0) - v₁(Sheet1) = λ * s` changes sign transversely across `s = 0` at BOTH double
   points `c = ±1` (`lk = ±1`), AND both sheets stay in `{v₁ ≥ 0}` (strictly avoiding the inner
   collar `{v₁ < 0}`)!
3. **Complete Two-Step Strong Deformation Retraction & `S¹`-Stretched Collar Push**:
   Proves `p1aRelativeCollarExcision_of_flatTransverseCharts_Boost` unconditionally for any locally
   finite, pairwise disjoint, controlled family of charts `e k : U k ≃ₜ a4CubeOpen (1 + δ k)`
   mapping `B k ↔ a4CubeBox 1` and `A ∩ U k ↔ boostFlatObstacle (λ k) ∩ a4CubeOpen (1 + δ k)`.
4. **Explicit Closed-Form Homeomorphism from `parabLensBdry4D` Collar (`boostParabToCube`)**:
   For any `0 < r₀ ≤ 1/4` and `0 < δ ≤ 1/4`, constructs the explicit closed-form homeomorphism
   `boostParabToCube r₀ δ : boostParabOpen r₀ δ ≃ₜ a4CubeOpen (1 + δ)` inside
   `Metric.thickening (4 * r₀) parabLensBdry4D`, mapping:
   - `boostParabBox r₀ ↔ a4CubeBox 1`,
   - `parabSheetF ∩ boostParabOpen r₀ δ ↔ boostFlatSheet0 (2 / r₀) ∩ a4CubeOpen (1 + δ)`,
   - `parabSheetG ∩ boostParabOpen r₀ δ ↔ boostFlatSheet1 (2 / r₀) ∩ a4CubeOpen (1 + δ)`.
5. **Manifold Lift (`p1aRelativeCollarExcision_of_parabCollarCharts_Boost`)**:
   Transports `boostParabToCube` through any locally finite, pairwise disjoint, controlled family
   of smooth regular collar embeddings `Φ_col k` (such as A4's `exists_stage3_disc_framedWhitney_family_A4`),
   yielding a complete `P1ARelativeCollarExcision` for genuine transverse sheets.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section SeparabilityAudit

/-- Audit theorem: `a4ModelSheet0` and `a4ModelSheet1` in `BKKPR15_16_A4_RelativeExcision4D`
lie on opposite sides of `{v₁ = 0}`, so any tiny vertical shift `v₁ ↦ v₁ + η` (`η > 0`)
separates them completely (local linking number `0`, not transverse Hopf-linked sheets). -/
theorem a4ModelSheet0_separable_from_a4ModelSheet1 {η : ℝ} (hη : 0 < η) :
    Disjoint
      ((fun p : BoundaryS1 × Euc 3 =>
        (p.1, WithLp.toLp 2 ![p.2 0, p.2 1 + η, p.2 2])) '' a4ModelSheet0)
      a4ModelSheet1 := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp0, rfl⟩ hp1
  have h0_nn : 0 ≤ p.2 1 := by
    rw [hp0.2]
    exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (le_max_left _ _)
  have h1_np : p.2 1 + η ≤ 0 := by
    have h1 : p.2 1 + η = -(max 1 (a4CubeNorm (WithLp.toLp 2 ![p.2 0, p.2 1 + η, p.2 2])) *
        max 0 (4 * p.1.1 1)) := hp1.2
    rw [h1]
    exact neg_nonpos.mpr (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (le_max_left _ _))
  linarith

end SeparabilityAudit

section TransverseModelExcision

/-- Genuine transverse Sheet 0 (`parabSheetF` model) in `S¹ × ℝ³` with slope `λ ≥ 4`:
stays at `{v₀ = 0, v₁ = 0}` on the bottom arc `s ≤ 0` and peels outward (`v₁ = λ s > 0`) on `s > 0`. -/
def boostFlatSheet0 (lam : ℝ) : Set (BoundaryS1 × Euc 3) :=
  {p | p.2 0 = 0 ∧ p.2 1 = max 0 (lam * p.1.1 1)}

/-- Genuine transverse Sheet 1 (`parabSheetG` model) in `S¹ × ℝ³` with slope `λ ≥ 4`:
stays at `{v₂ = 0, v₁ = 0}` on the top arc `s ≥ 0` and peels outward (`v₁ = -λ s > 0`) on `s < 0`. -/
def boostFlatSheet1 (lam : ℝ) : Set (BoundaryS1 × Euc 3) :=
  {p | p.2 2 = 0 ∧ p.2 1 = max 0 (-lam * p.1.1 1)}

/-- Combined genuine transverse Hopf-link obstacle in `S¹ × ℝ³` with slope `λ ≥ 4`. -/
def boostFlatObstacle (lam : ℝ) : Set (BoundaryS1 × Euc 3) :=
  boostFlatSheet0 lam ∪ boostFlatSheet1 lam

/-- Algebraic sign-change witness: at any `s ∈ [-1, 1]`, the height difference between
`boostFlatSheet0 lam` and `boostFlatSheet1 lam` is literally `lam * s` (strict sign change at `s = 0`). -/
lemma boostFlatSheets_height_diff (lam s : ℝ) (hlam : 0 ≤ lam) :
    max 0 (lam * s) - max 0 (-lam * s) = lam * s := by
  by_cases hs : 0 ≤ s
  · have h1 : 0 ≤ lam * s := mul_nonneg hlam hs
    have h2 : -lam * s ≤ 0 := by nlinarith
    rw [max_eq_right h1, max_eq_left h2, sub_zero]
  · have hs' : s ≤ 0 := le_of_not_ge hs
    have h1 : lam * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam hs'
    have h2 : 0 ≤ -lam * s := by nlinarith
    rw [max_eq_left h1, max_eq_right h2]; ring

/-- Both sheets of `boostFlatObstacle lam` lie in `{v₁ ≥ 0}`, strictly avoiding the inner collar `{v₁ < 0}`. -/
lemma boostFlatObstacle_v1_nonneg {lam : ℝ} {p : BoundaryS1 × Euc 3}
    (hp : p ∈ boostFlatObstacle lam) : 0 ≤ p.2 1 := by
  rcases hp with ⟨_, h1⟩ | ⟨_, h1⟩ <;> rw [h1] <;> exact le_max_left _ _

private lemma boost_s1_sq_sum (θ : BoundaryS1) : (θ.1 0) ^ 2 + (θ.1 1) ^ 2 = 1 := by
  have h1 : ‖θ.1‖ = 1 := mem_sphere_zero_iff_norm.mp θ.2
  have hsq : ‖θ.1‖ ^ 2 = 1 := by rw [h1, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
  simpa only [Real.norm_eq_abs, sq_abs] using hsq

private lemma boost_s1_abs_le_one (θ : BoundaryS1) (i : Fin 2) : |θ.1 i| ≤ 1 := by
  have hsum := boost_s1_sq_sum θ
  have hsq : (θ.1 i) ^ 2 ≤ 1 := by
    fin_cases i
    · change (θ.1 0) ^ 2 ≤ 1; nlinarith [sq_nonneg (θ.1 1)]
    · change (θ.1 1) ^ 2 ≤ 1; nlinarith [sq_nonneg (θ.1 0)]
  rw [← sq_abs] at hsq
  nlinarith [abs_nonneg (θ.1 i)]

/-- Positive-cone homogeneity of `boostFlatObstacle lam` under `(s, v) ↦ (c * s, c • v)` (`c > 0`). -/
private lemma boostFlatObstacle_cone_iff {lam : ℝ} {p q : BoundaryS1 × Euc 3} {c : ℝ}
    (hc : 0 < c) (hs : q.1.1 1 = c * p.1.1 1) (hv : q.2 = c • p.2) :
    q ∈ boostFlatObstacle lam ↔ p ∈ boostFlatObstacle lam := by
  have hpos : max 0 (lam * q.1.1 1) = c * max 0 (lam * p.1.1 1) := by
    rw [hs, mul_max_of_nonneg 0 (lam * p.1.1 1) hc.le, mul_zero]; ring_nf
  have hneg : max 0 (-lam * q.1.1 1) = c * max 0 (-lam * p.1.1 1) := by
    rw [hs, mul_max_of_nonneg 0 (-lam * p.1.1 1) hc.le, mul_zero]; ring_nf
  constructor
  · rintro (⟨h0, h1⟩ | ⟨h2, h1⟩)
    · left
      have h0' : c * p.2 0 = 0 := by rw [hv] at h0; exact h0
      have h1' : c * p.2 1 = c * max 0 (lam * p.1.1 1) := by
        rw [hv, hpos] at h1; exact h1
      exact ⟨(mul_eq_zero.mp h0').resolve_left hc.ne', mul_left_cancel₀ hc.ne' h1'⟩
    · right
      have h2' : c * p.2 2 = 0 := by rw [hv] at h2; exact h2
      have h1' : c * p.2 1 = c * max 0 (-lam * p.1.1 1) := by
        rw [hv, hneg] at h1; exact h1
      exact ⟨(mul_eq_zero.mp h2').resolve_left hc.ne', mul_left_cancel₀ hc.ne' h1'⟩
  · rintro (⟨h0, h1⟩ | ⟨h2, h1⟩)
    · left
      refine ⟨by rw [hv]; change c * p.2 0 = 0; rw [h0, mul_zero], ?_⟩
      rw [hv, hpos]; change c * p.2 1 = _; rw [h1]
    · right
      refine ⟨by rw [hv]; change c * p.2 2 = 0; rw [h2, mul_zero], ?_⟩
      rw [hv, hneg]; change c * p.2 1 = _; rw [h1]

/-- Step-1 radial norm `M(p) = max(|s|, ‖v‖_∞)` on `S¹ × ℝ³`. -/
private def boostStep1Norm (p : BoundaryS1 × Euc 3) : ℝ :=
  max |p.1.1 1| (a4CubeNorm p.2)

private lemma boostStep1Norm_continuous : Continuous boostStep1Norm :=
  (continuous_abs.comp ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
    (continuous_subtype_val.comp continuous_fst))).max
    (a4CubeNorm_continuous.comp continuous_snd)

private lemma boostStep1Norm_le_one {p : BoundaryS1 × Euc 3} (hp : p ∈ a4CubeBox 1) :
    boostStep1Norm p ≤ 1 :=
  max_le (boost_s1_abs_le_one p.1 1) hp

private lemma boostStep1Norm_pos_of_compl {lam : ℝ} {p : BoundaryS1 × Euc 3}
    (hpObs : p ∉ boostFlatObstacle lam) :
    0 < boostStep1Norm p := by
  have hnn : 0 ≤ boostStep1Norm p := le_trans (abs_nonneg _) (le_max_left _ _)
  refine lt_of_le_of_ne hnn fun hzero => hpObs (Or.inl ?_)
  have hM : boostStep1Norm p = 0 := hzero.symm
  have hs0 : p.1.1 1 = 0 :=
    abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hM.le) (abs_nonneg _))
  have hv0 : p.2 = 0 := (a4CubeNorm_eq_zero_iff p.2).mp
    (le_antisymm ((le_max_right _ _).trans hM.le) (a4CubeNorm_nonneg p.2))
  refine ⟨by rw [hv0]; rfl, ?_⟩
  rw [hv0, hs0]
  simp

private def boostBoxCompl (lam : ℝ) : Set (BoundaryS1 × Euc 3) :=
  {p | p ∈ a4CubeBox 1 ∧ p ∉ boostFlatObstacle lam}

private def boostStep1Target (lam : ℝ) : Set (BoundaryS1 × Euc 3) :=
  {p | p ∈ boostBoxCompl lam ∧ (a4CubeNorm p.2 = 1 ∨ |p.1.1 1| = 1)}

/-- Step-1 retraction `B \ A → (∂B ∪ H₊ ∪ H₋) \ A` scaling `(s, v)` by `1 / max(|s|, ‖v‖_∞)`. -/
private def boostRetract1 (p : BoundaryS1 × Euc 3) : BoundaryS1 × Euc 3 :=
  let M := boostStep1Norm p
  let s' := if M = 0 then 0 else p.1.1 1 / M
  let r := Real.sqrt (max 0 (1 - s' ^ 2))
  let c' := if 0 ≤ p.1.1 0 then r else -r
  let θ' : BoundaryS1 := ⟨WithLp.toLp 2 ![c', s'], by
    rw [mem_sphere_zero_iff_norm]
    have hs'_le : |s'| ≤ 1 := by
      dsimp only [s']
      split_ifs with hM
      · simp
      · have hMpos : 0 < M :=
          lt_of_le_of_ne (le_trans (abs_nonneg _) (le_max_left _ _)) (Ne.symm hM)
        rw [abs_div, abs_of_pos hMpos, div_le_one hMpos]
        exact le_max_left _ _
    have h1s : 0 ≤ 1 - s' ^ 2 := by
      rw [← sq_abs] at *; nlinarith [abs_nonneg s']
    have hsq : ‖(WithLp.toLp 2 ![c', s'] : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hc_sq : c' ^ 2 = r ^ 2 := by dsimp only [c']; split_ifs <;> ring
      rw [hc_sq]
      dsimp only [r]
      rw [Real.sq_sqrt (le_max_left _ _), max_eq_right h1s]
      ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![c', s'] : Euc 2)]⟩
  (θ', (if M = 0 then 1 else M⁻¹) • p.2)

private lemma boostRetract1_mapsTo {lam : ℝ} {p : BoundaryS1 × Euc 3} (hp : p ∈ boostBoxCompl lam) :
    boostRetract1 p ∈ boostStep1Target lam := by
  have hMpos : 0 < boostStep1Norm p := boostStep1Norm_pos_of_compl hp.2
  have hMne : boostStep1Norm p ≠ 0 := hMpos.ne'
  have hs_eq : (boostRetract1 p).1.1 1 = (boostStep1Norm p)⁻¹ * p.1.1 1 := by
    simp [boostRetract1, hMne, div_eq_inv_mul]
  have hv_eq : (boostRetract1 p).2 = (boostStep1Norm p)⁻¹ • p.2 := by
    simp [boostRetract1, hMne]
  have hnorm_eq : a4CubeNorm (boostRetract1 p).2 = a4CubeNorm p.2 / boostStep1Norm p := by
    rw [hv_eq, a4CubeNorm_smul (inv_nonneg.mpr hMpos.le), inv_mul_eq_div]
  have hbox : boostRetract1 p ∈ a4CubeBox 1 := by
    change a4CubeNorm (boostRetract1 p).2 ≤ 1
    rw [hnorm_eq, div_le_one hMpos]
    exact le_max_right _ _
  have hobs : boostRetract1 p ∉ boostFlatObstacle lam := by
    rw [boostFlatObstacle_cone_iff (inv_pos.mpr hMpos) hs_eq hv_eq]
    exact hp.2
  refine ⟨⟨hbox, hobs⟩, ?_⟩
  rcases le_total |p.1.1 1| (a4CubeNorm p.2) with hle | hle
  · left
    have hM : boostStep1Norm p = a4CubeNorm p.2 := max_eq_right hle
    rw [hnorm_eq, hM, div_self (hM ▸ hMne)]
  · right
    have hM : boostStep1Norm p = |p.1.1 1| := max_eq_left hle
    rw [hs_eq, abs_mul, abs_inv, abs_of_pos hMpos, hM, inv_mul_cancel₀ (hM ▸ hMne)]

private lemma boostRetract1_eq_self {lam : ℝ} {p : BoundaryS1 × Euc 3}
    (hp : p ∈ boostStep1Target lam) : boostRetract1 p = p := by
  have hM1 : boostStep1Norm p = 1 := by
    refine le_antisymm (boostStep1Norm_le_one hp.1.1) ?_
    rcases hp.2 with hcube | hs1
    · exact hcube ▸ le_max_right _ _
    · exact hs1 ▸ le_max_left _ _
  have hMne : boostStep1Norm p ≠ 0 := by rw [hM1]; norm_num
  have hcsq : 1 - (p.1.1 1) ^ 2 = (p.1.1 0) ^ 2 := by linarith [boost_s1_sq_sum p.1]
  have hsqrt : Real.sqrt (max 0 (1 - (p.1.1 1) ^ 2)) = |p.1.1 0| := by
    rw [hcsq, max_eq_right (sq_nonneg _), Real.sqrt_sq_eq_abs]
  ext1
  · apply Subtype.ext
    ext i
    fin_cases i
    · change (if 0 ≤ p.1.1 0 then Real.sqrt (max 0 (1 - (if boostStep1Norm p = 0 then 0 else p.1.1 1 / boostStep1Norm p) ^ 2))
        else -Real.sqrt (max 0 (1 - (if boostStep1Norm p = 0 then 0 else p.1.1 1 / boostStep1Norm p) ^ 2))) = p.1.1 0
      rw [ite_eq_right (fun h => (hMne h).elim), hM1, div_one, hsqrt]
      split_ifs with hc
      · exact abs_of_nonneg hc
      · rw [abs_of_neg (lt_of_not_ge hc), neg_neg]
    · change (if boostStep1Norm p = 0 then 0 else p.1.1 1 / boostStep1Norm p) = p.1.1 1
      rw [ite_eq_right (fun h => (hMne h).elim), hM1, div_one]
  · change (if boostStep1Norm p = 0 then 1 else (boostStep1Norm p)⁻¹) • p.2 = p.2
    rw [ite_eq_right (fun h => (hMne h).elim), hM1, inv_one, one_smul]

private lemma boostRetract1_continuousOn (lam : ℝ) : ContinuousOn boostRetract1 (boostBoxCompl lam) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let M : boostBoxCompl lam → ℝ := fun p => boostStep1Norm p.1
  have hM_cont : Continuous M := boostStep1Norm_continuous.comp continuous_subtype_val
  have hM_ne : ∀ p : boostBoxCompl lam, M p ≠ 0 := fun p =>
    (boostStep1Norm_pos_of_compl p.2.2).ne'
  have hs_cont : Continuous (fun p : boostBoxCompl lam => p.1.1.1 1 / M p) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).div hM_cont hM_ne)
  have hr_cont : Continuous (fun p : boostBoxCompl lam =>
      Real.sqrt (max 0 (1 - (p.1.1.1 1 / M p) ^ 2))) :=
    Real.continuous_sqrt.comp (continuous_const.max (continuous_const.sub (hs_cont.pow 2)))
  have hc0_cont : Continuous (fun p : boostBoxCompl lam => p.1.1.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
  have hc_cont : Continuous (fun p : boostBoxCompl lam =>
      if (0 : ℝ) ≤ p.1.1.1 0 then Real.sqrt (max 0 (1 - (p.1.1.1 1 / M p) ^ 2))
      else -Real.sqrt (max 0 (1 - (p.1.1.1 1 / M p) ^ 2))) := by
    refine Continuous.if_le hr_cont hr_cont.neg continuous_const hc0_cont ?_
    intro p hzero
    have hc0 : p.1.1.1 0 = 0 := hzero.symm
    have hs1 : (p.1.1.1 1) ^ 2 = 1 := by
      have hsum := boost_s1_sq_sum p.1.1
      rw [hc0] at hsum; linarith
    have habs : |p.1.1.1 1| = 1 := by
      rw [← sq_abs] at hs1; nlinarith [abs_nonneg (p.1.1.1 1)]
    have hM1 : M p = 1 :=
      le_antisymm (boostStep1Norm_le_one p.2.1) (habs ▸ le_max_left _ _)
    rw [hM1, div_one, hs1, sub_self, max_self, Real.sqrt_zero, neg_zero]
  have hθ_cont : Continuous (fun p : boostBoxCompl lam => (boostRetract1 p.1).1) := by
    refine Continuous.subtype_mk ?_ _
    have hpi : Continuous (fun p : boostBoxCompl lam => fun i : Fin 2 =>
        ![if (0 : ℝ) ≤ p.1.1.1 0 then Real.sqrt (max 0 (1 - (p.1.1.1 1 / M p) ^ 2))
          else -Real.sqrt (max 0 (1 - (p.1.1.1 1 / M p) ^ 2)),
          p.1.1.1 1 / M p] i) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · simpa using hc_cont
      · simpa using hs_cont
    have hEuc := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi
    refine hEuc.congr fun p => ?_
    ext i
    fin_cases i
    · change (if 0 ≤ p.1.1.1 0 then _ else _) = (if 0 ≤ p.1.1.1 0 then _ else _)
      simp only [hM_ne p, ↓reduceIte, M]
    · change p.1.1.1 1 / M p = if M p = 0 then 0 else p.1.1.1 1 / M p
      simp only [hM_ne p, ↓reduceIte]
  have hv_cont : Continuous (fun p : boostBoxCompl lam => (boostRetract1 p.1).2) := by
    have hsm := (hM_cont.inv₀ hM_ne).smul (continuous_snd.comp continuous_subtype_val)
    refine hsm.congr fun p => ?_
    change (M p)⁻¹ • p.1.2 = (if M p = 0 then 1 else (M p)⁻¹) • p.1.2
    simp only [hM_ne p, ↓reduceIte]
  exact hθ_cont.prodMk hv_cont

/-- Step-2 radial projection on `H₊ = {s = 1}` away from `{v₂ = 0, v₁ = 0}` (`boostFlatSheet1`). -/
private def boostRetractPos (p : BoundaryS1 × Euc 3) : BoundaryS1 × Euc 3 :=
  let r := max |p.2 2| |p.2 1|
  let denom := max ((r + 1) / 2) |p.2 0|
  let μ := 1 / denom
  let r' := -1 + μ * (r + 1)
  let sc := r' / r
  (p.1, WithLp.toLp 2 ![μ * p.2 0, sc * p.2 1, sc * p.2 2])

/-- Step-2 radial projection on `H₋ = {s = -1}` away from `{v₀ = 0, v₁ = 0}` (`boostFlatSheet0`). -/
private def boostRetractNeg (p : BoundaryS1 × Euc 3) : BoundaryS1 × Euc 3 :=
  let r := max |p.2 0| |p.2 1|
  let denom := max ((r + 1) / 2) |p.2 2|
  let μ := 1 / denom
  let r' := -1 + μ * (r + 1)
  let sc := r' / r
  (p.1, WithLp.toLp 2 ![sc * p.2 0, sc * p.2 1, μ * p.2 2])

private lemma boostRetractPos_r_pos {lam : ℝ} (hlam : 0 ≤ lam) {p : BoundaryS1 × Euc 3}
    (hp : p ∈ boostStep1Target lam) (hs : p.1.1 1 = 1) :
    0 < max |p.2 2| |p.2 1| := by
  have hnn : 0 ≤ max |p.2 2| |p.2 1| := le_trans (abs_nonneg _) (le_max_left _ _)
  refine lt_of_le_of_ne hnn fun h0 => hp.1.2 (Or.inr ?_)
  have hmax0 : max |p.2 2| |p.2 1| = 0 := h0.symm
  have hv2 : p.2 2 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hmax0.le) (abs_nonneg _))
  have hv1 : p.2 1 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hmax0.le) (abs_nonneg _))
  refine ⟨hv2, ?_⟩
  rw [hv1, hs, max_eq_left (by linarith : -lam * 1 ≤ 0)]

private lemma boostRetractNeg_r_pos {lam : ℝ} (hlam : 0 ≤ lam) {p : BoundaryS1 × Euc 3}
    (hp : p ∈ boostStep1Target lam) (hs : p.1.1 1 = -1) :
    0 < max |p.2 0| |p.2 1| := by
  have hnn : 0 ≤ max |p.2 0| |p.2 1| := le_trans (abs_nonneg _) (le_max_left _ _)
  refine lt_of_le_of_ne hnn fun h0 => hp.1.2 (Or.inl ?_)
  have hmax0 : max |p.2 0| |p.2 1| = 0 := h0.symm
  have hv0 : p.2 0 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hmax0.le) (abs_nonneg _))
  have hv1 : p.2 1 = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hmax0.le) (abs_nonneg _))
  refine ⟨hv0, ?_⟩
  rw [hv1, hs, max_eq_left (by linarith : lam * -1 ≤ 0)]

private lemma boost_rect_proj_props {r z : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hz : |z| ≤ 1) :
    let denom := max ((r + 1) / 2) |z|
    let μ := 1 / denom
    let r' := -1 + μ * (r + 1)
    0 < denom ∧ denom ≤ 1 ∧ 1 ≤ μ ∧ r ≤ r' ∧ r' ≤ 1 ∧ |μ * z| ≤ 1 ∧
      max r' |μ * z| = 1 := by
  intro denom μ r'
  have hd_pos : 0 < denom := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hd_le : denom ≤ 1 := max_le (by linarith) hz
  have hμ_ge : 1 ≤ μ := (one_le_div hd_pos).mpr hd_le
  have hr'_ge : r ≤ r' := by dsimp only [r']; nlinarith
  have hr'_le : r' ≤ 1 := by
    have h1 : (r + 1) / 2 ≤ denom := le_max_left _ _
    have h2 : μ * (r + 1) ≤ 2 := by
      dsimp only [μ]; rw [one_div_mul_eq_div, div_le_iff₀ hd_pos]; linarith
    dsimp only [r']; linarith
  have hμz_le : |μ * z| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < μ)]
    dsimp only [μ]; rw [one_div_mul_eq_div, div_le_one hd_pos]; exact le_max_right _ _
  have hmax_eq : max r' |μ * z| = 1 := by
    refine le_antisymm (max_le hr'_le hμz_le) ?_
    rcases le_total ((r + 1) / 2) |z| with hle | hle
    · have hd : denom = |z| := max_eq_right hle
      have hμz : |μ * z| = 1 := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < μ)]
        dsimp only [μ]; rw [one_div_mul_eq_div, hd, div_self (hd ▸ hd_pos.ne')]
      exact hμz ▸ le_max_right _ _
    · have hd : denom = (r + 1) / 2 := max_eq_left hle
      have hr'1 : r' = 1 := by
        dsimp only [r', μ]; rw [hd]
        have hne : r + 1 ≠ 0 := by linarith
        field_simp [hne]; ring
      exact hr'1 ▸ le_max_left _ _
  exact ⟨hd_pos, hd_le, hμ_ge, hr'_ge, hr'_le, hμz_le, hmax_eq⟩

private lemma boostRetractPos_props {lam : ℝ} (hlam : 4 ≤ lam) {p : BoundaryS1 × Euc 3}
    (hp : p ∈ boostStep1Target lam) (hs : p.1.1 1 = 1) :
    a4CubeNorm (boostRetractPos p).2 = 1 ∧ boostRetractPos p ∉ boostFlatObstacle lam := by
  have hr0 : 0 < max |p.2 2| |p.2 1| := boostRetractPos_r_pos (by linarith) hp hs
  have hr1 : max |p.2 2| |p.2 1| ≤ 1 :=
    max_le (a4CubeNorm_le_iff.mp hp.1.1).2.2 (a4CubeNorm_le_iff.mp hp.1.1).2.1
  have hz1 : |p.2 0| ≤ 1 := (a4CubeNorm_le_iff.mp hp.1.1).1
  obtain ⟨_, _, _, hr'_ge, _, _, hmax_eq⟩ := boost_rect_proj_props hr0 hr1 hz1
  set r := max |p.2 2| |p.2 1|
  set μ := 1 / max ((r + 1) / 2) |p.2 0|
  set r' := -1 + μ * (r + 1)
  have hr'_pos : 0 < r' := lt_of_lt_of_le hr0 hr'_ge
  have hsc_pos : 0 < r' / r := div_pos hr'_pos hr0
  have hmax21 : max |(boostRetractPos p).2 2| |(boostRetractPos p).2 1| = r' := by
    change max |(r' / r) * p.2 2| |(r' / r) * p.2 1| = r'
    rw [abs_mul, abs_mul, abs_of_pos hsc_pos, ← mul_max_of_nonneg _ _ hsc_pos.le]
    exact div_mul_cancel₀ r' hr0.ne'
  have hnorm : a4CubeNorm (boostRetractPos p).2 = 1 := by
    unfold a4CubeNorm
    have hcomm : max (max |(boostRetractPos p).2 0| |(boostRetractPos p).2 1|) |(boostRetractPos p).2 2| =
        max (max |(boostRetractPos p).2 2| |(boostRetractPos p).2 1|) |(boostRetractPos p).2 0| := by
      rw [max_assoc, max_comm |(boostRetractPos p).2 1| |(boostRetractPos p).2 2|, max_comm]
    rw [hcomm, hmax21]; exact hmax_eq
  refine ⟨hnorm, ?_⟩
  rintro (⟨_, h1⟩ | ⟨h2, h1⟩)
  · have hs' : (boostRetractPos p).1.1 1 = 1 := hs
    rw [hs', max_eq_right (by linarith : 0 ≤ lam * 1)] at h1
    have hle1 : |(boostRetractPos p).2 1| ≤ 1 := (a4CubeNorm_le_iff.mp hnorm.le).2.1
    have hle : (boostRetractPos p).2 1 ≤ 1 := (abs_le.mp hle1).2
    linarith
  · have hv2 : (boostRetractPos p).2 2 = 0 := h2
    have hv1 : (boostRetractPos p).2 1 = 0 := by
      have hs' : (boostRetractPos p).1.1 1 = 1 := hs
      rw [hs', max_eq_left (by linarith : -lam * 1 ≤ 0)] at h1; exact h1
    rw [hv2, hv1, abs_zero, max_self] at hmax21
    linarith

private lemma boostRetractNeg_props {lam : ℝ} (hlam : 4 ≤ lam) {p : BoundaryS1 × Euc 3}
    (hp : p ∈ boostStep1Target lam) (hs : p.1.1 1 = -1) :
    a4CubeNorm (boostRetractNeg p).2 = 1 ∧ boostRetractNeg p ∉ boostFlatObstacle lam := by
  have hr0 : 0 < max |p.2 0| |p.2 1| := boostRetractNeg_r_pos (by linarith) hp hs
  have hr1 : max |p.2 0| |p.2 1| ≤ 1 := (le_max_left _ _).trans hp.1.1
  have hz1 : |p.2 2| ≤ 1 := (le_max_right _ _).trans hp.1.1
  obtain ⟨_, _, _, hr'_ge, _, _, hmax_eq⟩ := boost_rect_proj_props hr0 hr1 hz1
  set r := max |p.2 0| |p.2 1|
  set μ := 1 / max ((r + 1) / 2) |p.2 2|
  set r' := -1 + μ * (r + 1)
  have hr'_pos : 0 < r' := lt_of_lt_of_le hr0 hr'_ge
  have hsc_pos : 0 < r' / r := div_pos hr'_pos hr0
  have hmax01 : max |(boostRetractNeg p).2 0| |(boostRetractNeg p).2 1| = r' := by
    change max |(r' / r) * p.2 0| |(r' / r) * p.2 1| = r'
    rw [abs_mul, abs_mul, abs_of_pos hsc_pos, ← mul_max_of_nonneg _ _ hsc_pos.le]
    exact div_mul_cancel₀ r' hr0.ne'
  have hnorm : a4CubeNorm (boostRetractNeg p).2 = 1 := by
    unfold a4CubeNorm; rw [hmax01]; exact hmax_eq
  refine ⟨hnorm, ?_⟩
  rintro (⟨h0, h1⟩ | ⟨_, h1⟩)
  · have hv0 : (boostRetractNeg p).2 0 = 0 := h0
    have hv1 : (boostRetractNeg p).2 1 = 0 := by
      have hs' : (boostRetractNeg p).1.1 1 = -1 := hs
      rw [hs', max_eq_left (by linarith : lam * -1 ≤ 0)] at h1; exact h1
    rw [hv0, hv1, abs_zero, max_self] at hmax01
    linarith
  · have hs' : (boostRetractNeg p).1.1 1 = -1 := hs
    rw [hs', max_eq_right (by linarith : 0 ≤ -lam * -1)] at h1
    have hle1 : |(boostRetractNeg p).2 1| ≤ 1 := (a4CubeNorm_le_iff.mp hnorm.le).2.1
    have hle : (boostRetractNeg p).2 1 ≤ 1 := (abs_le.mp hle1).2
    linarith

private lemma boostRetractPos_eq_self {lam : ℝ} (hlam : 0 ≤ lam) {p : BoundaryS1 × Euc 3}
    (hp : p ∈ boostStep1Target lam) (hs : p.1.1 1 = 1) (hb : a4CubeNorm p.2 = 1) :
    boostRetractPos p = p := by
  have hr0 : 0 < max |p.2 2| |p.2 1| := boostRetractPos_r_pos hlam hp hs
  have hr1 : max |p.2 2| |p.2 1| ≤ 1 :=
    max_le (a4CubeNorm_le_iff.mp hp.1.1).2.2 (a4CubeNorm_le_iff.mp hp.1.1).2.1
  have hz1 : |p.2 0| ≤ 1 := (a4CubeNorm_le_iff.mp hp.1.1).1
  have hb' : max (max |p.2 2| |p.2 1|) |p.2 0| = 1 := by
    rw [← hb]; unfold a4CubeNorm
    rw [max_comm (max |p.2 2| |p.2 1|) |p.2 0|, max_comm |p.2 2| |p.2 1|, ← max_assoc]
  have hd1 : max ((max |p.2 2| |p.2 1| + 1) / 2) |p.2 0| = 1 := by
    refine le_antisymm (max_le (by linarith) hz1) ?_
    rcases le_total (max |p.2 2| |p.2 1|) |p.2 0| with hle | hle
    · exact (by rw [← hb']; exact (max_eq_right hle).symm : |p.2 0| = 1) ▸ le_max_right _ _
    · have hr : max |p.2 2| |p.2 1| = 1 := by rw [← hb']; exact (max_eq_left hle).symm
      exact le_trans (by rw [hr]; norm_num : (1 : ℝ) ≤ (max |p.2 2| |p.2 1| + 1) / 2) (le_max_left _ _)
  ext1
  · rfl
  · ext i
    dsimp only [boostRetractPos]
    have hsc1 : (-1 + 1 / max ((max |p.2 2| |p.2 1| + 1) / 2) |p.2 0| *
        (max |p.2 2| |p.2 1| + 1)) / max |p.2 2| |p.2 1| = 1 := by
      rw [hd1, div_one, one_mul]
      have hne : max |p.2 2| |p.2 1| ≠ 0 := hr0.ne'
      field_simp [hne]; ring
    rw [hsc1, hd1, div_one]
    fin_cases i <;> simp

private lemma boostRetractNeg_eq_self {lam : ℝ} (hlam : 0 ≤ lam) {p : BoundaryS1 × Euc 3}
    (hp : p ∈ boostStep1Target lam) (hs : p.1.1 1 = -1) (hb : a4CubeNorm p.2 = 1) :
    boostRetractNeg p = p := by
  have hr0 : 0 < max |p.2 0| |p.2 1| := boostRetractNeg_r_pos hlam hp hs
  have hr1 : max |p.2 0| |p.2 1| ≤ 1 := (le_max_left _ _).trans hp.1.1
  have hz1 : |p.2 2| ≤ 1 := (le_max_right _ _).trans hp.1.1
  have hd1 : max ((max |p.2 0| |p.2 1| + 1) / 2) |p.2 2| = 1 := by
    refine le_antisymm (max_le (by linarith) hz1) ?_
    rcases le_total (max |p.2 0| |p.2 1|) |p.2 2| with hle | hle
    · exact (by rw [← hb]; exact (max_eq_right hle).symm : |p.2 2| = 1) ▸ le_max_right _ _
    · have hr : max |p.2 0| |p.2 1| = 1 := by rw [← hb]; exact (max_eq_left hle).symm
      exact le_trans (by rw [hr]; norm_num : (1 : ℝ) ≤ (max |p.2 0| |p.2 1| + 1) / 2) (le_max_left _ _)
  ext1
  · rfl
  · ext i
    dsimp only [boostRetractNeg]
    have hsc1 : (-1 + 1 / max ((max |p.2 0| |p.2 1| + 1) / 2) |p.2 2| *
        (max |p.2 0| |p.2 1| + 1)) / max |p.2 0| |p.2 1| = 1 := by
      rw [hd1, div_one, one_mul]
      have hne : max |p.2 0| |p.2 1| ≠ 0 := hr0.ne'
      field_simp [hne]; ring
    rw [hsc1, hd1, div_one]
    fin_cases i <;> simp

/-- Step-2 retraction `(∂B ∪ H₊ ∪ H₋) \ A → ∂B \ A`. -/
private def boostRetract2 (p : BoundaryS1 × Euc 3) : BoundaryS1 × Euc 3 :=
  if a4CubeNorm p.2 = 1 then p
  else if 0 ≤ p.1.1 1 then boostRetractPos p
  else boostRetractNeg p

private lemma boostRetract2_mapsTo {lam : ℝ} (hlam : 4 ≤ lam) {p : BoundaryS1 × Euc 3}
    (hp : p ∈ boostStep1Target lam) :
    a4CubeNorm (boostRetract2 p).2 = 1 ∧ boostRetract2 p ∉ boostFlatObstacle lam := by
  unfold boostRetract2
  split_ifs with hb hs0
  · exact ⟨hb, hp.1.2⟩
  · have hs1 : p.1.1 1 = 1 := by
      rcases hp.2 with h1 | habs
      · exact (hb h1).elim
      · rwa [abs_of_nonneg hs0] at habs
    exact boostRetractPos_props hlam hp hs1
  · have hs1 : p.1.1 1 = -1 := by
      rcases hp.2 with h1 | habs
      · exact (hb h1).elim
      · rw [abs_of_neg (lt_of_not_ge hs0)] at habs; linarith
    exact boostRetractNeg_props hlam hp hs1

private lemma boostRetract2_eq_self {p : BoundaryS1 × Euc 3} (hb : a4CubeNorm p.2 = 1) :
    boostRetract2 p = p := by
  unfold boostRetract2; simp only [hb, ↓reduceIte]

private lemma boostRetract2_continuousOn {lam : ℝ} (hlam : 0 ≤ lam) :
    ContinuousOn boostRetract2 (boostStep1Target lam) := by
  let T_bdry : Set (BoundaryS1 × Euc 3) := boostStep1Target lam ∩ {p | a4CubeNorm p.2 = 1}
  let T_pos : Set (BoundaryS1 × Euc 3) := boostStep1Target lam ∩ {p | p.1.1 1 = 1}
  let T_neg : Set (BoundaryS1 × Euc 3) := boostStep1Target lam ∩ {p | p.1.1 1 = -1}
  have hcov : boostStep1Target lam ⊆ T_bdry ∪ (T_pos ∪ T_neg) := by
    intro p hp
    rcases hp.2 with h1 | hs1
    · exact Or.inl ⟨hp, h1⟩
    · rcases eq_or_eq_neg_of_abs_eq hs1 with hpos | hneg
      · exact Or.inr (Or.inl ⟨hp, hpos⟩)
      · exact Or.inr (Or.inr ⟨hp, hneg⟩)
  have hsub : T_bdry ∪ (T_pos ∪ T_neg) = boostStep1Target lam :=
    subset_antisymm (union_subset inter_subset_left (union_subset inter_subset_left inter_subset_left)) hcov
  rw [← hsub]
  rw [continuousOn_iff_continuous_domRestrict]
  let S := T_bdry ∪ (T_pos ∪ T_neg)
  let C_bdry : Set S := {q | a4CubeNorm q.1.2 = 1}
  let C_pos : Set S := {q | q.1.1.1 1 = 1}
  let C_neg : Set S := {q | q.1.1.1 1 = -1}
  have hC_bdry : IsClosed C_bdry :=
    isClosed_eq (a4CubeNorm_continuous.comp (continuous_snd.comp continuous_subtype_val)) continuous_const
  have hC_pos : IsClosed C_pos :=
    isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))) continuous_const
  have hC_neg : IsClosed C_neg :=
    isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))) continuous_const
  have hunion : C_bdry ∪ (C_pos ∪ C_neg) = Set.univ := by
    ext q; simp only [C_bdry, C_pos, C_neg, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    rcases q.2 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rw [← continuousOn_univ, ← hunion]
  refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ hC_pos hC_neg)
    hC_bdry (hC_pos.union hC_neg)
  · exact continuous_subtype_val.continuousOn.congr fun q hq => boostRetract2_eq_self hq
  · have hEq : Set.EqOn (fun q : S => boostRetract2 q.1) (fun q : S => boostRetractPos q.1) C_pos := by
      intro q hq
      have hqT : q.1 ∈ boostStep1Target lam := hsub ▸ q.2
      have hs1 : q.1.1.1 1 = 1 := hq
      change boostRetract2 q.1 = boostRetractPos q.1
      unfold boostRetract2
      split_ifs with hb hs0
      · exact (boostRetractPos_eq_self hlam hqT hs1 hb).symm
      · rfl
      · exfalso; linarith
    refine ContinuousOn.congr ?_ hEq
    have hv0 : ContinuousOn (fun q : S => q.1.2 0) C_pos :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
        (continuous_snd.comp continuous_subtype_val)).continuousOn
    have hv1 : ContinuousOn (fun q : S => q.1.2 1) C_pos :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
        (continuous_snd.comp continuous_subtype_val)).continuousOn
    have hv2 : ContinuousOn (fun q : S => q.1.2 2) C_pos :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        (continuous_snd.comp continuous_subtype_val)).continuousOn
    have hr : ContinuousOn (fun q : S => max |q.1.2 2| |q.1.2 1|) C_pos :=
      continuous_max.comp_continuousOn (hv2.abs.prodMk hv1.abs)
    have hden : ContinuousOn (fun q : S => max ((max |q.1.2 2| |q.1.2 1| + 1) / 2) |q.1.2 0|) C_pos :=
      continuous_max.comp_continuousOn (((hr.add continuousOn_const).div_const 2).prodMk hv0.abs)
    have hden_ne : ∀ q ∈ C_pos, max ((max |q.1.2 2| |q.1.2 1| + 1) / 2) |q.1.2 0| ≠ 0 := fun q hq => by
      have hpos := boostRetractPos_r_pos hlam (hsub ▸ q.2) hq
      exact (lt_of_lt_of_le (by linarith) (le_max_left _ _)).ne'
    have hr_ne : ∀ q ∈ C_pos, max |q.1.2 2| |q.1.2 1| ≠ 0 := fun q hq =>
      (boostRetractPos_r_pos hlam (hsub ▸ q.2) hq).ne'
    have hμ : ContinuousOn (fun q : S => 1 / max ((max |q.1.2 2| |q.1.2 1| + 1) / 2) |q.1.2 0|) C_pos :=
      continuousOn_const.div hden hden_ne
    have hsc : ContinuousOn (fun q : S =>
        (-1 + 1 / max ((max |q.1.2 2| |q.1.2 1| + 1) / 2) |q.1.2 0| *
          (max |q.1.2 2| |q.1.2 1| + 1)) / max |q.1.2 2| |q.1.2 1|) C_pos :=
      (continuousOn_const.add (hμ.mul (hr.add continuousOn_const))).div hr hr_ne
    have hv_out : ContinuousOn (fun q : S => (boostRetractPos q.1).2) C_pos := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn ?_
      rw [continuousOn_pi]; intro i; fin_cases i
      · exact hμ.mul hv0
      · exact hsc.mul hv1
      · exact hsc.mul hv2
    exact (continuous_fst.comp continuous_subtype_val).continuousOn.prodMk hv_out
  · have hEq : Set.EqOn (fun q : S => boostRetract2 q.1) (fun q : S => boostRetractNeg q.1) C_neg := by
      intro q hq
      have hqT : q.1 ∈ boostStep1Target lam := hsub ▸ q.2
      have hs1 : q.1.1.1 1 = -1 := hq
      change boostRetract2 q.1 = boostRetractNeg q.1
      unfold boostRetract2
      split_ifs with hb hs0
      · exact (boostRetractNeg_eq_self hlam hqT hs1 hb).symm
      · exfalso; linarith
      · rfl
    refine ContinuousOn.congr ?_ hEq
    have hv0 : ContinuousOn (fun q : S => q.1.2 0) C_neg :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp
        (continuous_snd.comp continuous_subtype_val)).continuousOn
    have hv1 : ContinuousOn (fun q : S => q.1.2 1) C_neg :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
        (continuous_snd.comp continuous_subtype_val)).continuousOn
    have hv2 : ContinuousOn (fun q : S => q.1.2 2) C_neg :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
        (continuous_snd.comp continuous_subtype_val)).continuousOn
    have hr : ContinuousOn (fun q : S => max |q.1.2 0| |q.1.2 1|) C_neg :=
      continuous_max.comp_continuousOn (hv0.abs.prodMk hv1.abs)
    have hden : ContinuousOn (fun q : S => max ((max |q.1.2 0| |q.1.2 1| + 1) / 2) |q.1.2 2|) C_neg :=
      continuous_max.comp_continuousOn (((hr.add continuousOn_const).div_const 2).prodMk hv2.abs)
    have hden_ne : ∀ q ∈ C_neg, max ((max |q.1.2 0| |q.1.2 1| + 1) / 2) |q.1.2 2| ≠ 0 := fun q hq => by
      have hpos := boostRetractNeg_r_pos hlam (hsub ▸ q.2) hq
      exact (lt_of_lt_of_le (by linarith) (le_max_left _ _)).ne'
    have hr_ne : ∀ q ∈ C_neg, max |q.1.2 0| |q.1.2 1| ≠ 0 := fun q hq =>
      (boostRetractNeg_r_pos hlam (hsub ▸ q.2) hq).ne'
    have hμ : ContinuousOn (fun q : S => 1 / max ((max |q.1.2 0| |q.1.2 1| + 1) / 2) |q.1.2 2|) C_neg :=
      continuousOn_const.div hden hden_ne
    have hsc : ContinuousOn (fun q : S =>
        (-1 + 1 / max ((max |q.1.2 0| |q.1.2 1| + 1) / 2) |q.1.2 2| *
          (max |q.1.2 0| |q.1.2 1| + 1)) / max |q.1.2 0| |q.1.2 1|) C_neg :=
      (continuousOn_const.add (hμ.mul (hr.add continuousOn_const))).div hr hr_ne
    have hv_out : ContinuousOn (fun q : S => (boostRetractNeg q.1).2) C_neg := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn ?_
      rw [continuousOn_pi]; intro i; fin_cases i
      · exact hsc.mul hv0
      · exact hsc.mul hv1
      · exact hμ.mul hv2
    exact (continuous_fst.comp continuous_subtype_val).continuousOn.prodMk hv_out

/-- Complete two-step retraction `a4CubeBox 1 \ boostFlatObstacle lam → a4CubeBoundary \ boostFlatObstacle lam`. -/
def boostModelRetract (p : BoundaryS1 × Euc 3) : BoundaryS1 × Euc 3 :=
  boostRetract2 (boostRetract1 p)

theorem boostModelRetract_mapsTo {lam : ℝ} (hlam : 4 ≤ lam) {p : BoundaryS1 × Euc 3}
    (hpBox : p ∈ a4CubeBox 1) (hpObs : p ∉ boostFlatObstacle lam) :
    a4CubeNorm (boostModelRetract p).2 = 1 ∧ boostModelRetract p ∉ boostFlatObstacle lam :=
  boostRetract2_mapsTo hlam (boostRetract1_mapsTo ⟨hpBox, hpObs⟩)

theorem boostModelRetract_eq_self {lam : ℝ} {p : BoundaryS1 × Euc 3}
    (hb : a4CubeNorm p.2 = 1) (hpObs : p ∉ boostFlatObstacle lam) :
    boostModelRetract p = p := by
  unfold boostModelRetract
  rw [boostRetract1_eq_self ⟨⟨hb.le, hpObs⟩, Or.inl hb⟩, boostRetract2_eq_self hb]

theorem boostModelRetract_continuousOn {lam : ℝ} (hlam : 0 ≤ lam) :
    ContinuousOn boostModelRetract (boostBoxCompl lam) :=
  (boostRetract2_continuousOn hlam).comp (boostRetract1_continuousOn lam) fun _ hp =>
    boostRetract1_mapsTo hp

/-! ### `S¹`-Stretched Collar Push Preserving `boostFlatObstacle lam` -/

/-- Piecewise-linear monotone `s`-stretch on `[-1, 1]` scaling `[-1/2, 1/2]` linearly by `c ∈ [1, 3/2]`
while fixing `±1` and `0` (`= id` when `c = 1`). -/
private def boostStretchS (c s : ℝ) : ℝ :=
  if 0 ≤ s then min (c * s) (1 - (2 - c) * (1 - s))
  else max (c * s) (-1 + (2 - c) * (1 + s))

private lemma boostStretchS_one {s : ℝ} : boostStretchS 1 s = s := by
  unfold boostStretchS
  split_ifs
  · have : 1 - (2 - (1 : ℝ)) * (1 - s) = s := by ring
    rw [one_mul, this, min_self]
  · have : -1 + (2 - (1 : ℝ)) * (1 + s) = s := by ring
    rw [one_mul, this, max_self]

private lemma boostStretchS_continuous :
    Continuous (fun p : {c : ℝ // 1 ≤ c ∧ c ≤ 3 / 2} × ℝ => boostStretchS p.1.1 p.2) := by
  have hc : Continuous (fun p : {c : ℝ // 1 ≤ c ∧ c ≤ 3 / 2} × ℝ => p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hs : Continuous (fun p : {c : ℝ // 1 ≤ c ∧ c ≤ 3 / 2} × ℝ => p.2) := continuous_snd
  refine Continuous.if_le
    ((hc.mul hs).min (continuous_const.sub ((continuous_const.sub hc).mul (continuous_const.sub hs))))
    ((hc.mul hs).max (continuous_const.add ((continuous_const.sub hc).mul (continuous_const.add hs))))
    continuous_const hs ?_
  intro p hp
  have hs0 : p.2 = 0 := hp.symm
  have hc1 : 1 ≤ p.1.1 := p.1.2.1
  rw [hs0, mul_zero, sub_zero, add_zero, mul_one]
  rw [min_eq_left (by linarith), max_eq_left (by linarith)]

private lemma boostStretchS_abs_le_one {c s : ℝ} (hc1 : 1 ≤ c) (hc2 : c ≤ 3 / 2) (hs : |s| ≤ 1) :
    |boostStretchS c s| ≤ 1 := by
  have hsb := abs_le.mp hs
  unfold boostStretchS
  split_ifs with h0
  · rw [abs_le]
    refine ⟨le_min (by nlinarith) (by nlinarith), (min_le_right _ _).trans (by nlinarith)⟩
  · rw [abs_le]
    refine ⟨(by nlinarith : -1 ≤ -1 + (2 - c) * (1 + s)).trans (le_max_right _ _),
      max_le (by nlinarith) (by nlinarith)⟩

private lemma boostStretchS_eq_mul_of_abs_le_half {c s : ℝ} (hc1 : 1 ≤ c) (hs : |s| ≤ 1 / 2) :
    boostStretchS c s = c * s := by
  have hsb := abs_le.mp hs
  unfold boostStretchS
  split_ifs with h0
  · exact min_eq_left (by nlinarith)
  · exact max_eq_left (by nlinarith)

private lemma boostStretchS_ge_half_of_gt_half {c s : ℝ} (hc1 : 1 ≤ c) (_hc2 : c ≤ 3 / 2)
    (hs1 : 1 / 2 < s) (hs2 : s ≤ 1) : 1 / 2 ≤ boostStretchS c s := by
  unfold boostStretchS
  rw [ite_eq_left (by linarith : (0 : ℝ) ≤ s)]
  exact le_min (by nlinarith) (by nlinarith)

private lemma boostStretchS_le_neg_half_of_lt_neg_half {c s : ℝ} (hc1 : 1 ≤ c) (_hc2 : c ≤ 3 / 2)
    (hs1 : -1 ≤ s) (hs2 : s < -(1 / 2)) : boostStretchS c s ≤ -(1 / 2) := by
  unfold boostStretchS
  rw [ite_eq_right (by linarith : ¬ (0 : ℝ) ≤ s)]
  exact max_le (by nlinarith) (by nlinarith)

private lemma boostStretchS_pos_one {c : ℝ} (hc1 : 1 ≤ c) (_hc2 : c ≤ 3 / 2) :
    boostStretchS c 1 = 1 := by
  unfold boostStretchS
  rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 1)]
  simp only [mul_one, sub_self, mul_zero, sub_zero]
  exact min_eq_right hc1

private lemma boostStretchS_neg_one {c : ℝ} (hc1 : 1 ≤ c) (_hc2 : c ≤ 3 / 2) :
    boostStretchS c (-1) = -1 := by
  unfold boostStretchS
  rw [ite_eq_right (by norm_num : ¬ (0 : ℝ) ≤ -1)]
  simp only [mul_neg_one, add_neg_cancel, mul_zero, add_zero]
  exact max_eq_right (by linarith)

/-- `S¹` lift of `boostStretchS c` preserving the sign of `c₀ = θ.1 0`. -/
private def boostStretchS1 (c : ℝ) (θ : BoundaryS1) : BoundaryS1 :=
  let s' := max (-1) (min 1 (boostStretchS c (θ.1 1)))
  let r := Real.sqrt (max 0 (1 - s' ^ 2))
  let c' := if 0 ≤ θ.1 0 then r else -r
  ⟨WithLp.toLp 2 ![c', s'], by
    rw [mem_sphere_zero_iff_norm]
    have hs'_le : |s'| ≤ 1 := by
      rw [abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have h1s : 0 ≤ 1 - s' ^ 2 := by rw [← sq_abs] at *; nlinarith [abs_nonneg s']
    have hsq : ‖(WithLp.toLp 2 ![c', s'] : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hc_sq : c' ^ 2 = r ^ 2 := by dsimp only [c']; split_ifs <;> ring
      rw [hc_sq]
      dsimp only [r]
      rw [Real.sq_sqrt (le_max_left _ _), max_eq_right h1s]; ring
    nlinarith [norm_nonneg (WithLp.toLp 2 ![c', s'] : Euc 2)]⟩

private lemma boostStretchS1_snd {c : ℝ} (hc1 : 1 ≤ c) (hc2 : c ≤ 3 / 2) (θ : BoundaryS1) :
    (boostStretchS1 c θ).1 1 = boostStretchS c (θ.1 1) := by
  change max (-1) (min 1 (boostStretchS c (θ.1 1))) = boostStretchS c (θ.1 1)
  have hb := abs_le.mp (boostStretchS_abs_le_one hc1 hc2 (boost_s1_abs_le_one θ 1))
  rw [min_eq_right hb.2, max_eq_right hb.1]

private lemma boostStretchS1_one (θ : BoundaryS1) : boostStretchS1 1 θ = θ := by
  have hs : (boostStretchS1 1 θ).1 1 = θ.1 1 := by
    rw [boostStretchS1_snd le_rfl (by norm_num), boostStretchS_one]
  have hcsq : 1 - (θ.1 1) ^ 2 = (θ.1 0) ^ 2 := by linarith [boost_s1_sq_sum θ]
  apply Subtype.ext; ext i; fin_cases i
  · change (if 0 ≤ θ.1 0 then Real.sqrt (max 0 (1 - (boostStretchS1 1 θ).1 1 ^ 2))
      else -Real.sqrt (max 0 (1 - (boostStretchS1 1 θ).1 1 ^ 2))) = θ.1 0
    rw [hs, hcsq, max_eq_right (sq_nonneg _), Real.sqrt_sq_eq_abs]
    split_ifs with h
    · exact abs_of_nonneg h
    · rw [abs_of_neg (lt_of_not_ge h), neg_neg]
  · exact hs

private lemma boostStretchS1_continuous :
    Continuous (fun p : {c : ℝ // 1 ≤ c ∧ c ≤ 3 / 2} × BoundaryS1 => boostStretchS1 p.1.1 p.2) := by
  have hs' : Continuous (fun p : {c : ℝ // 1 ≤ c ∧ c ≤ 3 / 2} × BoundaryS1 =>
      max (-1 : ℝ) (min 1 (boostStretchS p.1.1 (p.2.1 1)))) :=
    continuous_const.max (continuous_const.min
      (boostStretchS_continuous.comp (continuous_fst.prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)))))
  have hr : Continuous (fun p : {c : ℝ // 1 ≤ c ∧ c ≤ 3 / 2} × BoundaryS1 =>
      Real.sqrt (max 0 (1 - (max (-1 : ℝ) (min 1 (boostStretchS p.1.1 (p.2.1 1)))) ^ 2))) :=
    Real.continuous_sqrt.comp (continuous_const.max (continuous_const.sub (hs'.pow 2)))
  have hc0 : Continuous (fun p : {c : ℝ // 1 ≤ c ∧ c ≤ 3 / 2} × BoundaryS1 => p.2.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_snd)
  have hc' : Continuous (fun p : {c : ℝ // 1 ≤ c ∧ c ≤ 3 / 2} × BoundaryS1 =>
      if (0 : ℝ) ≤ p.2.1 0 then
        Real.sqrt (max 0 (1 - (max (-1 : ℝ) (min 1 (boostStretchS p.1.1 (p.2.1 1)))) ^ 2))
      else
        -Real.sqrt (max 0 (1 - (max (-1 : ℝ) (min 1 (boostStretchS p.1.1 (p.2.1 1)))) ^ 2))) := by
    refine Continuous.if_le hr hr.neg continuous_const hc0 ?_
    intro p hzero
    have h0 : p.2.1 0 = 0 := hzero.symm
    have hs1 : (p.2.1 1) ^ 2 = 1 := by
      have hsum := boost_s1_sq_sum p.2; rw [h0] at hsum; linarith
    have habs : |p.2.1 1| = 1 := by rw [← sq_abs] at hs1; nlinarith [abs_nonneg (p.2.1 1)]
    have hsq1 : (max (-1 : ℝ) (min 1 (boostStretchS p.1.1 (p.2.1 1)))) ^ 2 = 1 := by
      rcases eq_or_eq_neg_of_abs_eq habs with hpos | hneg
      · rw [hpos, boostStretchS_pos_one p.1.2.1 p.1.2.2]; norm_num
      · rw [hneg, boostStretchS_neg_one p.1.2.1 p.1.2.2]; norm_num
    rw [hsq1, sub_self, max_self, Real.sqrt_zero, neg_zero]
  refine Continuous.subtype_mk ?_ _
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i
  · simpa using hc'
  · simpa using hs'

/-- Key invariance: on `a4CubeBox (5 / 4)`, stretching `(θ, v) ↦ (boostStretchS1 c θ, c • v)`
for `c ∈ [1, 9 / 8]` preserves `boostFlatObstacle lam` (`lam ≥ 4`) EXACTLY! -/
private lemma boostStretch_preserves_obstacle {lam c : ℝ} (hlam : 4 ≤ lam)
    (hc1 : 1 ≤ c) (hc2 : c ≤ 9 / 8) {p : BoundaryS1 × Euc 3}
    (hpBox : a4CubeNorm p.2 ≤ 5 / 4) :
    (boostStretchS1 c p.1, c • p.2) ∈ boostFlatObstacle lam ↔ p ∈ boostFlatObstacle lam := by
  have hc_pos : 0 < c := by linarith
  have hc32 : c ≤ 3 / 2 := by linarith
  have hs' : (boostStretchS1 c p.1).1 1 = boostStretchS c (p.1.1 1) := boostStretchS1_snd hc1 hc32 p.1
  have hv1_le : |p.2 1| ≤ 5 / 4 := (a4CubeNorm_le_iff.mp hpBox).2.1
  have hcv1_le : |c * p.2 1| ≤ 45 / 32 := by
    rw [abs_mul, abs_of_pos hc_pos]; nlinarith [abs_nonneg (p.2 1)]
  by_cases hmid : |p.1.1 1| ≤ 1 / 2
  · have hmul : (boostStretchS1 c p.1).1 1 = c * p.1.1 1 :=
      hs'.trans (boostStretchS_eq_mul_of_abs_le_half hc1 hmid)
    exact boostFlatObstacle_cone_iff hc_pos hmul rfl
  · push Not at hmid
    have hs_abs : |p.1.1 1| ≤ 1 := boost_s1_abs_le_one p.1 1
    rcases lt_or_gt_of_ne (show p.1.1 1 ≠ 0 by intro hz; rw [hz, abs_zero] at hmid; norm_num at hmid)
        with hneg | hpos
    · have hlt : p.1.1 1 < -(1 / 2) := by rw [abs_of_neg hneg] at hmid; linarith
      have hge_neg1 : -1 ≤ p.1.1 1 := (abs_le.mp hs_abs).1
      have hs'_le : (boostStretchS1 c p.1).1 1 ≤ -(1 / 2) :=
        hs'.symm ▸ boostStretchS_le_neg_half_of_lt_neg_half hc1 hc32 hge_neg1 hlt
      constructor
      · rintro (⟨h0, h1⟩ | ⟨_, h1⟩)
        · left
          have h0' : c * p.2 0 = 0 := h0
          have h1' : c * p.2 1 = 0 := by
            rw [max_eq_left (by nlinarith : lam * (boostStretchS1 c p.1).1 1 ≤ 0)] at h1; exact h1
          exact ⟨(mul_eq_zero.mp h0').resolve_left hc_pos.ne', by
            rw [max_eq_left (by nlinarith : lam * p.1.1 1 ≤ 0)]
            exact (mul_eq_zero.mp h1').resolve_left hc_pos.ne'⟩
        · exfalso
          have h1' : c * p.2 1 = -lam * (boostStretchS1 c p.1).1 1 := by
            rw [max_eq_right (by nlinarith : 0 ≤ -lam * (boostStretchS1 c p.1).1 1)] at h1; exact h1
          have : c * p.2 1 ≤ 45 / 32 := (abs_le.mp hcv1_le).2
          nlinarith
      · rintro (⟨h0, h1⟩ | ⟨_, h1⟩)
        · left
          refine ⟨by change c * p.2 0 = 0; rw [h0, mul_zero], ?_⟩
          rw [max_eq_left (by nlinarith : lam * p.1.1 1 ≤ 0)] at h1
          change c * p.2 1 = max 0 (lam * (boostStretchS1 c p.1).1 1)
          rw [h1, mul_zero, max_eq_left (by nlinarith : lam * (boostStretchS1 c p.1).1 1 ≤ 0)]
        · exfalso
          rw [max_eq_right (by nlinarith : 0 ≤ -lam * p.1.1 1)] at h1
          have : p.2 1 ≤ 5 / 4 := (abs_le.mp hv1_le).2
          nlinarith
    · have hgt : 1 / 2 < p.1.1 1 := by rw [abs_of_pos hpos] at hmid; linarith
      have hle_1 : p.1.1 1 ≤ 1 := (abs_le.mp hs_abs).2
      have hs'_ge : 1 / 2 ≤ (boostStretchS1 c p.1).1 1 :=
        hs'.symm ▸ boostStretchS_ge_half_of_gt_half hc1 hc32 hgt hle_1
      constructor
      · rintro (⟨_, h1⟩ | ⟨h2, h1⟩)
        · exfalso
          have h1' : c * p.2 1 = lam * (boostStretchS1 c p.1).1 1 := by
            rw [max_eq_right (by nlinarith : 0 ≤ lam * (boostStretchS1 c p.1).1 1)] at h1; exact h1
          have : c * p.2 1 ≤ 45 / 32 := (abs_le.mp hcv1_le).2
          nlinarith
        · right
          have h2' : c * p.2 2 = 0 := h2
          have h1' : c * p.2 1 = 0 := by
            rw [max_eq_left (by nlinarith : -lam * (boostStretchS1 c p.1).1 1 ≤ 0)] at h1; exact h1
          exact ⟨(mul_eq_zero.mp h2').resolve_left hc_pos.ne', by
            rw [max_eq_left (by nlinarith : -lam * p.1.1 1 ≤ 0)]
            exact (mul_eq_zero.mp h1').resolve_left hc_pos.ne'⟩
      · rintro (⟨_, h1⟩ | ⟨h2, h1⟩)
        · exfalso
          rw [max_eq_right (by nlinarith : 0 ≤ lam * p.1.1 1)] at h1
          have : p.2 1 ≤ 5 / 4 := (abs_le.mp hv1_le).2
          nlinarith
        · right
          refine ⟨by change c * p.2 2 = 0; rw [h2, mul_zero], ?_⟩
          rw [max_eq_left (by nlinarith : -lam * p.1.1 1 ≤ 0)] at h1
          change c * p.2 1 = max 0 (-lam * (boostStretchS1 c p.1).1 1)
          rw [h1, mul_zero, max_eq_left (by nlinarith : -lam * (boostStretchS1 c p.1).1 1 ≤ 0)]

/-- Collar push in `S¹ × (-1 - δ, 1 + δ)³` pushing `a4CubeBox 1 \ boostFlatObstacle lam` into
`{1 + ε ≤ ‖v‖_∞ < 1 + δ} \ boostFlatObstacle lam` while fixing `{1 + 2ε ≤ ‖v‖_∞}` pointwise. -/
def boostModelPush (ε : ℝ) (p : BoundaryS1 × Euc 3) : BoundaryS1 × Euc 3 :=
  if a4CubeNorm p.2 ≤ 1 then
    let q := boostModelRetract p
    (boostStretchS1 (1 + ε) q.1, (1 + ε) • q.2)
  else if a4CubeNorm p.2 ≤ 1 + 2 * ε then
    let c := ((1 + ε) + (a4CubeNorm p.2 - 1) / 2) / a4CubeNorm p.2
    (boostStretchS1 c p.1, c • p.2)
  else p

theorem boostModelPush_props {lam δ ε : ℝ} (hlam : 4 ≤ lam) (hε : 0 < ε)
    (h2ε : 2 * ε < δ) (hε8 : ε ≤ 1 / 8)
    {p : BoundaryS1 × Euc 3} (hpOpen : p ∈ a4CubeOpen (1 + δ)) (hpObs : p ∉ boostFlatObstacle lam) :
    boostModelPush ε p ∈ a4CubeOpen (1 + δ) ∧
      boostModelPush ε p ∉ a4CubeBox 1 ∧
      boostModelPush ε p ∉ boostFlatObstacle lam ∧
      (1 + 2 * ε ≤ a4CubeNorm p.2 → boostModelPush ε p = p) := by
  have h1ε_pos : 0 < 1 + ε := by linarith
  unfold boostModelPush
  split_ifs with h1 h2
  · obtain ⟨hq_norm, hq_obs⟩ := boostModelRetract_mapsTo hlam h1 hpObs
    have hnorm : a4CubeNorm ((1 + ε) • (boostModelRetract p).2) = 1 + ε := by
      rw [a4CubeNorm_smul h1ε_pos.le, hq_norm, mul_one]
    refine ⟨?_, ?_, ?_, fun hge => by linarith⟩
    · change a4CubeNorm ((1 + ε) • (boostModelRetract p).2) < 1 + δ
      rw [hnorm]; linarith
    · change ¬ a4CubeNorm ((1 + ε) • (boostModelRetract p).2) ≤ 1
      rw [hnorm]; linarith
    · rw [boostStretch_preserves_obstacle hlam (by linarith) (by linarith) (by linarith)]
      exact hq_obs
  · have hgt1 : 1 < a4CubeNorm p.2 := lt_of_not_ge h1
    have hs_pos : 0 < a4CubeNorm p.2 := by linarith
    set c : ℝ := ((1 + ε) + (a4CubeNorm p.2 - 1) / 2) / a4CubeNorm p.2
    have hc_ge : 1 ≤ c := (one_le_div hs_pos).mpr (by linarith)
    have hc_le : c ≤ 9 / 8 := by
      rw [div_le_iff₀ hs_pos]; nlinarith
    have hnorm : a4CubeNorm (c • p.2) = (1 + ε) + (a4CubeNorm p.2 - 1) / 2 := by
      rw [a4CubeNorm_smul (by linarith : 0 ≤ c)]
      exact div_mul_cancel₀ _ hs_pos.ne'
    refine ⟨?_, ?_, ?_, fun hge => ?_⟩
    · change a4CubeNorm (c • p.2) < 1 + δ
      rw [hnorm]; linarith
    · change ¬ a4CubeNorm (c • p.2) ≤ 1
      rw [hnorm]; linarith
    · rw [boostStretch_preserves_obstacle hlam hc_ge hc_le (by linarith)]
      exact hpObs
    · have heq : a4CubeNorm p.2 = 1 + 2 * ε := le_antisymm h2 hge
      have hc1 : c = 1 := by
        dsimp only [c]; rw [heq]; field_simp [(by linarith : 1 + 2 * ε ≠ 0)]; ring
      change (boostStretchS1 c p.1, c • p.2) = p
      rw [hc1, boostStretchS1_one, one_smul]
  · have hgt : 1 + 2 * ε < a4CubeNorm p.2 := lt_of_not_ge h2
    refine ⟨hpOpen, ?_, hpObs, fun _ => rfl⟩
    change ¬ a4CubeNorm p.2 ≤ 1; linarith

theorem boostModelPush_continuousOn {lam δ ε : ℝ} (hlam : 0 ≤ lam) (hε : 0 < ε) (hε8 : ε ≤ 1 / 8) :
    ContinuousOn (boostModelPush ε) {p | p ∈ a4CubeOpen (1 + δ) ∧ p ∉ boostFlatObstacle lam} := by
  let U : Set (BoundaryS1 × Euc 3) := {p | p ∈ a4CubeOpen (1 + δ) ∧ p ∉ boostFlatObstacle lam}
  rw [continuousOn_iff_continuous_domRestrict]
  let C1 : Set U := {q | a4CubeNorm q.1.2 ≤ 1}
  let C2 : Set U := {q | 1 ≤ a4CubeNorm q.1.2 ∧ a4CubeNorm q.1.2 ≤ 1 + 2 * ε}
  let C3 : Set U := {q | 1 + 2 * ε ≤ a4CubeNorm q.1.2}
  have hnorm_cont : Continuous (fun q : U => a4CubeNorm q.1.2) :=
    a4CubeNorm_continuous.comp (continuous_snd.comp continuous_subtype_val)
  have hC1 : IsClosed C1 := isClosed_le hnorm_cont continuous_const
  have hC2 : IsClosed C2 :=
    (isClosed_le continuous_const hnorm_cont).inter (isClosed_le hnorm_cont continuous_const)
  have hC3 : IsClosed C3 := isClosed_le continuous_const hnorm_cont
  have hunion : C1 ∪ (C2 ∪ C3) = Set.univ := by
    ext q; simp only [C1, C2, C3, mem_union, mem_ofPred_eq, mem_univ, iff_true]
    by_cases h1 : a4CubeNorm q.1.2 ≤ 1
    · exact Or.inl h1
    · by_cases h2 : a4CubeNorm q.1.2 ≤ 1 + 2 * ε
      · exact Or.inr (Or.inl ⟨le_of_not_ge h1, h2⟩)
      · exact Or.inr (Or.inr (le_of_not_ge h2))
  rw [← continuousOn_univ, ← hunion]
  refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_ hC2 hC3) hC1
    (hC2.union hC3)
  · have hEq : Set.EqOn (fun q : U => boostModelPush ε q.1)
        (fun q : U => (boostStretchS1 (1 + ε) (boostModelRetract q.1).1,
          (1 + ε) • (boostModelRetract q.1).2)) C1 := fun q hq => by
      have hq' : a4CubeNorm q.1.2 ≤ 1 := hq
      change boostModelPush ε q.1 = _
      unfold boostModelPush; simp only [hq', ↓reduceIte]
    refine ContinuousOn.congr ?_ hEq
    have hret : ContinuousOn (fun q : U => boostModelRetract q.1) C1 :=
      (boostModelRetract_continuousOn hlam).comp continuous_subtype_val.continuousOn fun q hq =>
        ⟨hq, q.2.2⟩
    let c₁ : {c : ℝ // 1 ≤ c ∧ c ≤ 3 / 2} := ⟨1 + ε, by linarith, by linarith⟩
    have hf1 : ContinuousOn (fun q : U => (c₁, (boostModelRetract q.1).1)) C1 :=
      continuousOn_const.prodMk (continuous_fst.comp_continuousOn hret)
    have hθ : ContinuousOn (fun q : U => boostStretchS1 (1 + ε) (boostModelRetract q.1).1) C1 :=
      boostStretchS1_continuous.comp_continuousOn hf1
    have hv : ContinuousOn (fun q : U => (1 + ε) • (boostModelRetract q.1).2) C1 :=
      (continuousOn_const : ContinuousOn (fun _ : U => (1 + ε)) C1).smul
        (continuous_snd.comp_continuousOn hret)
    exact hθ.prodMk hv
  · have hEq : Set.EqOn (fun q : U => boostModelPush ε q.1)
        (fun q : U =>
          let c := ((1 + ε) + (a4CubeNorm q.1.2 - 1) / 2) / a4CubeNorm q.1.2
          (boostStretchS1 c q.1.1, c • q.1.2)) C2 := fun q hq => by
      change boostModelPush ε q.1 = _
      unfold boostModelPush
      by_cases h1 : a4CubeNorm q.1.2 ≤ 1
      · have hnorm1 : a4CubeNorm q.1.2 = 1 := le_antisymm h1 hq.1
        simp only [h1, ↓reduceIte]
        rw [boostModelRetract_eq_self hnorm1 q.2.2, hnorm1]
        have hc : ((1 + ε) + (1 - 1) / 2) / 1 = 1 + ε := by ring
        rw [hc]
      · have hq2 : a4CubeNorm q.1.2 ≤ 1 + 2 * ε := hq.2
        simp only [h1, hq2, ↓reduceIte]
    refine ContinuousOn.congr ?_ hEq
    have hsc : ContinuousOn (fun q : U =>
        ((1 + ε) + (a4CubeNorm q.1.2 - 1) / 2) / a4CubeNorm q.1.2) C2 :=
      (continuousOn_const.add ((hnorm_cont.continuousOn.sub continuousOn_const).div_const 2)).div
        hnorm_cont.continuousOn fun q hq => by linarith [hq.1]
    have hsc_sub : ContinuousOn (fun q : C2 =>
        (⟨((1 + ε) + (a4CubeNorm q.1.1.2 - 1) / 2) / a4CubeNorm q.1.1.2,
          (one_le_div (by linarith [q.2.1])).mpr (by linarith [q.2.2]),
          (div_le_iff₀ (by linarith [q.2.1])).mpr (by nlinarith [q.2.1])⟩ :
          {c : ℝ // 1 ≤ c ∧ c ≤ 3 / 2})) Set.univ := by
      rw [continuousOn_univ]
      exact Continuous.subtype_mk
        ((continuousOn_iff_continuous_domRestrict.mp hsc)) _
    have hθ : ContinuousOn (fun q : U =>
        boostStretchS1 (((1 + ε) + (a4CubeNorm q.1.2 - 1) / 2) / a4CubeNorm q.1.2) q.1.1) C2 := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hpair : Continuous (fun q : C2 =>
          ((⟨((1 + ε) + (a4CubeNorm q.1.1.2 - 1) / 2) / a4CubeNorm q.1.1.2,
            (one_le_div (by linarith [q.2.1])).mpr (by linarith [q.2.2]),
            (div_le_iff₀ (by linarith [q.2.1])).mpr (by nlinarith [q.2.1])⟩ :
            {c : ℝ // 1 ≤ c ∧ c ≤ 3 / 2}), q.1.1.1)) :=
        (continuousOn_univ.mp hsc_sub).prodMk
          (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
      exact boostStretchS1_continuous.comp hpair
    exact hθ.prodMk (hsc.smul (continuous_snd.comp continuous_subtype_val).continuousOn)
  · have hEq : Set.EqOn (fun q : U => boostModelPush ε q.1) (fun q : U => q.1) C3 := fun q hq => by
      have hq' : 1 + 2 * ε ≤ a4CubeNorm q.1.2 := hq
      change boostModelPush ε q.1 = q.1
      unfold boostModelPush
      by_cases h1 : a4CubeNorm q.1.2 ≤ 1
      · linarith
      · by_cases h2 : a4CubeNorm q.1.2 ≤ 1 + 2 * ε
        · have heq : a4CubeNorm q.1.2 = 1 + 2 * ε := le_antisymm h2 hq'
          simp only [h1, h2, ↓reduceIte]
          have hc1 : ((1 + ε) + (a4CubeNorm q.1.2 - 1) / 2) / a4CubeNorm q.1.2 = 1 := by
            rw [heq]; field_simp [(by linarith : 1 + 2 * ε ≠ 0)]; ring
          rw [hc1, boostStretchS1_one, one_smul]
        · simp only [h1, h2, ↓reduceIte]
    exact continuous_subtype_val.continuousOn.congr hEq

/-- **General `P1ARelativeCollarExcision` constructor for genuine transverse Hopf-link collar charts**:
Given any locally finite, pairwise disjoint, controlled open charts `e k : U k ≃ₜ a4CubeOpen (1 + δ k)`
sending `B k ↔ a4CubeBox 1` and `A ∩ U k ↔ boostFlatObstacle (lam k) ∩ a4CubeOpen (1 + δ k)` with
`4 ≤ lam k`, constructs a full `P1ARelativeCollarExcision B r η_fill A` unconditionally. -/
def p1aRelativeCollarExcision_of_flatTransverseCharts_Boost
    {M : Type} [MetricSpace M] {κ : Type}
    {B : κ → Set M} {r : M → HalfLine} {η_fill : ControlRadius} {A : Set M}
    (U : κ → Set M) (U_open : ∀ k, IsOpen (U k))
    (U_lf : LocallyFinite U) (U_pw : Pairwise (Disjoint on U))
    (contains : ∀ k, B k ⊆ U k)
    (small : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega)) (U k))
    (lam : κ → ℝ) (hlam : ∀ k, 4 ≤ lam k)
    (δ : κ → ℝ) (hδ : ∀ k, 0 < δ k)
    (e : ∀ k, U k ≃ₜ a4CubeOpen (1 + δ k))
    (heB : ∀ k (x : U k), x.1 ∈ B k ↔ (e k x).1 ∈ a4CubeBox 1)
    (heA : ∀ k (x : U k), x.1 ∈ A ↔ (e k x).1 ∈ boostFlatObstacle (lam k)) :
    P1ARelativeCollarExcision B r η_fill A where
  U := U
  U_open := U_open
  U_lf := U_lf
  U_pw := U_pw
  contains := contains
  small := small
  move := fun k D hD hbdy => by
    classical
    let C₀_mod : Set (a4CubeOpen (1 + δ k)) := {q | q.1 ∈ a4CubeBox (1 + δ k / 2)}
    have hC₀_mod_cpt : IsCompact C₀_mod := by
      have hsub : a4CubeBox (1 + δ k / 2) ⊆ a4CubeOpen (1 + δ k) := fun p hp => by
        change a4CubeNorm p.2 < 1 + δ k
        have hp' : a4CubeNorm p.2 ≤ 1 + δ k / 2 := hp
        linarith [hδ k]
      have hEq : Subtype.val '' C₀_mod = a4CubeBox (1 + δ k / 2) := by
        ext p; constructor
        · rintro ⟨q, hq, rfl⟩; exact hq
        · intro hp; exact ⟨⟨p, hsub hp⟩, hp, rfl⟩
      exact (Topology.IsInducing.subtypeVal'.isCompact_iff).mpr (hEq ▸ isCompact_a4CubeBox _)
    let C₀ : Set M := Subtype.val '' ((e k).symm '' C₀_mod)
    have hC₀_cpt : IsCompact C₀ :=
      (hC₀_mod_cpt.image (e k).symm.continuous).image continuous_subtype_val
    have hC₀_sub : C₀ ⊆ U k := by rintro _ ⟨x, _, rfl⟩; exact x.2
    have hS1_cpt : IsCompact (Set.univ : Set BoundaryS1) := by
      have : CompactSpace BoundaryS1 :=
        isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
      exact isCompact_univ
    let K_bdy : Set M := (fun z : BoundaryS1 => D (boundaryS1ToD2 z)) '' Set.univ
    have hKbdy_cpt : IsCompact K_bdy :=
      hS1_cpt.image (D.continuous.comp continuous_boundaryS1ToD2)
    have hInter_cpt : IsCompact (K_bdy ∩ C₀) := hKbdy_cpt.inter hC₀_cpt
    have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧ 2 * ε ≤ δ k / 2 ∧
        ∀ z : BoundaryS1, ∀ hU : D (boundaryS1ToD2 z) ∈ U k,
          1 + 2 * ε < a4CubeNorm (e k ⟨D (boundaryS1ToD2 z), hU⟩).1.2 := by
      by_cases hne : (K_bdy ∩ C₀).Nonempty
      · let K_sub : Set (U k) := {x | x.1 ∈ K_bdy ∩ C₀}
        have hKsub_cpt : IsCompact K_sub := by
          have hEq : Subtype.val '' K_sub = K_bdy ∩ C₀ := by
            ext y; constructor
            · rintro ⟨x, hx, rfl⟩; exact hx
            · intro hy; exact ⟨⟨y, hC₀_sub hy.2⟩, hy, rfl⟩
          exact Topology.IsInducing.subtypeVal'.isCompact_iff.mpr (hEq ▸ hInter_cpt)
        have hKsub_ne : K_sub.Nonempty := by
          obtain ⟨y, hy⟩ := hne; exact ⟨⟨y, hC₀_sub hy.2⟩, hy⟩
        let φ : U k → ℝ := fun x => a4CubeNorm (e k x).1.2
        have hφ_cont : Continuous φ :=
          a4CubeNorm_continuous.comp (continuous_snd.comp (continuous_subtype_val.comp (e k).continuous))
        obtain ⟨x₀, hx₀, hmin⟩ := hKsub_cpt.exists_isMinOn hKsub_ne hφ_cont.continuousOn
        have hx₀_gt : 1 < φ x₀ := by
          obtain ⟨⟨z, _, hz⟩, _⟩ := hx₀
          by_contra hle
          have hB : x₀.1 ∈ B k := (heB k x₀).mpr (not_lt.mp hle)
          rw [← hz] at hB
          exact hbdy z hB
        let ε := min (1 / 8 : ℝ) (min (δ k / 4) ((φ x₀ - 1) / 3))
        have hε_le_δ : ε ≤ δ k / 4 := (min_le_right (1 / 8 : ℝ) _).trans (min_le_left _ _)
        refine ⟨ε, lt_min (by norm_num) (lt_min (by linarith [hδ k]) (by linarith)),
          min_le_left _ _, by linarith [hε_le_δ], fun z hU => ?_⟩
        by_cases hC : D (boundaryS1ToD2 z) ∈ C₀
        · have hle_min : φ x₀ ≤ φ ⟨D (boundaryS1ToD2 z), hU⟩ := hmin ⟨⟨z, trivial, rfl⟩, hC⟩
          have hε_le : ε ≤ (φ x₀ - 1) / 3 := (min_le_right _ _).trans (min_le_right _ _)
          linarith
        · have hgt : 1 + δ k / 2 < a4CubeNorm (e k ⟨D (boundaryS1ToD2 z), hU⟩).1.2 := by
            by_contra hle
            exact hC ⟨⟨D (boundaryS1ToD2 z), hU⟩,
              ⟨e k ⟨D (boundaryS1ToD2 z), hU⟩, not_lt.mp hle, (e k).symm_apply_apply _⟩, rfl⟩
          have hε_le : ε ≤ δ k / 4 := (min_le_right _ _).trans (min_le_left _ _)
          linarith
      · let ε := min (1 / 8 : ℝ) (δ k / 4)
        refine ⟨ε, lt_min (by norm_num) (by linarith [hδ k]), min_le_left _ _,
          by linarith [min_le_right (1 / 8 : ℝ) (δ k / 4)], fun z hU => ?_⟩
        have hnotC : D (boundaryS1ToD2 z) ∉ C₀ := fun hC => hne ⟨_, ⟨z, trivial, rfl⟩, hC⟩
        have hgt : 1 + δ k / 2 < a4CubeNorm (e k ⟨D (boundaryS1ToD2 z), hU⟩).1.2 := by
          by_contra hle
          exact hnotC ⟨⟨D (boundaryS1ToD2 z), hU⟩,
            ⟨e k ⟨D (boundaryS1ToD2 z), hU⟩, not_lt.mp hle, (e k).symm_apply_apply _⟩, rfl⟩
        have hε_le : ε ≤ δ k / 4 := min_le_right _ _
        linarith
    obtain ⟨ε, hε_pos, hε8, h2ε_le, hε_bdy⟩ := hε_ex
    have h2ε_lt : 2 * ε < δ k := by linarith [hδ k]
    let L_mod : Set (a4CubeOpen (1 + δ k)) := {q | q.1 ∈ a4CubeBox (1 + 2 * ε)}
    have hL_mod_cpt : IsCompact L_mod := by
      have hsub : a4CubeBox (1 + 2 * ε) ⊆ a4CubeOpen (1 + δ k) := fun p hp => by
        change a4CubeNorm p.2 < 1 + δ k
        have hp' : a4CubeNorm p.2 ≤ 1 + 2 * ε := hp
        linarith
      have hEq : Subtype.val '' L_mod = a4CubeBox (1 + 2 * ε) := by
        ext p; constructor
        · rintro ⟨q, hq, rfl⟩; exact hq
        · intro hp; exact ⟨⟨p, hsub hp⟩, hp, rfl⟩
      exact Topology.IsInducing.subtypeVal'.isCompact_iff.mpr (hEq ▸ isCompact_a4CubeBox _)
    let L : Set M := Subtype.val '' ((e k).symm '' L_mod)
    have hL_cpt : IsCompact L :=
      (hL_mod_cpt.image (e k).symm.continuous).image continuous_subtype_val
    have hL_sub : L ⊆ U k := by rintro _ ⟨x, _, rfl⟩; exact x.2
    have hL_bdy : ∀ z : BoundaryS1, D (boundaryS1ToD2 z) ∉ L := by
      rintro z ⟨x, ⟨q, hq, rfl⟩, hx⟩
      have hU : D (boundaryS1ToD2 z) ∈ U k := hx ▸ ((e k).symm q).2
      have hsub_eq : (⟨D (boundaryS1ToD2 z), hU⟩ : U k) = (e k).symm q := Subtype.ext hx.symm
      have hgt := hε_bdy z hU
      rw [hsub_eq, (e k).apply_symm_apply] at hgt
      have hle : a4CubeNorm q.1.2 ≤ 1 + 2 * ε := hq
      linarith
    have hpush_open : ∀ u : D ⁻¹' U k,
        boostModelPush ε (e k ⟨D u.1, u.2⟩).1 ∈ a4CubeOpen (1 + δ k) := fun u =>
      (boostModelPush_props (hlam k) hε_pos h2ε_lt hε8 (e k ⟨D u.1, u.2⟩).2
        (fun hObs => hD u.1 ((heA k ⟨D u.1, u.2⟩).mpr hObs))).1
    let f_val : D ⁻¹' U k → U k := fun u =>
      (e k).symm ⟨boostModelPush ε (e k ⟨D u.1, u.2⟩).1, hpush_open u⟩
    have hf_cont : Continuous (fun u : D ⁻¹' U k => (f_val u).1) := by
      refine continuous_subtype_val.comp ((e k).symm.continuous.comp ?_)
      refine Continuous.subtype_mk ?_ _
      let g : D ⁻¹' U k → BoundaryS1 × Euc 3 := fun u => (e k ⟨D u.1, u.2⟩).1
      have hg_cont : Continuous g :=
        continuous_subtype_val.comp ((e k).continuous.comp
          ((D.continuous.comp continuous_subtype_val).subtype_mk fun u => u.2))
      have hg_mem : ∀ u : D ⁻¹' U k,
          g u ∈ {p | p ∈ a4CubeOpen (1 + δ k) ∧ p ∉ boostFlatObstacle (lam k)} := fun u =>
        ⟨(e k ⟨D u.1, u.2⟩).2, fun hObs => hD u.1 ((heA k ⟨D u.1, u.2⟩).mpr hObs)⟩
      exact (boostModelPush_continuousOn (by linarith [hlam k]) hε_pos hε8).comp_continuous
        hg_cont hg_mem
    refine ⟨L, hL_cpt, hL_sub, hL_bdy, ⟨fun u => (f_val u).1, hf_cont⟩, ?_, ?_⟩
    · intro u
      have hprops := boostModelPush_props (hlam k) hε_pos h2ε_lt hε8 (e k ⟨D u.1, u.2⟩).2
        (fun hObs => hD u.1 ((heA k ⟨D u.1, u.2⟩).mpr hObs))
      refine ⟨(f_val u).2, ?_⟩
      rintro (hA | hB)
      · exact hprops.2.2.1 (by simpa [f_val] using (heA k (f_val u)).mp hA)
      · exact hprops.2.1 (by simpa [f_val] using (heB k (f_val u)).mp hB)
    · intro u huNotL
      have hgt : 1 + 2 * ε < a4CubeNorm (e k ⟨D u.1, u.2⟩).1.2 := by
        by_contra hle
        exact huNotL ⟨⟨D u.1, u.2⟩, ⟨e k ⟨D u.1, u.2⟩, not_lt.mp hle, (e k).symm_apply_apply _⟩, rfl⟩
      have hprops := boostModelPush_props (hlam k) hε_pos h2ε_lt hε8 (e k ⟨D u.1, u.2⟩).2
        (fun hObs => hD u.1 ((heA k ⟨D u.1, u.2⟩).mpr hObs))
      have hfix := hprops.2.2.2 hgt.le
      change ((e k).symm ⟨boostModelPush ε (e k ⟨D u.1, u.2⟩).1, hpush_open u⟩).1 = D u.1
      have hsub : (⟨boostModelPush ε (e k ⟨D u.1, u.2⟩).1, hpush_open u⟩ : a4CubeOpen (1 + δ k)) =
          e k ⟨D u.1, u.2⟩ := Subtype.ext hfix
      rw [hsub, (e k).symm_apply_apply]

end TransverseModelExcision

section ParabolaCollarHomeomorphism

/-- Parabolic polar radius `R(x) = x₁² + |x₂|` on `Euc4` (`= 1` on `parabLensBdry4D`). -/
def boostParabRadius (x : Euc4) : ℝ :=
  x 1 ^ 2 + |x 2|

lemma continuous_boostParabRadius : Continuous boostParabRadius := by
  unfold boostParabRadius
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous).pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.abs)

/-- Open collar neighborhood around `parabLensBdry4D` in `Euc4` parametrized by `(r₀, δ)`. -/
def boostParabOpen (r₀ δ : ℝ) : Set Euc4 :=
  {x : Euc4 | 0 < boostParabRadius x ∧
    |x 0| < (1 + δ) * r₀ ∧
    |1 - (boostParabRadius x)⁻¹| < (1 + δ) * (r₀ / 2) ∧
    |x 3| < (1 + δ) * r₀}

/-- Closed solid torus `B_model ⊂ boostParabOpen r₀ δ` around `parabLensBdry4D`. -/
def boostParabBox (r₀ : ℝ) : Set Euc4 :=
  {x : Euc4 | 0 < boostParabRadius x ∧
    |x 0| ≤ r₀ ∧
    |1 - (boostParabRadius x)⁻¹| ≤ r₀ / 2 ∧
    |x 3| ≤ r₀}

lemma isOpen_boostParabOpen (r₀ δ : ℝ) : IsOpen (boostParabOpen r₀ δ) := by
  have hR := continuous_boostParabRadius
  have h0 : Continuous (fun x : Euc4 => |x 0|) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs
  have h3 : Continuous (fun x : Euc4 => |x 3|) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.abs
  have hopenR : IsOpen {x : Euc4 | 0 < boostParabRadius x} := isOpen_lt continuous_const hR
  have hInv : ContinuousOn (fun x : Euc4 => |1 - (boostParabRadius x)⁻¹|)
      {x : Euc4 | 0 < boostParabRadius x} :=
    (continuousOn_const.sub (hR.continuousOn.inv₀ fun x hx => (by exact hx.ne'))).abs
  have h3_open : IsOpen ({x : Euc4 | 0 < boostParabRadius x} ∩
      {x : Euc4 | |1 - (boostParabRadius x)⁻¹| < (1 + δ) * (r₀ / 2)}) :=
    hInv.isOpen_inter_preimage hopenR isOpen_Iio
  have hEq : boostParabOpen r₀ δ =
      ({x : Euc4 | 0 < boostParabRadius x} ∩
        {x : Euc4 | |1 - (boostParabRadius x)⁻¹| < (1 + δ) * (r₀ / 2)}) ∩
      ({x : Euc4 | |x 0| < (1 + δ) * r₀} ∩ {x : Euc4 | |x 3| < (1 + δ) * r₀}) := by
    ext x; simp only [boostParabOpen, mem_inter_iff, mem_ofPred_eq]; tauto
  rw [hEq]
  exact h3_open.inter ((isOpen_lt h0 continuous_const).inter (isOpen_lt h3 continuous_const))

lemma boostParabBox_subset_open {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ) :
    boostParabBox r₀ ⊆ boostParabOpen r₀ δ := by
  intro x ⟨hR, h0, h1, h3⟩
  exact ⟨hR, lt_of_le_of_lt h0 (by nlinarith), lt_of_le_of_lt h1 (by nlinarith),
    lt_of_le_of_lt h3 (by nlinarith)⟩

/-- `boostParabOpen r₀ δ` lies strictly inside `Metric.thickening (4 * r₀) parabLensBdry4D`
whenever `0 < r₀ ≤ 1 / 4` and `0 < δ ≤ 1 / 4`. -/
theorem boostParabOpen_subset_thickening {r₀ δ : ℝ}
    (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4) (_hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    boostParabOpen r₀ δ ⊆ Metric.thickening (4 * r₀) parabLensBdry4D := by
  intro x ⟨hR, h0, h1, h3⟩
  rw [Metric.mem_thickening_iff]
  set R := boostParabRadius x
  have hR_pos : 0 < R := hR
  have hinv_lt : |1 - R⁻¹| < (5 / 8) * r₀ := lt_of_lt_of_le h1 (by nlinarith)
  have hinv_b : 1 - (5 / 8) * r₀ < R⁻¹ ∧ R⁻¹ < 1 + (5 / 8) * r₀ := by
    have := abs_lt.mp hinv_lt; constructor <;> linarith
  have hinv_ge : (27 / 32 : ℝ) < R⁻¹ := by linarith
  have hR_le : R < 32 / 27 := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 27)]
    have hmul := mul_lt_mul_of_pos_right hinv_ge hR_pos
    rw [inv_mul_cancel₀ hR_pos.ne'] at hmul
    linarith
  have hsqrtR_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
  let y : Euc4 := WithLp.toLp 2 ![(0 : ℝ), x 1 / Real.sqrt R, x 2 / R, 0]
  have hy_mem : y ∈ parabLensBdry4D := by
    have hsq1 : (x 1 / Real.sqrt R) ^ 2 = x 1 ^ 2 / R := by
      rw [div_pow, Real.sq_sqrt hR_pos.le]
    have hsum : (x 1 / Real.sqrt R) ^ 2 + |x 2 / R| = 1 := by
      rw [hsq1, abs_div, abs_of_pos hR_pos, ← add_div]
      exact div_self hR_pos.ne'
    have hx1_le : |x 1 / Real.sqrt R| ≤ 1 := by
      have : (x 1 / Real.sqrt R) ^ 2 ≤ 1 := by linarith [abs_nonneg (x 2 / R)]
      rw [← sq_abs] at this; nlinarith [abs_nonneg (x 1 / Real.sqrt R)]
    refine ⟨rfl, rfl, hx1_le, ?_⟩
    rcases le_or_gt 0 (x 2 / R) with hpos | hneg
    · right; rw [abs_of_nonneg hpos] at hsum; change x 2 / R = 1 - (x 1 / Real.sqrt R) ^ 2; linarith
    · left; rw [abs_of_neg hneg] at hsum; change x 2 / R = (x 1 / Real.sqrt R) ^ 2 - 1; linarith
  refine ⟨y, hy_mem, ?_⟩
  rw [dist_eq_norm]
  have hdiff_R : |1 - R⁻¹| < (5 / 8) * r₀ := hinv_lt
  have hdiff_sqrt : |1 - (Real.sqrt R)⁻¹| ≤ |1 - R⁻¹| := by
    have hfact : 1 - R⁻¹ = (1 - (Real.sqrt R)⁻¹) * (1 + (Real.sqrt R)⁻¹) := by
      have hsq : ((Real.sqrt R)⁻¹) ^ 2 = R⁻¹ := by rw [inv_pow, Real.sq_sqrt hR_pos.le]
      nlinarith
    rw [hfact, abs_mul, abs_of_pos (by positivity : 0 < 1 + (Real.sqrt R)⁻¹)]
    have hge1 : 1 ≤ 1 + (Real.sqrt R)⁻¹ := by linarith [inv_pos.mpr hsqrtR_pos]
    nlinarith [abs_nonneg (1 - (Real.sqrt R)⁻¹)]
  have hx1_sq_le : x 1 ^ 2 ≤ R := by
    change x 1 ^ 2 ≤ x 1 ^ 2 + |x 2|; linarith [abs_nonneg (x 2)]
  have hx2_abs_le : |x 2| ≤ R := by
    change |x 2| ≤ x 1 ^ 2 + |x 2|; linarith [sq_nonneg (x 1)]
  have hx2_sq_le : x 2 ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (x 2), hR_pos.le]
  have ht0 : (x 0 - y 0) ^ 2 < ((5 / 4) * r₀) ^ 2 := by
    have h0' : |x 0| < (5 / 4) * r₀ := lt_of_lt_of_le h0 (by nlinarith)
    have : x 0 - y 0 = x 0 := by simp [y]
    rw [this, ← sq_abs]; nlinarith [abs_nonneg (x 0)]
  have ht3 : (x 3 - y 3) ^ 2 < ((5 / 4) * r₀) ^ 2 := by
    have h3' : |x 3| < (5 / 4) * r₀ := lt_of_lt_of_le h3 (by nlinarith)
    have : x 3 - y 3 = x 3 := by simp [y]
    rw [this, ← sq_abs]; nlinarith [abs_nonneg (x 3)]
  have ht1 : (x 1 - y 1) ^ 2 < 2 * r₀ ^ 2 := by
    have h1eq : x 1 - y 1 = x 1 * (1 - (Real.sqrt R)⁻¹) := by simp [y]; ring
    rw [h1eq, mul_pow, ← sq_abs (1 - (Real.sqrt R)⁻¹)]
    have hsqd : |1 - (Real.sqrt R)⁻¹| ^ 2 < ((5 / 8) * r₀) ^ 2 := by
      have : |1 - (Real.sqrt R)⁻¹| < (5 / 8) * r₀ := lt_of_le_of_lt hdiff_sqrt hdiff_R
      nlinarith [abs_nonneg (1 - (Real.sqrt R)⁻¹), hr₀]
    nlinarith only [hx1_sq_le, hR_le, hsqd, sq_nonneg (x 1), sq_nonneg r₀, hr₀]
  have ht2 : (x 2 - y 2) ^ 2 < 2 * r₀ ^ 2 := by
    have h2eq : x 2 - y 2 = x 2 * (1 - R⁻¹) := by simp [y]; ring
    rw [h2eq, mul_pow, ← sq_abs (1 - R⁻¹)]
    have hsqd : |1 - R⁻¹| ^ 2 < ((5 / 8) * r₀) ^ 2 := by
      nlinarith only [hdiff_R, abs_nonneg (1 - R⁻¹), hr₀]
    have hR2 : R ^ 2 < 2 := by nlinarith only [hR_pos, hR_le]
    nlinarith only [hx2_sq_le, hR2, hsqd, sq_nonneg (x 2), sq_nonneg r₀, hr₀]
  have hnsq : ‖x - y‖ ^ 2 < (4 * r₀) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    nlinarith only [ht0, ht1, ht2, ht3, hr₀]
  nlinarith only [hnsq, norm_nonneg (x - y), hr₀]

/-- Forward map from `boostParabOpen r₀ δ` to `a4CubeOpen (1 + δ)`. -/
def boostParabToCubeFun {r₀ δ : ℝ} (hr₀ : 0 < r₀) (x : boostParabOpen r₀ δ) :
    a4CubeOpen (1 + δ) := by
  let R := boostParabRadius x.1
  have hR : 0 < R := x.2.1
  let s := x.1 2 / R
  let c := x.1 1 * Real.sqrt ((1 + |s|) / R)
  let θ : BoundaryS1 := ⟨WithLp.toLp 2 ![c, s], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![c, s] : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hnn : 0 ≤ (1 + |s|) / R := div_nonneg (by linarith [abs_nonneg s]) hR.le
      have hcsq : c ^ 2 = x.1 1 ^ 2 * ((1 + |s|) / R) := by
        dsimp only [c]; rw [mul_pow, Real.sq_sqrt hnn]
      rw [hcsq]
      have hx1 : x.1 1 ^ 2 = R - |x.1 2| := by unfold R boostParabRadius; ring
      have habs_s : |s| = |x.1 2| / R := by dsimp only [s]; rw [abs_div, abs_of_pos hR]
      rw [hx1, habs_s]
      dsimp only [s]
      have hne : R ≠ 0 := hR.ne'
      field_simp [hne]
      have hsq2 : |x.1 2| ^ 2 = x.1 2 ^ 2 := sq_abs (x.1 2)
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![c, s] : Euc 2)]⟩
  let v : Euc 3 := WithLp.toLp 2 ![x.1 0 / r₀, (1 - R⁻¹) / (r₀ / 2), x.1 3 / r₀]
  refine ⟨(θ, v), ?_⟩
  change a4CubeNorm v < 1 + δ
  unfold a4CubeNorm
  have hv0 : |v 0| < 1 + δ := by
    change |x.1 0 / r₀| < 1 + δ
    rw [abs_div, abs_of_pos hr₀, div_lt_iff₀ hr₀]
    exact x.2.2.1
  have hv1 : |v 1| < 1 + δ := by
    change |(1 - R⁻¹) / (r₀ / 2)| < 1 + δ
    rw [abs_div, abs_of_pos (by linarith : 0 < r₀ / 2), div_lt_iff₀ (by linarith : 0 < r₀ / 2)]
    exact x.2.2.2.1
  have hv2 : |v 2| < 1 + δ := by
    change |x.1 3 / r₀| < 1 + δ
    rw [abs_div, abs_of_pos hr₀, div_lt_iff₀ hr₀]
    exact x.2.2.2.2
  exact max_lt (max_lt hv0 hv1) hv2

/-- Inverse map from `a4CubeOpen (1 + δ)` to `boostParabOpen r₀ δ` (`0 < r₀ ≤ 1/4`, `0 < δ ≤ 1/4`). -/
def boostCubeToParabFun {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4)
    (hδ' : δ ≤ 1 / 4) (q : a4CubeOpen (1 + δ)) : boostParabOpen r₀ δ := by
  have hv0_lt : |q.1.2 0| < 1 + δ := (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) q.2)
  have hv1_lt : |q.1.2 1| < 1 + δ := (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) q.2)
  have hv2_lt : |q.1.2 2| < 1 + δ := (lt_of_le_of_lt (le_max_right _ _) q.2)
  have h1_sub_pos : 0 < 1 - (r₀ / 2) * q.1.2 1 := by
    have hle : q.1.2 1 < 5 / 4 := lt_of_lt_of_le (abs_lt.mp hv1_lt).2 (by linarith)
    nlinarith
  let R := (1 - (r₀ / 2) * q.1.2 1)⁻¹
  have hR_pos : 0 < R := inv_pos.mpr h1_sub_pos
  let s := q.1.1.1 1
  let c := q.1.1.1 0
  have h1s_pos : 0 < 1 + |s| := by linarith [abs_nonneg s]
  let x : Euc4 := WithLp.toLp 2 ![r₀ * q.1.2 0, c * Real.sqrt (R / (1 + |s|)), R * s, r₀ * q.1.2 2]
  have hxR : boostParabRadius x = R := by
    unfold boostParabRadius
    change (c * Real.sqrt (R / (1 + |s|))) ^ 2 + |R * s| = R
    rw [mul_pow, Real.sq_sqrt (div_nonneg hR_pos.le h1s_pos.le), abs_mul, abs_of_pos hR_pos]
    have hcsq : c ^ 2 = (1 - |s|) * (1 + |s|) := by
      have hsum := boost_s1_sq_sum q.1.1
      have : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
      change c ^ 2 + s ^ 2 = 1 at hsum
      nlinarith
    rw [hcsq]
    field_simp [h1s_pos.ne']
    ring
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · rwa [hxR]
  · change |r₀ * q.1.2 0| < (1 + δ) * r₀
    rw [abs_mul, abs_of_pos hr₀]; nlinarith
  · rw [hxR]
    change |1 - R⁻¹| < (1 + δ) * (r₀ / 2)
    have hinv : 1 - R⁻¹ = (r₀ / 2) * q.1.2 1 := by
      dsimp only [R]; rw [inv_inv]; ring
    rw [hinv, abs_mul, abs_of_pos (by linarith : 0 < r₀ / 2)]; nlinarith
  · change |r₀ * q.1.2 2| < (1 + δ) * r₀
    rw [abs_mul, abs_of_pos hr₀]; nlinarith

/-- Explicit closed-form homeomorphism `boostParabOpen r₀ δ ≃ₜ a4CubeOpen (1 + δ)`. -/
def boostParabToCube {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4)
    (hδ' : δ ≤ 1 / 4) : boostParabOpen r₀ δ ≃ₜ a4CubeOpen (1 + δ) where
  toFun := boostParabToCubeFun hr₀
  invFun := boostCubeToParabFun hr₀ hr₀' hδ'
  left_inv x := by
    apply Subtype.ext
    set R := boostParabRadius x.1
    have hR : 0 < R := x.2.1
    set s := x.1 2 / R
    have h1s : 0 < 1 + |s| := by linarith [abs_nonneg s]
    have hR_back : (1 - (r₀ / 2) * ((1 - R⁻¹) / (r₀ / 2)))⁻¹ = R := by
      have hr2 : r₀ / 2 ≠ 0 := by linarith
      rw [mul_div_cancel₀ _ hr2, sub_sub_cancel, inv_inv]
    ext i; fin_cases i
    · change r₀ * (x.1 0 / r₀) = x.1 0
      exact mul_div_cancel₀ _ hr₀.ne'
    · change (x.1 1 * Real.sqrt ((1 + |s|) / R)) *
          Real.sqrt ((1 - (r₀ / 2) * ((1 - R⁻¹) / (r₀ / 2)))⁻¹ / (1 + |s|)) = x.1 1
      rw [hR_back, mul_assoc, ← Real.sqrt_mul (div_nonneg h1s.le hR.le)]
      have hprod : (1 + |s|) / R * (R / (1 + |s|)) = 1 := by
        field_simp [hR.ne', h1s.ne']
      rw [hprod, Real.sqrt_one, mul_one]
    · change (1 - (r₀ / 2) * ((1 - R⁻¹) / (r₀ / 2)))⁻¹ * s = x.1 2
      rw [hR_back]; exact mul_div_cancel₀ _ hR.ne'
    · change r₀ * (x.1 3 / r₀) = x.1 3
      exact mul_div_cancel₀ _ hr₀.ne'
  right_inv q := by
    apply Subtype.ext
    have hv1_lt : |q.1.2 1| < 1 + δ := (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) q.2)
    have h1_sub_pos : 0 < 1 - (r₀ / 2) * q.1.2 1 := by
      have hle : q.1.2 1 < 5 / 4 := lt_of_lt_of_le (abs_lt.mp hv1_lt).2 (by linarith)
      nlinarith
    set R := (1 - (r₀ / 2) * q.1.2 1)⁻¹
    have hR_pos : 0 < R := inv_pos.mpr h1_sub_pos
    set s := q.1.1.1 1
    set c := q.1.1.1 0
    have h1s_pos : 0 < 1 + |s| := by linarith [abs_nonneg s]
    have hxR : boostParabRadius (boostCubeToParabFun hr₀ hr₀' hδ' q).1 = R := by
      unfold boostParabRadius boostCubeToParabFun
      change (c * Real.sqrt (R / (1 + |s|))) ^ 2 + |R * s| = R
      rw [mul_pow, Real.sq_sqrt (div_nonneg hR_pos.le h1s_pos.le), abs_mul, abs_of_pos hR_pos]
      have hcsq : c ^ 2 = (1 - |s|) * (1 + |s|) := by
        have hsum := boost_s1_sq_sum q.1.1
        have : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
        change c ^ 2 + s ^ 2 = 1 at hsum
        nlinarith
      rw [hcsq]; field_simp [h1s_pos.ne']; ring
    ext1
    · apply Subtype.ext; ext i; fin_cases i
      · change (boostCubeToParabFun hr₀ hr₀' hδ' q).1 1 *
            Real.sqrt ((1 + |(boostCubeToParabFun hr₀ hr₀' hδ' q).1 2 /
              boostParabRadius (boostCubeToParabFun hr₀ hr₀' hδ' q).1|) /
              boostParabRadius (boostCubeToParabFun hr₀ hr₀' hδ' q).1) = c
        rw [hxR]
        change (c * Real.sqrt (R / (1 + |s|))) * Real.sqrt ((1 + |R * s / R|) / R) = c
        rw [mul_div_cancel_left₀ _ hR_pos.ne', mul_assoc,
          ← Real.sqrt_mul (div_nonneg hR_pos.le h1s_pos.le)]
        have hprod : R / (1 + |s|) * ((1 + |s|) / R) = 1 := by
          field_simp [hR_pos.ne', h1s_pos.ne']
        rw [hprod, Real.sqrt_one, mul_one]
      · change (boostCubeToParabFun hr₀ hr₀' hδ' q).1 2 /
            boostParabRadius (boostCubeToParabFun hr₀ hr₀' hδ' q).1 = s
        rw [hxR]
        change R * s / R = s
        exact mul_div_cancel_left₀ _ hR_pos.ne'
    · ext i; fin_cases i
      · change r₀ * q.1.2 0 / r₀ = q.1.2 0
        exact mul_div_cancel_left₀ _ hr₀.ne'
      · change (1 - (boostParabRadius (boostCubeToParabFun hr₀ hr₀' hδ' q).1)⁻¹) / (r₀ / 2) = q.1.2 1
        rw [hxR]; dsimp only [R]; rw [inv_inv]
        have hr2 : r₀ / 2 ≠ 0 := by linarith
        field_simp [hr2]; ring
      · change r₀ * q.1.2 2 / r₀ = q.1.2 2
        exact mul_div_cancel_left₀ _ hr₀.ne'
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hR : Continuous (fun x : boostParabOpen r₀ δ => boostParabRadius x.1) :=
      continuous_boostParabRadius.comp continuous_subtype_val
    have hR_ne : ∀ x : boostParabOpen r₀ δ, boostParabRadius x.1 ≠ 0 := fun x => x.2.1.ne'
    have hx (i : Fin 4) : Continuous (fun x : boostParabOpen r₀ δ => x.1 i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val
    have hs : Continuous (fun x : boostParabOpen r₀ δ => x.1 2 / boostParabRadius x.1) :=
      (hx 2).div hR hR_ne
    have hc : Continuous (fun x : boostParabOpen r₀ δ =>
        x.1 1 * Real.sqrt ((1 + |x.1 2 / boostParabRadius x.1|) / boostParabRadius x.1)) :=
      (hx 1).mul (Real.continuous_sqrt.comp ((continuous_const.add hs.abs).div hR hR_ne))
    have hθ : Continuous (fun x : boostParabOpen r₀ δ => (boostParabToCubeFun hr₀ x).1.1) := by
      refine Continuous.subtype_mk ?_ _
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · simpa using hc
      · simpa using hs
    have hv : Continuous (fun x : boostParabOpen r₀ δ => (boostParabToCubeFun hr₀ x).1.2) := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact (hx 0).div_const r₀
      · exact (continuous_const.sub (hR.inv₀ hR_ne)).div_const (r₀ / 2)
      · exact (hx 3).div_const r₀
    exact hθ.prodMk hv
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hv (i : Fin 3) : Continuous (fun q : a4CubeOpen (1 + δ) => q.1.2 i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_snd.comp continuous_subtype_val)
    have hθ (i : Fin 2) : Continuous (fun q : a4CubeOpen (1 + δ) => q.1.1.1 i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
    have hden_ne : ∀ q : a4CubeOpen (1 + δ), 1 - (r₀ / 2) * q.1.2 1 ≠ 0 := fun q => by
      have hv1_lt : |q.1.2 1| < 1 + δ :=
        lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) q.2
      have hle : q.1.2 1 < 5 / 4 := lt_of_lt_of_le (abs_lt.mp hv1_lt).2 (by linarith)
      linarith [show (r₀ / 2) * q.1.2 1 < 1 by nlinarith]
    have hR : Continuous (fun q : a4CubeOpen (1 + δ) => (1 - (r₀ / 2) * q.1.2 1)⁻¹) :=
      (continuous_const.sub (continuous_const.mul (hv 1))).inv₀ hden_ne
    have h1s_ne : ∀ q : a4CubeOpen (1 + δ), 1 + |q.1.1.1 1| ≠ 0 := fun q => by
      linarith [abs_nonneg (q.1.1.1 1)]
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const.mul (hv 0)
    · exact (hθ 0).mul (Real.continuous_sqrt.comp (hR.div (continuous_const.add (hθ 1).abs) h1s_ne))
    · exact hR.mul (hθ 1)
    · exact continuous_const.mul (hv 2)

/-- Exact correspondence between `boostParabBox r₀` and `a4CubeBox 1`. -/
theorem boostParabToCube_mem_box_iff {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4)
    (hδ' : δ ≤ 1 / 4) (x : boostParabOpen r₀ δ) :
    x.1 ∈ boostParabBox r₀ ↔ (boostParabToCube hr₀ hr₀' hδ' x).1 ∈ a4CubeBox 1 := by
  change (0 < boostParabRadius x.1 ∧ |x.1 0| ≤ r₀ ∧ |1 - (boostParabRadius x.1)⁻¹| ≤ r₀ / 2 ∧
      |x.1 3| ≤ r₀) ↔ a4CubeNorm (boostParabToCubeFun hr₀ x).1.2 ≤ 1
  rw [a4CubeNorm_le_iff]
  have h0 : |x.1 0 / r₀| ≤ 1 ↔ |x.1 0| ≤ r₀ := by
    rw [abs_div, abs_of_pos hr₀, div_le_one hr₀]
  have h1 : |(1 - (boostParabRadius x.1)⁻¹) / (r₀ / 2)| ≤ 1 ↔
      |1 - (boostParabRadius x.1)⁻¹| ≤ r₀ / 2 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < r₀ / 2), div_le_one (by linarith : 0 < r₀ / 2)]
  have h3 : |x.1 3 / r₀| ≤ 1 ↔ |x.1 3| ≤ r₀ := by
    rw [abs_div, abs_of_pos hr₀, div_le_one hr₀]
  exact ⟨fun h => ⟨h0.mpr h.2.1, h1.mpr h.2.2.1, h3.mpr h.2.2.2⟩,
    fun h => ⟨x.2.1, h0.mp h.1, h1.mp h.2.1, h3.mp h.2.2⟩⟩

/-- Exact correspondence between `parabSheetF` and `boostFlatSheet0 (4 / r₀)` inside `boostParabOpen r₀ δ`. -/
theorem boostParabToCube_mem_sheetF_iff {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4)
    (hδ' : δ ≤ 1 / 4) (x : boostParabOpen r₀ δ) :
    x.1 ∈ Set.range parabSheetF ↔
      (boostParabToCube hr₀ hr₀' hδ' x).1 ∈ boostFlatSheet0 (4 / r₀) := by
  set R := boostParabRadius x.1
  have hR : 0 < R := x.2.1
  set s := x.1 2 / R
  have hxF : x.1 ∈ Set.range parabSheetF ↔ x.1 0 = 0 ∧ x.1 2 = x.1 1 ^ 2 - 1 := by
    constructor
    · rintro ⟨p, hp⟩
      have h0 : x.1 0 = 0 := by rw [← hp]; rfl
      have h1 : x.1 1 = p 0 := by rw [← hp]; rfl
      have h2 : x.1 2 = p 0 ^ 2 - 1 := by rw [← hp]; rfl
      exact ⟨h0, by rw [h2, h1]⟩
    · rintro ⟨h0, h2⟩
      refine ⟨WithLp.toLp 2 ![x.1 1, x.1 3], ?_⟩
      ext i; fin_cases i <;> simp [parabSheetF, h0, h2]
  rw [hxF]
  have h0_iff : x.1 0 / r₀ = 0 ↔ x.1 0 = 0 := div_eq_zero_iff.trans (or_iff_left hr₀.ne')
  have hv1_eq : (boostParabToCube hr₀ hr₀' hδ' x).1.2 1 = (2 / r₀) * (1 - R⁻¹) := by
    change (1 - R⁻¹) / (r₀ / 2) = (2 / r₀) * (1 - R⁻¹)
    field_simp [hr₀.ne']
  have hlam_pos : 0 < 4 / r₀ := div_pos (by norm_num) hr₀
  have hmul_max : max 0 ((4 / r₀) * s) = (4 / r₀) * max 0 s := by
    rw [mul_max_of_nonneg 0 s hlam_pos.le, mul_zero]
  have hmax2 : |s| + s = 2 * max 0 s := by
    rcases le_or_gt 0 s with hs | hs
    · rw [abs_of_nonneg hs, max_eq_right hs]; ring
    · rw [abs_of_neg hs, max_eq_left hs.le]; ring
  change (x.1 0 = 0 ∧ x.1 2 = x.1 1 ^ 2 - 1) ↔
    (x.1 0 / r₀ = 0 ∧ (boostParabToCube hr₀ hr₀' hδ' x).1.2 1 = max 0 ((4 / r₀) * s))
  rw [h0_iff, hv1_eq, hmul_max]
  refine and_congr_right fun _ => ?_
  have hx1 : x.1 1 ^ 2 = R - |x.1 2| := by unfold R boostParabRadius; ring
  have h2eq : x.1 2 = R * s := (mul_div_cancel₀ (x.1 2) hR.ne').symm
  have habs2 : |x.1 2| = R * |s| := by rw [h2eq, abs_mul, abs_of_pos hR]
  constructor
  · intro hpar
    have hR_eq : R * (1 - |s| - s) = 1 := by
      have : R * s = R - R * |s| - 1 := by rw [← h2eq, ← habs2, ← hx1]; exact hpar
      linarith
    have hinv_eq : R⁻¹ = 1 - |s| - s := by
      have hmul := congrArg (fun t => R⁻¹ * t) hR_eq
      rw [← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul, mul_one] at hmul
      exact hmul.symm
    have h1sub : 1 - R⁻¹ = 2 * max 0 s := by linarith
    rw [h1sub]; ring
  · intro hv1
    have h1sub : 1 - R⁻¹ = 2 * max 0 s := by
      have hmul := congrArg (fun t => (r₀ / 2) * t) hv1
      dsimp only at hmul
      have hL : (r₀ / 2) * ((2 / r₀) * (1 - R⁻¹)) = 1 - R⁻¹ := by
        field_simp [hr₀.ne']
      have hR' : (r₀ / 2) * ((4 / r₀) * max 0 s) = 2 * max 0 s := by
        field_simp [hr₀.ne']; ring
      linarith
    have hinv_eq : R⁻¹ = 1 - |s| - s := by linarith
    have hR_eq : R * (1 - |s| - s) = 1 := by
      rw [← hinv_eq, mul_inv_cancel₀ hR.ne']
    have : R * s = R - R * |s| - 1 := by linarith
    rw [h2eq, hx1, habs2]; exact this

/-- Exact correspondence between `parabSheetG` and `boostFlatSheet1 (4 / r₀)` inside `boostParabOpen r₀ δ`. -/
theorem boostParabToCube_mem_sheetG_iff {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4)
    (hδ' : δ ≤ 1 / 4) (x : boostParabOpen r₀ δ) :
    x.1 ∈ Set.range parabSheetG ↔
      (boostParabToCube hr₀ hr₀' hδ' x).1 ∈ boostFlatSheet1 (4 / r₀) := by
  set R := boostParabRadius x.1
  have hR : 0 < R := x.2.1
  set s := x.1 2 / R
  have hxG : x.1 ∈ Set.range parabSheetG ↔ x.1 3 = 0 ∧ x.1 2 = 1 - x.1 1 ^ 2 := by
    constructor
    · rintro ⟨p, hp⟩
      have h3 : x.1 3 = 0 := by rw [← hp]; rfl
      have h1 : x.1 1 = p 1 := by rw [← hp]; rfl
      have h2 : x.1 2 = 1 - p 1 ^ 2 := by rw [← hp]; rfl
      exact ⟨h3, by rw [h2, h1]⟩
    · rintro ⟨h3, h2⟩
      refine ⟨WithLp.toLp 2 ![x.1 0, x.1 1], ?_⟩
      ext i; fin_cases i <;> simp [parabSheetG, h3, h2]
  rw [hxG]
  have h3_iff : x.1 3 / r₀ = 0 ↔ x.1 3 = 0 := div_eq_zero_iff.trans (or_iff_left hr₀.ne')
  have hv1_eq : (boostParabToCube hr₀ hr₀' hδ' x).1.2 1 = (2 / r₀) * (1 - R⁻¹) := by
    change (1 - R⁻¹) / (r₀ / 2) = (2 / r₀) * (1 - R⁻¹)
    field_simp [hr₀.ne']
  have hlam_pos : 0 < 4 / r₀ := div_pos (by norm_num) hr₀
  have hmul_max : max 0 (-(4 / r₀) * s) = (4 / r₀) * max 0 (-s) := by
    have : -(4 / r₀) * s = (4 / r₀) * (-s) := by ring
    rw [this, mul_max_of_nonneg 0 (-s) hlam_pos.le, mul_zero]
  have hmax2 : |s| - s = 2 * max 0 (-s) := by
    rcases le_or_gt 0 s with hs | hs
    · rw [abs_of_nonneg hs, max_eq_left (by linarith : -s ≤ 0)]; ring
    · rw [abs_of_neg hs, max_eq_right (by linarith : 0 ≤ -s)]; ring
  change (x.1 3 = 0 ∧ x.1 2 = 1 - x.1 1 ^ 2) ↔
    (x.1 3 / r₀ = 0 ∧ (boostParabToCube hr₀ hr₀' hδ' x).1.2 1 = max 0 (-(4 / r₀) * s))
  rw [h3_iff, hv1_eq, hmul_max]
  refine and_congr_right fun _ => ?_
  have hx1 : x.1 1 ^ 2 = R - |x.1 2| := by unfold R boostParabRadius; ring
  have h2eq : x.1 2 = R * s := (mul_div_cancel₀ (x.1 2) hR.ne').symm
  have habs2 : |x.1 2| = R * |s| := by rw [h2eq, abs_mul, abs_of_pos hR]
  constructor
  · intro hpar
    have hR_eq : R * (1 - |s| + s) = 1 := by
      have : R * s = 1 - (R - R * |s|) := by rw [← h2eq, ← habs2, ← hx1]; exact hpar
      linarith
    have hinv_eq : R⁻¹ = 1 - |s| + s := by
      have hmul := congrArg (fun t => R⁻¹ * t) hR_eq
      rw [← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul, mul_one] at hmul
      exact hmul.symm
    have h1sub : 1 - R⁻¹ = 2 * max 0 (-s) := by linarith
    rw [h1sub]; ring
  · intro hv1
    have h1sub : 1 - R⁻¹ = 2 * max 0 (-s) := by
      have hmul := congrArg (fun t => (r₀ / 2) * t) hv1
      dsimp only at hmul
      have hL : (r₀ / 2) * ((2 / r₀) * (1 - R⁻¹)) = 1 - R⁻¹ := by
        field_simp [hr₀.ne']
      have hR' : (r₀ / 2) * ((4 / r₀) * max 0 (-s)) = 2 * max 0 (-s) := by
        field_simp [hr₀.ne']; ring
      linarith
    have hinv_eq : R⁻¹ = 1 - |s| + s := by linarith
    have hR_eq : R * (1 - |s| + s) = 1 := by
      rw [← hinv_eq, mul_inv_cancel₀ hR.ne']
    have : R * s = 1 - (R - R * |s|) := by linarith
    rw [h2eq, hx1, habs2]; exact this

/-- Combined exact correspondence between `parabSheetF ∪ parabSheetG` and `boostFlatObstacle (4 / r₀)`. -/
theorem boostParabToCube_mem_sheets_iff {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ ≤ 1 / 4)
    (hδ' : δ ≤ 1 / 4) (x : boostParabOpen r₀ δ) :
    x.1 ∈ Set.range parabSheetF ∪ Set.range parabSheetG ↔
      (boostParabToCube hr₀ hr₀' hδ' x).1 ∈ boostFlatObstacle (4 / r₀) := by
  exact or_congr (boostParabToCube_mem_sheetF_iff hr₀ hr₀' hδ' x)
    (boostParabToCube_mem_sheetG_iff hr₀ hr₀' hδ' x)

/-- Manifold-level `P1ARelativeCollarExcision` constructor directly from A4-style smooth
parabolic collar charts `Φ k` matching `parabSheetF ∪ parabSheetG` around `parabLensBdry4D`. -/
def p1aRelativeCollarExcision_of_parabCollarCharts_Boost
    {M : Type} [MetricSpace M] {κ : Type}
    {r : M → HalfLine} {η_fill : ControlRadius} {A : Set M}
    (Φ : κ → Euc4 → M) (r₀ δ : κ → ℝ)
    (hr₀ : ∀ k, 0 < r₀ k) (hr₀' : ∀ k, r₀ k ≤ 1 / 4)
    (hδ : ∀ k, 0 < δ k) (hδ' : ∀ k, δ k ≤ 1 / 4)
    (hOpenEmb : ∀ k, Topology.IsOpenEmbedding (fun x : boostParabOpen (r₀ k) (δ k) => Φ k x.1))
    (U_lf : LocallyFinite (fun k => Φ k '' boostParabOpen (r₀ k) (δ k)))
    (U_pw : Pairwise (Disjoint on fun k => Φ k '' boostParabOpen (r₀ k) (δ k)))
    (small : ∀ k, HasControlDiameter r (chainControlRadius η_fill 3 (by omega))
      (Φ k '' boostParabOpen (r₀ k) (δ k)))
    (hA : ∀ k (x : Euc4), x ∈ boostParabOpen (r₀ k) (δ k) →
      (Φ k x ∈ A ↔ x ∈ Set.range parabSheetF ∪ Set.range parabSheetG)) :
    P1ARelativeCollarExcision (fun k => Φ k '' boostParabBox (r₀ k)) r η_fill A := by
  let U : κ → Set M := fun k => Φ k '' boostParabOpen (r₀ k) (δ k)
  have hRangeEq : ∀ k, Set.range (fun x : boostParabOpen (r₀ k) (δ k) => Φ k x.1) = U k := fun k => by
    ext y; constructor
    · rintro ⟨x, rfl⟩; exact ⟨x.1, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hU_open : ∀ k, IsOpen (U k) := fun k => by
    rw [← hRangeEq k]; exact (hOpenEmb k).isOpen_range
  let eΦ : ∀ k, boostParabOpen (r₀ k) (δ k) ≃ₜ U k := fun k =>
    (hOpenEmb k).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (hRangeEq k))
  have heΦ_val : ∀ k (x : boostParabOpen (r₀ k) (δ k)), (eΦ k x).1 = Φ k x.1 := fun _ _ => rfl
  let e : ∀ k, U k ≃ₜ a4CubeOpen (1 + δ k) := fun k =>
    (eΦ k).symm.trans (boostParabToCube (hr₀ k) (hr₀' k) (hδ' k))
  refine p1aRelativeCollarExcision_of_flatTransverseCharts_Boost U hU_open U_lf U_pw
    (fun k => Set.image_mono (boostParabBox_subset_open (hr₀ k) (hδ k))) small
    (fun k => 4 / r₀ k) (fun k => by
      rw [le_div_iff₀ (hr₀ k)]
      linarith [hr₀' k])
    δ hδ e ?_ ?_
  · intro k y
    set x := (eΦ k).symm y
    have hy : y.1 = Φ k x.1 := by
      have := congrArg Subtype.val ((eΦ k).apply_symm_apply y)
      rw [heΦ_val] at this
      exact this.symm
    have heq : e k y = boostParabToCube (hr₀ k) (hr₀' k) (hδ' k) x := rfl
    rw [heq, ← boostParabToCube_mem_box_iff (hr₀ k) (hr₀' k) (hδ' k) x]
    rw [hy]
    constructor
    · rintro ⟨x', hx'B, hEq⟩
      have hx'O : x' ∈ boostParabOpen (r₀ k) (δ k) := boostParabBox_subset_open (hr₀ k) (hδ k) hx'B
      have hsub : (⟨x', hx'O⟩ : boostParabOpen (r₀ k) (δ k)) = x := (hOpenEmb k).injective hEq
      exact (congrArg Subtype.val hsub) ▸ hx'B
    · intro hxB
      exact ⟨x.1, hxB, rfl⟩
  · intro k y
    set x := (eΦ k).symm y
    have hy : y.1 = Φ k x.1 := by
      have := congrArg Subtype.val ((eΦ k).apply_symm_apply y)
      rw [heΦ_val] at this
      exact this.symm
    have heq : e k y = boostParabToCube (hr₀ k) (hr₀' k) (hδ' k) x := rfl
    rw [heq, ← boostParabToCube_mem_sheets_iff (hr₀ k) (hr₀' k) (hδ' k) x, hy]
    exact hA k x.1 x.2

end ParabolaCollarHomeomorphism

section DiskSquareAndAnnulusCharts

/-- Radial homeomorphism `Euc 2 → Euc 2` mapping every closed Euclidean disc `{‖w‖ ≤ R}` onto
the closed `ℓ∞` square `{max |z 0| |z 1| ≤ R}`, fixing both coordinate axes pointwise. -/
def boostD2SquareFun (w : Euc 2) : Euc 2 :=
  if w = 0 then 0 else (‖w‖ / max |w 0| |w 1|) • w

/-- Inverse radial homeomorphism `Euc 2 → Euc 2` mapping squares back to discs. -/
def boostD2SquareInvFun (z : Euc 2) : Euc 2 :=
  if z = 0 then 0 else (max |z 0| |z 1| / ‖z‖) • z

private lemma boostD2_infNorm_pos {w : Euc 2} (hw : w ≠ 0) : 0 < max |w 0| |w 1| := by
  by_contra hle
  push Not at hle
  have h0 : w 0 = 0 := abs_nonpos_iff.mp ((le_max_left _ _).trans hle)
  have h1 : w 1 = 0 := abs_nonpos_iff.mp ((le_max_right _ _).trans hle)
  apply hw; ext i; fin_cases i <;> simp [h0, h1]

private lemma boostD2_infNorm_le_norm (w : Euc 2) : max |w 0| |w 1| ≤ ‖w‖ := by
  have hsq : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  refine max_le ?_ ?_
  · nlinarith [sq_abs (w 0), sq_nonneg (w 1), norm_nonneg w, abs_nonneg (w 0)]
  · nlinarith [sq_abs (w 1), sq_nonneg (w 0), norm_nonneg w, abs_nonneg (w 1)]

private lemma boostD2_norm_le_two_infNorm (w : Euc 2) : ‖w‖ ≤ 2 * max |w 0| |w 1| := by
  have hsq : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  have hm0 : |w 0| ≤ max |w 0| |w 1| := le_max_left _ _
  have hm1 : |w 1| ≤ max |w 0| |w 1| := le_max_right _ _
  have hle : w 0 ^ 2 + w 1 ^ 2 ≤ (2 * max |w 0| |w 1|) ^ 2 := by
    rw [← sq_abs (w 0), ← sq_abs (w 1)]
    nlinarith [abs_nonneg (w 0), abs_nonneg (w 1), le_max_left |w 0| |w 1|]
  nlinarith [norm_nonneg w, le_max_left |w 0| |w 1|, abs_nonneg (w 0)]

lemma boostD2SquareFun_infNorm (w : Euc 2) :
    max |(boostD2SquareFun w) 0| |(boostD2SquareFun w) 1| = ‖w‖ := by
  unfold boostD2SquareFun
  split_ifs with hw
  · subst hw; simp
  · have hm : 0 < max |w 0| |w 1| := boostD2_infNorm_pos hw
    have hc : 0 ≤ ‖w‖ / max |w 0| |w 1| := div_nonneg (norm_nonneg w) hm.le
    change max |(‖w‖ / max |w 0| |w 1|) * w 0| |(‖w‖ / max |w 0| |w 1|) * w 1| = ‖w‖
    rw [abs_mul, abs_mul, abs_of_nonneg hc, ← mul_max_of_nonneg _ _ hc]
    exact div_mul_cancel₀ ‖w‖ hm.ne'

lemma boostD2SquareInvFun_norm (z : Euc 2) :
    ‖boostD2SquareInvFun z‖ = max |z 0| |z 1| := by
  unfold boostD2SquareInvFun
  split_ifs with hz
  · subst hz; simp
  · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hm : 0 ≤ max |z 0| |z 1| := (abs_nonneg _).trans (le_max_left _ _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hm hn.le)]
    exact div_mul_cancel₀ _ hn.ne'

private lemma continuous_boostD2SquareFun : Continuous boostD2SquareFun := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / 2, by linarith, fun x hx => ?_⟩
    rw [dist_zero_right] at hx
    have h0 : boostD2SquareFun 0 = 0 := by simp [boostD2SquareFun]
    rw [h0, dist_zero_right]
    have hle : ‖boostD2SquareFun x‖ ≤ 2 * ‖x‖ := by
      calc ‖boostD2SquareFun x‖
          ≤ 2 * max |(boostD2SquareFun x) 0| |(boostD2SquareFun x) 1| :=
            boostD2_norm_le_two_infNorm _
        _ = 2 * ‖x‖ := by rw [boostD2SquareFun_infNorm]
    linarith
  · have hopen : IsOpen ({0}ᶜ : Set (Euc 2)) := isClosed_singleton.isOpen_compl
    have hcont : ContinuousOn (fun x : Euc 2 => (‖x‖ / max |x 0| |x 1|) • x) {0}ᶜ := by
      have hm : Continuous (fun x : Euc 2 => max |x 0| |x 1|) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs).max
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs)
      exact ((continuous_norm.continuousOn.div hm.continuousOn fun x hx =>
        (boostD2_infNorm_pos hx).ne').smul continuousOn_id)
    have hEq : boostD2SquareFun =ᶠ[𝓝 w] (fun x : Euc 2 => (‖x‖ / max |x 0| |x 1|) • x) := by
      filter_upwards [hopen.mem_nhds hw] with x hx
      have hne : x ≠ 0 := hx
      simp [boostD2SquareFun, hne]
    exact (hcont.continuousAt (hopen.mem_nhds hw)).congr hEq.symm

private lemma continuous_boostD2SquareInvFun : Continuous boostD2SquareInvFun := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun x hx => ?_⟩
    rw [dist_zero_right] at hx
    have h0 : boostD2SquareInvFun 0 = 0 := by simp [boostD2SquareInvFun]
    rw [h0, dist_zero_right, boostD2SquareInvFun_norm]
    exact lt_of_le_of_lt (boostD2_infNorm_le_norm x) hx
  · have hopen : IsOpen ({0}ᶜ : Set (Euc 2)) := isClosed_singleton.isOpen_compl
    have hcont : ContinuousOn (fun x : Euc 2 => (max |x 0| |x 1| / ‖x‖) • x) {0}ᶜ := by
      have hm : Continuous (fun x : Euc 2 => max |x 0| |x 1|) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs).max
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs)
      exact ((hm.continuousOn.div continuous_norm.continuousOn fun x hx =>
        (norm_pos_iff.mpr hx).ne').smul continuousOn_id)
    have hEq : boostD2SquareInvFun =ᶠ[𝓝 z] (fun x : Euc 2 => (max |x 0| |x 1| / ‖x‖) • x) := by
      filter_upwards [hopen.mem_nhds hz] with x hx
      have hne : x ≠ 0 := hx
      simp [boostD2SquareInvFun, hne]
    exact (hcont.continuousAt (hopen.mem_nhds hz)).congr hEq.symm

/-- Global axis-preserving homeomorphism `Euc 2 ≃ₜ Euc 2` turning Euclidean discs into `ℓ∞` squares. -/
def boostD2Square : Euc 2 ≃ₜ Euc 2 where
  toFun := boostD2SquareFun
  invFun := boostD2SquareInvFun
  left_inv w := by
    by_cases hw : w = 0
    · subst hw; simp [boostD2SquareFun, boostD2SquareInvFun]
    · have hm : 0 < max |w 0| |w 1| := boostD2_infNorm_pos hw
      have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hc : 0 < ‖w‖ / max |w 0| |w 1| := div_pos hn hm
      have hne : boostD2SquareFun w ≠ 0 := by
        intro h0
        have := boostD2SquareFun_infNorm w
        rw [h0] at this; simp at this; linarith
      unfold boostD2SquareInvFun
      rw [ite_eq_right hne, boostD2SquareFun_infNorm]
      have hnorm_sq : ‖boostD2SquareFun w‖ = (‖w‖ / max |w 0| |w 1|) * ‖w‖ := by
        unfold boostD2SquareFun; rw [ite_eq_right hw, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      rw [hnorm_sq]
      unfold boostD2SquareFun
      rw [ite_eq_right hw, smul_smul]
      have hprod : ‖w‖ / ((‖w‖ / max |w 0| |w 1|) * ‖w‖) * (‖w‖ / max |w 0| |w 1|) = 1 := by
        field_simp [hn.ne', hm.ne']
      rw [hprod, one_smul]
  right_inv z := by
    by_cases hz : z = 0
    · subst hz; simp [boostD2SquareFun, boostD2SquareInvFun]
    · have hm : 0 < max |z 0| |z 1| := boostD2_infNorm_pos hz
      have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hc : 0 < max |z 0| |z 1| / ‖z‖ := div_pos hm hn
      have hne : boostD2SquareInvFun z ≠ 0 := by
        intro h0
        have := boostD2SquareInvFun_norm z
        rw [h0, norm_zero] at this; linarith
      unfold boostD2SquareFun
      rw [ite_eq_right hne, boostD2SquareInvFun_norm]
      have hinf_inv : max |(boostD2SquareInvFun z) 0| |(boostD2SquareInvFun z) 1| =
          (max |z 0| |z 1| / ‖z‖) * max |z 0| |z 1| := by
        unfold boostD2SquareInvFun
        rw [ite_eq_right hz]
        change max |(max |z 0| |z 1| / ‖z‖) * z 0| |(max |z 0| |z 1| / ‖z‖) * z 1| = _
        rw [abs_mul, abs_mul, abs_of_pos hc, ← mul_max_of_nonneg _ _ hc.le]
      rw [hinf_inv]
      unfold boostD2SquareInvFun
      rw [ite_eq_right hz, smul_smul]
      have hprod : max |z 0| |z 1| / ((max |z 0| |z 1| / ‖z‖) * max |z 0| |z 1|) *
          (max |z 0| |z 1| / ‖z‖) = 1 := by
        field_simp [hn.ne', hm.ne']
      rw [hprod, one_smul]
  continuous_toFun := continuous_boostD2SquareFun
  continuous_invFun := continuous_boostD2SquareInvFun

lemma boostD2Square_coord_eq_zero_iff (w : Euc 2) (i : Fin 2) :
    (boostD2Square w) i = 0 ↔ w i = 0 := by
  change (boostD2SquareFun w) i = 0 ↔ w i = 0
  unfold boostD2SquareFun
  split_ifs with hw
  · subst hw; simp
  · have hc : 0 < ‖w‖ / max |w 0| |w 1| :=
      div_pos (norm_pos_iff.mpr hw) (boostD2_infNorm_pos hw)
    change (‖w‖ / max |w 0| |w 1|) * w i = 0 ↔ w i = 0
    exact mul_eq_zero.trans (or_iff_right hc.ne')

/-- Open annular collar domain in `handleToEuc4` coordinates around `outerCollarClosedHalf`. -/
def boostAnnulusOpen (δ : ℝ) : Set Euc4 :=
  {x : Euc4 | 1 / 2 - δ / 4 < ‖(euc4ToEuc2Prod x).1‖ ∧
    ‖(euc4ToEuc2Prod x).1‖ < 1 + δ / 4 ∧
    ‖(euc4ToEuc2Prod x).2‖ < 1 + δ}

/-- Closed solid torus `handleToEuc4 '' outerCollarClosedHalf = {1/2 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1}`. -/
def boostAnnulusBox : Set Euc4 :=
  {x : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod x).1‖ ∧
    ‖(euc4ToEuc2Prod x).1‖ ≤ 1 ∧
    ‖(euc4ToEuc2Prod x).2‖ ≤ 1}

lemma isOpen_boostAnnulusOpen (δ : ℝ) : IsOpen (boostAnnulusOpen δ) := by
  have hu : Continuous (fun x : Euc4 => ‖(euc4ToEuc2Prod x).1‖) :=
    continuous_norm.comp (continuous_fst.comp continuous_euc4ToEuc2Prod)
  have hv : Continuous (fun x : Euc4 => ‖(euc4ToEuc2Prod x).2‖) :=
    continuous_norm.comp (continuous_snd.comp continuous_euc4ToEuc2Prod)
  have hEq : boostAnnulusOpen δ =
      {x : Euc4 | 1 / 2 - δ / 4 < ‖(euc4ToEuc2Prod x).1‖} ∩
      ({x : Euc4 | ‖(euc4ToEuc2Prod x).1‖ < 1 + δ / 4} ∩
        {x : Euc4 | ‖(euc4ToEuc2Prod x).2‖ < 1 + δ}) := by
    ext x; simp only [boostAnnulusOpen, mem_inter_iff, mem_ofPred_eq]
  rw [hEq]
  exact (isOpen_lt continuous_const hu).inter
    ((isOpen_lt hu continuous_const).inter (isOpen_lt hv continuous_const))

lemma boostAnnulusBox_subset_open {δ : ℝ} (hδ : 0 < δ) :
    boostAnnulusBox ⊆ boostAnnulusOpen δ := by
  intro x ⟨h1, h2, h3⟩
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Forward homeomorphism `boostAnnulusOpen δ → a4CubeOpen (1 + δ)` (`0 < δ ≤ 1`). -/
def boostAnnulusToCubeFun {δ : ℝ} (hδ' : δ ≤ 1) (x : boostAnnulusOpen δ) :
    a4CubeOpen (1 + δ) := by
  let u := (euc4ToEuc2Prod x.1).1
  let v := (euc4ToEuc2Prod x.1).2
  have hu_pos : 0 < ‖u‖ := by linarith [x.2.1]
  let θ : BoundaryS1 := ⟨‖u‖⁻¹ • u, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos),
      inv_mul_cancel₀ hu_pos.ne']⟩
  let w := boostD2Square v
  let v₃ : Euc 3 := WithLp.toLp 2 ![w 0, 4 * (‖u‖ - 3 / 4), w 1]
  refine ⟨(θ, v₃), ?_⟩
  change a4CubeNorm v₃ < 1 + δ
  have hw_inf : max |w 0| |w 1| = ‖v‖ := boostD2SquareFun_infNorm v
  have hv0 : |v₃ 0| < 1 + δ := by
    change |w 0| < 1 + δ
    exact lt_of_le_of_lt ((le_max_left _ _).trans hw_inf.le) x.2.2.2
  have hv2 : |v₃ 2| < 1 + δ := by
    change |w 1| < 1 + δ
    exact lt_of_le_of_lt ((le_max_right _ _).trans hw_inf.le) x.2.2.2
  have hv1 : |v₃ 1| < 1 + δ := by
    change |4 * (‖u‖ - 3 / 4)| < 1 + δ
    rw [abs_lt]; constructor <;> linarith [x.2.1, x.2.2.1]
  exact max_lt (max_lt hv0 hv1) hv2

/-- Inverse homeomorphism `a4CubeOpen (1 + δ) → boostAnnulusOpen δ` (`0 < δ ≤ 1`). -/
def boostCubeToAnnulusFun {δ : ℝ} (hδ' : δ ≤ 1) (q : a4CubeOpen (1 + δ)) :
    boostAnnulusOpen δ := by
  have hv0 : |q.1.2 0| < 1 + δ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) q.2
  have hv1 : |q.1.2 1| < 1 + δ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) q.2
  have hv2 : |q.1.2 2| < 1 + δ := lt_of_le_of_lt (le_max_right _ _) q.2
  let ρ : ℝ := 3 / 4 + q.1.2 1 / 4
  have hρ_lo : 1 / 2 - δ / 4 < ρ := by show 1 / 2 - δ / 4 < 3 / 4 + q.1.2 1 / 4; linarith [(abs_lt.mp hv1).1]
  have hρ_hi : ρ < 1 + δ / 4 := by show 3 / 4 + q.1.2 1 / 4 < 1 + δ / 4; linarith [(abs_lt.mp hv1).2]
  have hρ_pos : 0 < ρ := by linarith
  let u : Euc 2 := ρ • q.1.1.1
  let z : Euc 2 := WithLp.toLp 2 ![q.1.2 0, q.1.2 2]
  let v : Euc 2 := boostD2Square.symm z
  refine ⟨euc2ProdToEuc4 (u, v), ?_, ?_, ?_⟩
  · rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hu : ‖u‖ = ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos, mem_sphere_zero_iff_norm.mp q.1.1.2, mul_one]
    rwa [hu]
  · rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hu : ‖u‖ = ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos, mem_sphere_zero_iff_norm.mp q.1.1.2, mul_one]
    rwa [hu]
  · rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    change ‖boostD2SquareInvFun z‖ < 1 + δ
    rw [boostD2SquareInvFun_norm]
    exact max_lt hv0 hv2

/-- Explicit homeomorphism `boostAnnulusOpen δ ≃ₜ a4CubeOpen (1 + δ)` (`0 < δ ≤ 1`),
sending `boostAnnulusBox` (`outerCollarClosedHalf`) onto `a4CubeBox 1`. -/
def boostAnnulusToCube {δ : ℝ} (hδ' : δ ≤ 1) :
    boostAnnulusOpen δ ≃ₜ a4CubeOpen (1 + δ) where
  toFun := boostAnnulusToCubeFun hδ'
  invFun := boostCubeToAnnulusFun hδ'
  left_inv x := by
    apply Subtype.ext
    set u := (euc4ToEuc2Prod x.1).1
    set v := (euc4ToEuc2Prod x.1).2
    have hu_pos : 0 < ‖u‖ := by linarith [x.2.1]
    unfold boostCubeToAnnulusFun boostAnnulusToCubeFun
    dsimp only
    have hρ : 3 / 4 + 4 * (‖u‖ - 3 / 4) / 4 = ‖u‖ := by ring
    have hu_eq : (3 / 4 + 4 * (‖u‖ - 3 / 4) / 4) • (‖u‖⁻¹ • u) = u := by
      rw [hρ, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
    have hz_eq : (WithLp.toLp 2 ![(boostD2Square v) 0, (boostD2Square v) 1] : Euc 2) =
        boostD2Square v := by
      ext i; fin_cases i <;> rfl
    change euc2ProdToEuc4
      ((3 / 4 + 4 * (‖u‖ - 3 / 4) / 4) • (‖u‖⁻¹ • u),
        boostD2Square.symm (WithLp.toLp 2 ![(boostD2Square v) 0, (boostD2Square v) 1])) = x.1
    rw [hu_eq, hz_eq, boostD2Square.symm_apply_apply]
    exact euc2ProdToEuc4_euc4ToEuc2Prod x.1
  right_inv q := by
    apply Subtype.ext
    have hv1 : |q.1.2 1| < 1 + δ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) q.2
    set ρ : ℝ := 3 / 4 + q.1.2 1 / 4
    have hρ_pos : 0 < ρ := by dsimp only [ρ]; linarith [(abs_lt.mp hv1).1]
    set z : Euc 2 := WithLp.toLp 2 ![q.1.2 0, q.1.2 2]
    unfold boostAnnulusToCubeFun boostCubeToAnnulusFun
    dsimp only
    have hnu : ‖ρ • q.1.1.1‖ = ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos, mem_sphere_zero_iff_norm.mp q.1.1.2, mul_one]
    ext1
    · apply Subtype.ext
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (ρ • q.1.1.1, boostD2Square.symm z))).1‖⁻¹ •
        (euc4ToEuc2Prod (euc2ProdToEuc4 (ρ • q.1.1.1, boostD2Square.symm z))).1 = q.1.1.1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hnu, smul_smul, inv_mul_cancel₀ hρ_pos.ne', one_smul]
    · ext i; fin_cases i
      · change (boostD2Square (euc4ToEuc2Prod (euc2ProdToEuc4 (ρ • q.1.1.1, boostD2Square.symm z))).2) 0 = q.1.2 0
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, boostD2Square.apply_symm_apply]; rfl
      · change 4 * (‖(euc4ToEuc2Prod (euc2ProdToEuc4 (ρ • q.1.1.1, boostD2Square.symm z))).1‖ - 3 / 4) = q.1.2 1
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, hnu]; dsimp only [ρ]; ring
      · change (boostD2Square (euc4ToEuc2Prod (euc2ProdToEuc4 (ρ • q.1.1.1, boostD2Square.symm z))).2) 1 = q.1.2 2
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, boostD2Square.apply_symm_apply]; rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hu : Continuous (fun x : boostAnnulusOpen δ => (euc4ToEuc2Prod x.1).1) :=
      continuous_fst.comp (continuous_euc4ToEuc2Prod.comp continuous_subtype_val)
    have hv : Continuous (fun x : boostAnnulusOpen δ => (euc4ToEuc2Prod x.1).2) :=
      continuous_snd.comp (continuous_euc4ToEuc2Prod.comp continuous_subtype_val)
    have hnu_ne : ∀ x : boostAnnulusOpen δ, ‖(euc4ToEuc2Prod x.1).1‖ ≠ 0 := fun x =>
      (by linarith [x.2.1] : 0 < ‖(euc4ToEuc2Prod x.1).1‖).ne'
    have hθ : Continuous (fun x : boostAnnulusOpen δ => (boostAnnulusToCubeFun hδ' x).1.1) :=
      Continuous.subtype_mk ((hu.norm.inv₀ hnu_ne).smul hu) _
    have hw : Continuous (fun x : boostAnnulusOpen δ => boostD2Square (euc4ToEuc2Prod x.1).2) :=
      boostD2Square.continuous.comp hv
    have hv3 : Continuous (fun x : boostAnnulusOpen δ => (boostAnnulusToCubeFun hδ' x).1.2) := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hw
      · exact continuous_const.mul (hu.norm.sub continuous_const)
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hw
    exact hθ.prodMk hv3
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hv (i : Fin 3) : Continuous (fun q : a4CubeOpen (1 + δ) => q.1.2 i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (continuous_snd.comp continuous_subtype_val)
    have hθ : Continuous (fun q : a4CubeOpen (1 + δ) => q.1.1.1) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have hu : Continuous (fun q : a4CubeOpen (1 + δ) => (3 / 4 + q.1.2 1 / 4) • q.1.1.1) :=
      (continuous_const.add ((hv 1).div_const 4)).smul hθ
    have hz : Continuous (fun q : a4CubeOpen (1 + δ) =>
        (WithLp.toLp 2 ![q.1.2 0, q.1.2 2] : Euc 2)) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact hv 0
      · exact hv 2
    exact continuous_euc2ProdToEuc4.comp (hu.prodMk (boostD2Square.symm.continuous.comp hz))

/-- Exact correspondence between `boostAnnulusBox` (`handleToEuc4 '' outerCollarClosedHalf`)
and `a4CubeBox 1`. -/
theorem boostAnnulusToCube_mem_box_iff {δ : ℝ} (hδ' : δ ≤ 1) (x : boostAnnulusOpen δ) :
    x.1 ∈ boostAnnulusBox ↔ (boostAnnulusToCube hδ' x).1 ∈ a4CubeBox 1 := by
  set u := (euc4ToEuc2Prod x.1).1
  set v := (euc4ToEuc2Prod x.1).2
  set w := boostD2Square v
  have hw_inf : max |w 0| |w 1| = ‖v‖ := boostD2SquareFun_infNorm v
  change (1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1) ↔
    a4CubeNorm (WithLp.toLp 2 ![w 0, 4 * (‖u‖ - 3 / 4), w 1]) ≤ 1
  rw [a4CubeNorm_le_iff]
  change (1 / 2 ≤ ‖u‖ ∧ ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1) ↔
    (|w 0| ≤ 1 ∧ |4 * (‖u‖ - 3 / 4)| ≤ 1 ∧ |w 1| ≤ 1)
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(le_max_left _ _).trans (hw_inf.le.trans h3),
      abs_le.mpr ⟨by linarith, by linarith⟩,
      (le_max_right _ _).trans (hw_inf.le.trans h3)⟩
  · rintro ⟨h0, h1, h2⟩
    have h1' := abs_le.mp h1
    exact ⟨by linarith, by linarith, hw_inf ▸ max_le h0 h2⟩

/-- Exact transverse Hopf-link obstacle in `handleToEuc4` annulus coordinates. -/
def boostAnnulusObstacle (lam : ℝ) : Set Euc4 :=
  {x : Euc4 | (euc4ToEuc2Prod x).2 0 = 0 ∧
      4 * (‖(euc4ToEuc2Prod x).1‖ - 3 / 4) =
        max 0 (lam * ((euc4ToEuc2Prod x).1 1 / ‖(euc4ToEuc2Prod x).1‖))} ∪
  {x : Euc4 | (euc4ToEuc2Prod x).2 1 = 0 ∧
      4 * (‖(euc4ToEuc2Prod x).1‖ - 3 / 4) =
        max 0 (-lam * ((euc4ToEuc2Prod x).1 1 / ‖(euc4ToEuc2Prod x).1‖))}

theorem boostAnnulusToCube_mem_obstacle_iff {δ lam : ℝ} (hδ' : δ ≤ 1) (x : boostAnnulusOpen δ) :
    x.1 ∈ boostAnnulusObstacle lam ↔
      (boostAnnulusToCube hδ' x).1 ∈ boostFlatObstacle lam := by
  set u := (euc4ToEuc2Prod x.1).1
  set v := (euc4ToEuc2Prod x.1).2
  have hs : (boostAnnulusToCube hδ' x).1.1.1 1 = u 1 / ‖u‖ := by
    change (‖u‖⁻¹ • u) 1 = u 1 / ‖u‖
    change ‖u‖⁻¹ * u 1 = u 1 / ‖u‖
    rw [div_eq_inv_mul]
  have h0 : (boostAnnulusToCube hδ' x).1.2 0 = 0 ↔ v 0 = 0 :=
    boostD2Square_coord_eq_zero_iff v 0
  have h2 : (boostAnnulusToCube hδ' x).1.2 2 = 0 ↔ v 1 = 0 :=
    boostD2Square_coord_eq_zero_iff v 1
  change (v 0 = 0 ∧ 4 * (‖u‖ - 3 / 4) = max 0 (lam * (u 1 / ‖u‖))) ∨
      (v 1 = 0 ∧ 4 * (‖u‖ - 3 / 4) = max 0 (-lam * (u 1 / ‖u‖))) ↔
    ((boostAnnulusToCube hδ' x).1.2 0 = 0 ∧
      4 * (‖u‖ - 3 / 4) = max 0 (lam * (boostAnnulusToCube hδ' x).1.1.1 1)) ∨
    ((boostAnnulusToCube hδ' x).1.2 2 = 0 ∧
      4 * (‖u‖ - 3 / 4) = max 0 (-lam * (boostAnnulusToCube hδ' x).1.1.1 1))
  rw [hs, h0, h2]

end DiskSquareAndAnnulusCharts

#print axioms a4ModelSheet0_separable_from_a4ModelSheet1
#print axioms p1aRelativeCollarExcision_of_flatTransverseCharts_Boost
#print axioms boostParabToCube_mem_sheets_iff
#print axioms p1aRelativeCollarExcision_of_parabCollarCharts_Boost
#print axioms boostAnnulusToCube_mem_box_iff
#print axioms boostAnnulusToCube_mem_obstacle_iff

end Poincare4DModern.Core

