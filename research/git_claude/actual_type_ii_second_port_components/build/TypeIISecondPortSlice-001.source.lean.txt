import TypeIISecondPortFirst

/-!
# CL-ACTUAL-TYPE-II-SECOND-PORT-COMPONENTS: the whole second slice

The input is an abstract second guard: the incoming real angle `θ₀`, the conjugation `m′`, and the affine normal data
`A′ + c′ • ·`. It also takes the lifted phase `φ` with `angleH φ = Φ`, and the angular range of `θ₀ − φ v` on
`‖v‖ ≤ 17/64`.

* **The guard angle.** `angleH.symm ((Φ v)⁻¹ · angleH θ₀) = θ₀ − φ v`.
* **Hooks are excluded first.** A guard point `y ∈ tubeChart '' stageT` has `‖C_{m′} v‖ ≤ 17/64` by the actual bound
  `norm_tubeChart_le_seventeen_sixtyfourths`. Only then does the range hypothesis put `θ₀ − φ v` in `slice_generic`'s
  range.
* **The slice is the two straight arcs.** At that angle, `slice_generic` leaves only arcs I and III (`arc_at`). So
  `C_{m′} v = compW c η` with `‖η‖ ≤ 2`, and the normal coordinate is `Z = A′ + c′ • C_{m′} (compW c η)`.
* **Converse.** Every `η` with `‖η‖ ≤ 2` reconstructs the guard as `tubeChart (σ₂, ζ₂)`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIISecondPort

open Set Metric Topology
open Poincare4D.BingShrinking.Whitehead (tubeChart stageT wtr lq AI AIII frameMap frameInv norm_frameMap
  norm_frameInv frameMap_frameInv slice_generic norm_tubeChart_le_seventeen_sixtyfourths)
open Poincare4D.ActualDesignOpenCharts (angleH)
open Poincare4D.ActualTypeIIHatchMeridian (conjIf conjIf_conjIf norm_conjIf)
open Poincare4D.ActualTypeIIRamifiedHatch (sigmaOf arc_at norm_W pi_gt_three'')
open Poincare4D.ActualTypeIIComponentDescendant (compW)

/-- The guard angle at a real incoming angle `θ₀`, for an abstract lifted phase. -/
theorem guard_angle_real (θ₀ : ℝ) (Φ : ℂ → Circle) (φ : ℂ → ℝ) {v : ℂ}
    (hlift : angleH ((φ v : ℝ) : Real.Angle) = Φ v) :
    angleH.symm ((Φ v)⁻¹ * angleH ((θ₀ : ℝ) : Real.Angle)) = ((θ₀ - φ v : ℝ) : Real.Angle) := by
  rw [← hlift]
  apply angleH.injective
  rw [Homeomorph.apply_symm_apply, Poincare4D.ActualDesignOpenCharts.angleH_apply,
    Poincare4D.ActualDesignOpenCharts.angleH_apply, Poincare4D.ActualDesignOpenCharts.angleH_apply,
    Real.Angle.coe_sub, sub_eq_neg_add, Real.Angle.toCircle_add, Real.Angle.toCircle_neg]

/-- **The pointwise reconstruction** of a second-component point. -/
theorem second_point (θ₀ : ℝ) (m' : Bool) (A' : ℂ) (c' : ℝ) (hc0 : c' ≠ 0) (Φ : ℂ → Circle) (φ : ℂ → ℝ)
    (hsrc : ∀ v : ℂ, ‖v‖ ≤ 33 / 128 → ‖A' + c' • v‖ ≤ 2)
    (hlift : ∀ v : ℂ, ‖v‖ ≤ 2 → angleH ((φ v : ℝ) : Real.Angle) = Φ v)
    (hrange : ∀ v : ℂ, ‖v‖ ≤ 17 / 64 → 3 / 8 + 1 / 128 ≤ θ₀ - φ v ∧ 15 / 128 + 33 / 4096 < θ₀ - φ v ∧
      θ₀ - φ v < 2 * Real.pi - 15 / 128 - 33 / 4096)
    (c : Bool) (η : ℂ) (hη : ‖η‖ ≤ 2) :
    let V := conjIf m' (compW c η)
    let α : ℝ := θ₀ - φ V
    let ζ : ℂ := frameInv (if c then AIII α else AI α) c η
    ‖V‖ ≤ 33 / 128 ∧ ‖A' + c' • V‖ ≤ 2 ∧ ‖ζ‖ ≤ 2 ∧
    tubeChart (((sigmaOf c α : ℝ) : Real.Angle), ζ) = ((α : Real.Angle), conjIf m' V) ∧
    ((angleH.symm ((Φ (c'⁻¹ • ((A' + c' • V) - A')))⁻¹ * angleH ((θ₀ : ℝ) : Real.Angle)),
      conjIf m' (c'⁻¹ • ((A' + c' • V) - A'))) : Real.Angle × ℂ) =
      tubeChart (((sigmaOf c α : ℝ) : Real.Angle), ζ) := by
  intro V α ζ
  have hV : ‖V‖ ≤ 33 / 128 := by rw [norm_conjIf]; exact norm_W c hη
  have hζ : ‖ζ‖ ≤ 2 := by rw [norm_frameInv]; exact hη
  obtain ⟨hα1, -, hα3⟩ := hrange V (by linarith)
  have hπ := pi_gt_three''
  have harc : tubeChart (((sigmaOf c α : ℝ) : Real.Angle), ζ) = ((α : Real.Angle), conjIf m' V) := by
    rw [arc_at c hα1 (by linarith), conjIf_conjIf,
      show frameMap (if c then AIII α else AI α) c ζ = η from frameMap_frameInv _ _ _]
    rfl
  have hback : c'⁻¹ • ((A' + c' • V) - A') = V := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  refine ⟨hV, hsrc V hV, hζ, harc, ?_⟩
  rw [harc, hback, guard_angle_real θ₀ Φ φ (hlift V (by linarith))]

/-- **The whole second slice.** Every guard point has normal coordinate `A′ + c′ • C_{m′} (compW c η)`, `‖η‖ ≤ 2`. -/
theorem second_forward (θ₀ : ℝ) (m' : Bool) (A' : ℂ) (c' : ℝ) (hc0 : c' ≠ 0) (Φ : ℂ → Circle) (φ : ℂ → ℝ)
    (hlift : ∀ v : ℂ, ‖v‖ ≤ 2 → angleH ((φ v : ℝ) : Real.Angle) = Φ v)
    (hrange : ∀ v : ℂ, ‖v‖ ≤ 17 / 64 → 3 / 8 + 1 / 128 ≤ θ₀ - φ v ∧ 15 / 128 + 33 / 4096 < θ₀ - φ v ∧
      θ₀ - φ v < 2 * Real.pi - 15 / 128 - 33 / 4096)
    (Z : ℂ)
    (hy : ((angleH.symm ((Φ (c'⁻¹ • (Z - A')))⁻¹ * angleH ((θ₀ : ℝ) : Real.Angle)),
      conjIf m' (c'⁻¹ • (Z - A'))) : Real.Angle × ℂ) ∈ tubeChart '' stageT) :
    ∃ (c : Bool) (η : ℂ), ‖η‖ ≤ 2 ∧ Z = A' + c' • conjIf m' (compW c η) := by
  obtain ⟨x, hx, hxy⟩ := hy
  set v := c'⁻¹ • (Z - A') with hv
  -- hooks are excluded by the ACTUAL guard bound first
  have hnorm : ‖v‖ ≤ 17 / 64 := by
    have h2 := congrArg Prod.snd hxy
    simp only at h2
    rw [← norm_conjIf m', ← h2]
    obtain ⟨x1, x2⟩ := x
    exact norm_tubeChart_le_seventeen_sixtyfourths (mem_closedBall_zero_iff.1 hx.2)
  obtain ⟨hα1, hα2, hα3⟩ := hrange v hnorm
  have hang : (tubeChart x).1 = ((θ₀ - φ v : ℝ) : Real.Angle) := by
    rw [hxy]
    exact guard_angle_real θ₀ Φ φ (hlift v (by linarith))
  have hsl := (show tubeChart x ∈ tubeChart '' stageT ∩ {y | y.1 = ((θ₀ - φ v : ℝ) : Real.Angle)} from
    ⟨⟨x, hx, rfl⟩, hang⟩)
  rw [slice_generic hα2 hα3] at hsl
  have hπ := pi_gt_three''
  have hα4 : θ₀ - φ v < 2 * Real.pi := by linarith
  have hZ : Z = A' + c' • v := by
    rw [hv, smul_smul, mul_inv_cancel₀ hc0, one_smul, add_sub_cancel]
  rcases hsl with ⟨⟨σ', ζ⟩, ⟨hσ', hζ⟩, he⟩ | ⟨⟨σ', ζ⟩, ⟨hσ', hζ⟩, he⟩
  · have e : σ' = ((sigmaOf false (θ₀ - φ v) : ℝ) : Real.Angle) := hσ'
    subst e
    rw [arc_at false hα1 hα4, hxy] at he
    have h2 := congrArg Prod.snd he
    simp only [Bool.false_eq_true, ↓reduceIte] at h2
    refine ⟨false, frameMap (AI (θ₀ - φ v)) false ζ, by
      rw [norm_frameMap]; exact mem_closedBall_zero_iff.1 hζ, ?_⟩
    show Z = A' + c' • conjIf m' (lq + (wtr : ℂ) * frameMap (AI (θ₀ - φ v)) false ζ)
    rw [h2, conjIf_conjIf]
    exact hZ
  · have e : σ' = ((sigmaOf true (θ₀ - φ v) : ℝ) : Real.Angle) := hσ'
    subst e
    rw [arc_at true hα1 hα4, hxy] at he
    have h2 := congrArg Prod.snd he
    simp only [↓reduceIte] at h2
    refine ⟨true, frameMap (AIII (θ₀ - φ v)) true ζ, by
      rw [norm_frameMap]; exact mem_closedBall_zero_iff.1 hζ, ?_⟩
    show Z = A' + c' • conjIf m' (-lq + (wtr : ℂ) * frameMap (AIII (θ₀ - φ v)) true ζ)
    rw [h2, conjIf_conjIf]
    exact hZ

end Poincare4D.ActualTypeIISecondPort
