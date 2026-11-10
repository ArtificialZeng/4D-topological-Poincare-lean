import TypeIIRamifiedNormalInverse
import TypeIIComponentDescendantCore

/-!
# CL-ACTUAL-TYPE-II-RAMIFIED-FIRST-NORMAL-INVERSE: assembly

`ramifiedFirstNormal_holds : originalRamifiedFirstNormalInverseTarget`.

1. **ONE parent call.** `componentDescendant_holds` is invoked ONCE, at the SAME eligibility. Its ENTIRE tuple is
   returned with the SAME `P`.
2. **The phase.** On the signed disk, `|phaseLift| ≤ phaseBudget / 30`, and `phaseBudget < 1` (`budget_lt_one`)
   gives `1 < α`. `α` is `1/32`-Lipschitz (`phaseLift_lip`, `dist_conjIf`, `dist_compW`), and `σ_b` is
   `1/128`-Lipschitz (slope `1/4`).
3. **Constant frames.** Since `α > 1`, `AI α = 0` and `AIII α = π`. So the parent's `c b` is the generic
   `normalMap (if b then π else 0) b (sign k) (σ b)`.
4. **The homeomorphism.** `normal_homeo` gives `N b`, its bi-Lipschitz bounds and the exact inverse identity.
5. **The angle lift.** `θ ≡ −σ` via `angle_secondInput`, with `|θ − θ₀| = |φ|/4` (`sigmaOf_shift`) and the
   `1/124` Lipschitz bound.
6. **The guard.** The parent's depth-one guard, rewritten by `toPair (P b ξ) = (θ, Z)`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIRamifiedFirstNormal

open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters)
open Poincare4D.ActualDepthDesign (stdPath stdPattern relStd ancestor)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead (tubeChart wtr wtr_pos lq AI AIII AI_of_ge frameInv frameMap)
open Poincare4D.ActualDesignOpenCharts (toPair angleH childPhase childA childC)
open Poincare4D.ActualTypeIIFirstHeight (sourceRead)
open Poincare4D.ActualTypeIIDescendantTrace (Desc par descPiece)
open Poincare4D.ActualTypeIIHatchMeridian (conjIf hatchMap hatchAngle parentSign diskUinv hatchParam)
open Poincare4D.ActualTypeIIRamifiedHatch (phaseLift phaseBudget hatchAlpha sigmaOf pi_gt_three'' budget_lt_one)
open Poincare4D.ActualTypeIIComponentDescendant (liftVertex compW)
open Poincare4D.ActualTypeIISecondPort (secondInputAngle angle_secondInput frameInv_if dist_conjIf dist_compW)

theorem hatchAlpha_gt (h : Bool) : 3 / 2 < hatchAlpha h := by
  have hπ := pi_gt_three''
  cases h <;> simp only [hatchAlpha, Bool.false_eq_true, ↓reduceIte] <;> linarith

theorem sigmaOf_sub (b : Bool) (x y : ℝ) : |sigmaOf b x - sigmaOf b y| = |x - y| / 4 := by
  cases b
  · simp only [sigmaOf, Bool.false_eq_true, ↓reduceIte]
    rw [show (x + 3 * Real.pi - 3 / 4) / 4 - (y + 3 * Real.pi - 3 / 4) / 4 = (x - y) / 4 by ring, abs_div]
    norm_num
  · simp only [sigmaOf, ↓reduceIte]
    rw [show (9 * Real.pi - 3 / 4 - x) / 4 - (9 * Real.pi - 3 / 4 - y) / 4 = -(x - y) / 4 by ring, abs_div,
      abs_neg]
    norm_num

theorem frame_const (b : Bool) {x : ℝ} (hx : 1 ≤ x) : (if b then AIII x else AI x) = if b then Real.pi else 0 := by
  cases b <;> simp [AIII, AI_of_ge hx]

/-- **The SAME descendant tuple with the whole-ball ramified first normal inverse** (frozen
`originalRamifiedFirstNormalInverseTarget`). -/
theorem ramifiedFirstNormal_holds : originalRamifiedFirstNormalInverseTarget := by
  intro T D w L h v₀ a k sign m v z G α σ ζ c hB0
  -- (1) the ONE accepted parent packet, at the SAME eligibility
  obtain ⟨P, hPf, hlift, hread, hdesc, hnest, hdepth⟩ :=
    Poincare4D.ActualTypeIIComponentDescendant.componentDescendant_holds T D w L h v₀ hB0
  have hB : phaseBudget k < 1 := budget_lt_one v₀ hB0
  -- (2) the phase on the signed disk
  have hdisk : ∀ (b : Bool) (ξ : B), ‖v b ξ‖ ≤ 33 / 128 ∧ |(v b ξ).im| ≤ 1 / 128 :=
    fun b ξ => signed_disk m b (mem_closedBall_zero_iff.1 ξ.2)
  have h4a : ∀ (b : Bool) (ξ : B), |phaseLift sign k (v b ξ)| ≤ phaseBudget k / 30 ∧ 1 < α b ξ := by
    intro b ξ
    have hv1 : ‖v b ξ‖ ≤ 17 / 64 := by linarith [(hdisk b ξ).1]
    have hs := phaseLift_small sign k hv1 (hdisk b ξ).2
    refine ⟨hs, ?_⟩
    have hφ := (abs_le.1 hs).2
    have hα := hatchAlpha_gt h
    show 1 < hatchAlpha h - phaseLift sign k (v b ξ)
    linarith
  have h4b : ∀ (b : Bool) (ξ ξ' : B), |α b ξ - α b ξ'| ≤ (1 / 32 : ℝ) * dist ξ ξ' := by
    intro b ξ ξ'
    have hv1 : ‖v b ξ‖ ≤ 17 / 64 := by linarith [(hdisk b ξ).1]
    have hv2 : ‖v b ξ'‖ ≤ 17 / 64 := by linarith [(hdisk b ξ').1]
    have hl := phaseLift_lip sign k hv1 hv2
    have hdv : ‖v b ξ - v b ξ'‖ = wtr * dist ξ ξ' := by
      rw [← dist_eq_norm]
      show dist (conjIf m (compW b ξ)) (conjIf m (compW b ξ')) = _
      rw [dist_conjIf, dist_compW, Subtype.dist_eq]
    have e : α b ξ - α b ξ' = -(phaseLift sign k (v b ξ) - phaseLift sign k (v b ξ')) := by
      show (hatchAlpha h - phaseLift sign k (v b ξ)) - (hatchAlpha h - phaseLift sign k (v b ξ')) = _
      ring
    rw [e, abs_neg]
    rw [hdv] at hl
    have hwd : 0 ≤ wtr * dist ξ ξ' := mul_nonneg wtr_pos.le dist_nonneg
    calc |phaseLift sign k (v b ξ) - phaseLift sign k (v b ξ')| ≤ 8 * phaseBudget k * (wtr * dist ξ ξ') := hl
      _ ≤ 8 * 1 * (wtr * dist ξ ξ') := mul_le_mul_of_nonneg_right (by linarith) hwd
      _ = (1 / 32 : ℝ) * dist ξ ξ' := by unfold wtr; ring
  have hσ : ∀ (b : Bool) (ξ ξ' : B), |σ b ξ - σ b ξ'| ≤ (1 / 128 : ℝ) * dist ξ ξ' := by
    intro b ξ ξ'
    rw [show σ b ξ - σ b ξ' = sigmaOf b (α b ξ) - sigmaOf b (α b ξ') from rfl, sigmaOf_sub]
    linarith [h4b b ξ ξ']
  -- (3) constant frames: the parent's normal coordinate is the generic varying-rotation map
  have hNc : ∀ (b : Bool) (ξ : B), normalMap (if b then Real.pi else 0) b (sign k) (σ b) ξ = c b ξ := by
    intro b ξ
    show conjIf (sign k) (((((angleH ((σ b ξ : ℝ) : Real.Angle)) ^ 2)⁻¹ : Circle) : ℂ) *
        frameInv (if b then Real.pi else 0) b ξ) =
      conjIf (sign k) (((((angleH ((σ b ξ : ℝ) : Real.Angle)) ^ 2)⁻¹ : Circle) : ℂ) * ζ b ξ)
    rw [show ζ b ξ = frameInv (if b then AIII (α b ξ) else AI (α b ξ)) b ξ from frameInv_if _ _ _,
      frame_const b (h4a b ξ).2.le]
  -- (4) the whole-ball homeomorphism for each first tag
  have hex := fun b : Bool => normal_homeo (if b then Real.pi else 0) b (sign k) (hσ b)
  choose N hN1 hN2 hN3 hN4 using hex
  have hNZ : ∀ (b : Bool) (Z : B), N b ((N b).symm Z) = Z := fun b Z => (N b).apply_symm_apply Z
  have hcN : ∀ (b : Bool) (ξ : B), ((N b ξ : B) : ℂ) = c b ξ := fun b ξ => (hN1 b ξ).trans (hNc b ξ)
  have hP2 : ∀ (b : Bool) (ξ : B), ((P b ξ).2 : ℂ) = c b ξ := fun b ξ => (hPf b ξ).2
  have hP1 : ∀ (b : Bool) (ξ : B), (P b ξ).1 = -((σ b ξ : ℝ) : Real.Angle) := fun b ξ => (hPf b ξ).1
  -- (5) the inverse identity, the angle lift and the read, at `ξ = (N b).symm Z`
  have h6 : ∀ (b : Bool) (Z : B),
      ((N b).symm Z : ℂ) = frameMap (if b then AIII (α b ((N b).symm Z)) else AI (α b ((N b).symm Z))) b
        ((((angleH ((σ b ((N b).symm Z) : ℝ) : Real.Angle)) ^ 2 : Circle) : ℂ) * conjIf (sign k) (Z : ℂ)) ∧
      ‖((N b).symm Z : ℂ)‖ = ‖(Z : ℂ)‖ ∧
      toPair (P b ((N b).symm Z)) =
        ((((secondInputAngle h b + sigmaOf b (hatchAlpha h) - σ b ((N b).symm Z)) : ℝ) : Real.Angle), (Z : ℂ)) ∧
      |secondInputAngle h b + sigmaOf b (hatchAlpha h) - σ b ((N b).symm Z) - secondInputAngle h b| ≤
        phaseBudget k / 120 ∧
      sourceRead T D w L (G b ((N b).symm Z)) = toPair (stdPath T (D + 1 + 1) v₀.val (P b ((N b).symm Z))) := by
    intro b Z
    have hα := (h4a b ((N b).symm Z)).2
    refine ⟨(hN4 b Z).trans ?_, ?_, ?_, ?_, hread b _⟩
    · show frameMap (if b then Real.pi else 0) b _ = _
      rw [frame_const b hα.le]
    · rw [← norm_normalMap (if b then Real.pi else 0) b (sign k) (σ b) ((N b).symm Z), ← hN1, hNZ]
    · show ((P b ((N b).symm Z)).1, ((P b ((N b).symm Z)).2 : ℂ)) = _
      refine Prod.ext ?_ ?_
      · show (P b ((N b).symm Z)).1 = _
        rw [hP1, Real.Angle.coe_sub, Real.Angle.coe_add, angle_secondInput, neg_add_cancel, zero_sub]
      · show ((P b ((N b).symm Z)).2 : ℂ) = (Z : ℂ)
        rw [hP2, ← hcN, hNZ]
    · rw [show secondInputAngle h b + sigmaOf b (hatchAlpha h) - σ b ((N b).symm Z) - secondInputAngle h b =
          sigmaOf b (hatchAlpha h) - sigmaOf b (hatchAlpha h - phaseLift sign k (v b ((N b).symm Z))) by
          show _ = sigmaOf b (hatchAlpha h) - σ b ((N b).symm Z); ring,
        sigmaOf_sub, show hatchAlpha h - (hatchAlpha h - phaseLift sign k (v b ((N b).symm Z))) =
          phaseLift sign k (v b ((N b).symm Z)) by ring]
      linarith [(h4a b ((N b).symm Z)).1]
  have h6b : ∀ (b : Bool) (Z Z' : B),
      |(secondInputAngle h b + sigmaOf b (hatchAlpha h) - σ b ((N b).symm Z)) -
        (secondInputAngle h b + sigmaOf b (hatchAlpha h) - σ b ((N b).symm Z'))| ≤ (1 / 124 : ℝ) * dist Z Z' := by
    intro b Z Z'
    rw [show (secondInputAngle h b + sigmaOf b (hatchAlpha h) - σ b ((N b).symm Z)) -
        (secondInputAngle h b + sigmaOf b (hatchAlpha h) - σ b ((N b).symm Z')) =
        σ b ((N b).symm Z') - σ b ((N b).symm Z) by ring]
    have h1 := hσ b ((N b).symm Z') ((N b).symm Z)
    have h2 := hN3 b Z Z'
    rw [dist_comm] at h1
    linarith
  refine ⟨P, hPf, hlift, hread, hdesc, hnest, hdepth, h4a, h4b, N, fun b ξ => ⟨hcN b ξ, (hcN b ξ).trans (hP2 b ξ).symm,
    by rw [hN1, norm_normalMap]⟩, hN2, hN3, h6, h6b, ?_⟩
  -- (6) the original second-port guard in the native normal coordinate
  intro u a' k' sign' ha' b Z ξ θ v' y'
  have hd := (hdepth u ha' b ξ).1
  have hp : toPair (P b ξ) = ((θ : Real.Angle), (Z : ℂ)) := (h6 b Z).2.2.1
  rw [hp] at hd
  exact hd

end Poincare4D.ActualTypeIIRamifiedFirstNormal
