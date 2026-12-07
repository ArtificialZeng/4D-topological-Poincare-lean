import Poincare4DModern.Final.Attack_Swarm_P1A_Torus_Sheets

/-! Explicit inflated normal-fiber collision used in the Decision 4
truth attack. The obstruction applies to any prepared Stage 3 certificate
realizing these two parametrizations at distinct Whitney labels. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Final

open Set Metric Topology Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

/-- Band-inflated Whitney handle, retaining the original core and the
original framing on the inner region and on the outer collar. -/
def swarmInflatedWhitney0 (p : StandardHandle) : Euc4 :=
  euc2ProdToEuc4 (p.1.1, bandInflate ‖p.1.1‖ • p.2.1)

/-- The orientation-preserving swapped and translated copy. -/
def swarmInflatedWhitney1 (p : StandardHandle) : Euc4 :=
  swapShiftFun (swarmInflatedWhitney0 p)

/-- Global smooth inflation/deflation, not just an injective map on the
closed handle. Its derivative is invertible even in the inflated band. -/
def swarmInflationDiffeo : SmoothEucDiffeo 4 where
  toEquiv := {
    toFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
      bandInflate ‖(euc4ToEuc2Prod z).1‖ • (euc4ToEuc2Prod z).2)
    invFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
      (bandInflate ‖(euc4ToEuc2Prod z).1‖)⁻¹ • (euc4ToEuc2Prod z).2)
    left_inv := by
      intro z
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul,
        inv_mul_cancel₀ (ne_of_gt (bandInflate_pos _)), one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z
    right_inv := by
      intro z
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul,
        mul_inv_cancel₀ (ne_of_gt (bandInflate_pos _)), one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z
  }
  contDiff_toFun := by
    change ContDiff ℝ ∞ (fun z : Euc4 => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
      bandInflate ‖(euc4ToEuc2Prod z).1‖ • (euc4ToEuc2Prod z).2))
    have h1 := contDiff_fst.comp contDiff_euc4ToEuc2Prod
    have h2 := contDiff_snd.comp contDiff_euc4ToEuc2Prod
    exact contDiff_euc2ProdToEuc4.comp (h1.prodMk ((contDiff_bandInflate_norm.comp h1).smul h2))
  contDiff_invFun := by
    change ContDiff ℝ ∞ (fun z : Euc4 => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,
      (bandInflate ‖(euc4ToEuc2Prod z).1‖)⁻¹ • (euc4ToEuc2Prod z).2))
    have h1 := contDiff_fst.comp contDiff_euc4ToEuc2Prod
    have h2 := contDiff_snd.comp contDiff_euc4ToEuc2Prod
    exact contDiff_euc2ProdToEuc4.comp (h1.prodMk
      (((contDiff_bandInflate_norm.comp h1).inv (fun z => ne_of_gt (bandInflate_pos _))).smul h2))

theorem swarmInflationDiffeo_regular (z : Euc4) :
    Bijective (fderiv ℝ (swarmInflationDiffeo.toEquiv : Euc4 → Euc4) z) :=
  swarmInflationDiffeo.bijective_fderiv z

theorem swarmInflationDiffeo_handle (p : StandardHandle) :
    swarmInflationDiffeo.toEquiv (handleToEuc4 p) = swarmInflatedWhitney0 p := by
  change euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 p)).1,
    bandInflate ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ • (euc4ToEuc2Prod (handleToEuc4 p)).2) = _
  simp [handleToEuc4, swarmInflatedWhitney0, euc4ToEuc2Prod_euc2ProdToEuc4]


theorem swarmInflatedWhitney0_injective : Injective swarmInflatedWhitney0 := by
  intro p q h
  have h' := congrArg euc4ToEuc2Prod h
  simp only [swarmInflatedWhitney0, euc4ToEuc2Prod_euc2ProdToEuc4] at h'
  have h1 := congrArg Prod.fst h'
  have h2 := congrArg Prod.snd h'
  change p.1.1 = q.1.1 at h1
  change bandInflate ‖p.1.1‖ • p.2.1 = bandInflate ‖q.1.1‖ • q.2.1 at h2
  rw [h1] at h2
  exact Prod.ext (Subtype.ext h1) (Subtype.ext
    (smul_right_injective Euc2 (ne_of_gt (bandInflate_pos ‖q.1.1‖)) h2))

theorem swarmInflatedWhitney1_injective : Injective swarmInflatedWhitney1 := by
  exact swapShiftEuc4.injective.comp swarmInflatedWhitney0_injective

theorem swarmInflatedWhitney0_unchanged (p : StandardHandle)
    (h : ‖p.1.1‖ ≤ 39 / 100 ∨ 41 / 100 ≤ ‖p.1.1‖) :
    swarmInflatedWhitney0 p = handleToEuc4 p := by
  have heq : bandInflate ‖p.1.1‖ = 1 :=
    h.elim bandInflate_eq_one_of_le bandInflate_eq_one_of_ge
  simp [swarmInflatedWhitney0, handleToEuc4, heq]

/-- Every normal fiber on either specified retained circle meets every
normal fiber on the other. The collision is in the interior of both
normal disks; it does not rely on equality of the two core surfaces. -/
theorem swarm_inflated_whitney_circle_collision
    (u w : ClosedD2) (hu : ‖u.1‖ = 2 / 5) (hw : ‖w.1‖ = 2 / 5) :
    ∃ v z : ClosedD2, ‖v.1‖ < 1 ∧ ‖z.1‖ < 1 ∧
      swarmInflatedWhitney0 (u,v) = swarmInflatedWhitney1 (w,z) := by
  have hshift : ‖swapShiftVec‖ = 40 := by
    have hs := norm_sq_euc2_swarm swapShiftVec
    norm_num [swapShiftVec] at hs
    change ‖swapShiftVec‖ ^ 2 = 1600 at hs
    nlinarith [norm_nonneg swapShiftVec]
  let v' : Euc2 := (101:ℝ)⁻¹ • (w.1 + swapShiftVec)
  let z' : Euc2 := (101:ℝ)⁻¹ • (u.1 - swapShiftVec)
  have hv : ‖v'‖ < 1 := by
    dsimp only [v']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (101:ℝ)⁻¹)]
    have h := norm_add_le w.1 swapShiftVec
    rw [hw, hshift] at h
    linarith
  have hz : ‖z'‖ < 1 := by
    dsimp only [z']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (101:ℝ)⁻¹)]
    have h := norm_sub_le u.1 swapShiftVec
    rw [hu, hshift] at h
    linarith
  refine ⟨⟨v', mem_closedBall_zero_iff.mpr hv.le⟩,
    ⟨z', mem_closedBall_zero_iff.mpr hz.le⟩, hv,hz,?_⟩
  unfold swarmInflatedWhitney1 swarmInflatedWhitney0
  rw [swapShiftFun_eq_prod, euc4ToEuc2Prod_euc2ProdToEuc4]
  simp only [hu, hw, bandInflate_two_fifths, v', z', smul_smul]
  norm_num

section Prepared
variable {r : Euc4 → HalfLine} {K : Set Euc4} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- Conditional reduction to the existing explicit coordinate model:
the only remaining input is an actual prepared certificate with the two
specified band framings. -/
theorem not_p1aStage4TorusAttachments_piece_of_inflated_whitney_pair
    (Q : P1APreparedStage3Output_piece η_fill P)
    (hCross : Q.CrossGeneric) (hAway : Q.BadCentral)
    (k₀ k₁ : Q.S.κ) (hne : k₀ ≠ k₁)
    (hb₀ : Q.bandStart k₀ ≤ 1/4) (hb₁ : Q.bandStart k₁ ≤ 1/4)
    (h₀ : ∀ p : StandardHandle, ‖p.1.1‖ = 2/5 →
      (Q.S.whitney k₀).framing p = swarmInflatedWhitney0 p)
    (h₁ : ∀ p : StandardHandle, ‖p.1.1‖ = 2/5 →
      (Q.S.whitney k₁).framing p = swarmInflatedWhitney1 p) :
    ¬ P1AStage4TorusAttachments_piece := by
  apply not_p1aStage4TorusAttachments_piece_of_colliding_circle_fibers
    Q hCross hAway k₀ k₁ hne hb₀ hb₁
  intro u v hu hv
  obtain ⟨a,b,_,_,heq⟩ := swarm_inflated_whitney_circle_collision u v hu hv
  exact ⟨a,b,(h₀ (u,a) hu).trans (heq.trans (h₁ (v,b) hv).symm)⟩

end Prepared

#print axioms swarmInflationDiffeo_regular
#print axioms swarmInflationDiffeo_handle
#print axioms swarmInflatedWhitney0_injective
#print axioms swarmInflatedWhitney1_injective
#print axioms swarmInflatedWhitney0_unchanged
#print axioms swarm_inflated_whitney_circle_collision
#print axioms not_p1aStage4TorusAttachments_piece_of_inflated_whitney_pair
end Poincare4DModern.Final
