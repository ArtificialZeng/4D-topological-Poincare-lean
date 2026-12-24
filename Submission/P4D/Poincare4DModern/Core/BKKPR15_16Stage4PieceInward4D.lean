import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PieceTorus4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4V3InwardCollar4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Selected

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- The explicit Stage4 base thinning fixes the *closed* inward annulus,
including its inner end and full normal disk. This is the pre-normalized
pointwise compatibility needed by V3, stronger than preserves. -/
theorem P1ABaseFamily_piece.closed_inward_match
    {Q : P1APreparedStage3Output_piece η_fill P} {k : Q.S.κ}
    {C : P1APunctureChoice_piece Q k} {δ : C.Sizes} {a : ℝ}
    (B : P1ABaseFamily_piece C δ a) (ρ : B.Thinning) (ha : a < 1/2)
    (p : outerCollarAnnulus) (hp : ‖(p.1.1:Euc 2)‖ ≤ 1/2) :
    (Q.S.outerCollar k).collarMap p = B.F ρ
      (euc2ProdToEuc4 ((2:ℝ) • p.1.1.1,p.1.2.1)) := by
  let q := preparedInnerHandle p hp
  have hq : (1/2:ℝ) ≤ ‖(q.1:Euc 2)‖ := by
    change (1/2:ℝ) ≤ ‖(2:ℝ) • (p.1.1:Euc 2)‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have hpmin : (1/4:ℝ) ≤ ‖(p.1.1:Euc 2)‖ := p.2
    linarith
  have ht : preparedThinMap ρ.1 a (handleToEuc4 q) = handleToEuc4 q := by
    have hscale : (1+2*a)/2 ≤
      ‖(euc4ToEuc2Prod (affDisc4D 0 2 (handleToEuc4 q))).1‖ := by
      simp only [affDisc4D,handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4,
        zero_add,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      linarith
    unfold preparedThinMap
    simp only [Function.comp_apply]
    rw [thinNormalMap4D_eq_id_of_ge (by linarith : 2*a < 1) hscale,
      affDisc4D_leftInv 0 (by norm_num : (2:ℝ) ≠ 0)]
  change (Q.S.outerCollar k).collarMap p =
    (Q.S.whitney k).extMap (preparedThinMap ρ.1 a (handleToEuc4 q))
  rw [ht,(Q.S.whitney k).extMap_eq]
  exact Q.inner_match k p hp

/-- Apply the exact inverse-normalization collar theorem to the actual
selected root and its final height-two grope, with the stage-two
attachments playing no role in the normalization. -/
theorem P1ATorusChartPieces_piece.exists_final_inwardMatch
    {Q : P1APreparedStage3Output_piece η_fill P} {k : Q.S.κ}
    {C : P1APunctureChoice_piece Q k} {δ : C.Sizes} {a : ℝ}
    (B : P1ABaseFamily_piece C δ a) (ρ : B.Thinning) (ha : a < 1/2)
    (t : P1ATorusChartPieces_piece C δ (B.F ρ))
    (A : Stage2BasisAttachments (P1ATorusChartPieces_piece.tubing B ρ t).stage) :
    let G := A.grope.toSmoothModelHeight2Grope4D A.finiteTopCapDoublePoints
    ∃ e : Euc2 ≃ₜ Euc2,
      ContDiff ℝ ∞ (e : Euc2 → Euc2) ∧
      ContDiff ℝ ∞ (e.symm : Euc2 → Euc2) ∧
      e '' ClosedD2 = ClosedD2 ∧
      (∀ z ∈ BoundaryS1, e z = z) ∧
      (∀ (p : outerCollarAnnulus), ‖(p.1.1:Euc 2)‖ ≤ 1/2 →
        (Q.toOG.outerCollar k).collarMap p = G.stage1.baseMap
          (euc2ProdToEuc4 (e ((2:ℝ) • p.1.1.1),p.1.2.1))) ∧
      (∀ (p : outerCollarAnnulus), ‖(p.1.1:Euc 2)‖ ≤ 1/2 →
        ∀ j : Fin G.stage1.toThickened.genus,
          punctureRadius G.stage1.toThickened.genus <
            ‖e ((2:ℝ) • p.1.1.1) - punctureCenter G.stage1.toThickened.genus j‖) :=
  (P1ATorusChartPieces_piece.tubing B ρ t).exists_diskReparam_inwardMatch
    (Q.toOG.outerCollar k) (C.size_half δ) (B.closed_inward_match ρ ha)

end Selected

#print axioms Stage1PuncturedTubing.exists_diskReparam_inwardMatch
#print axioms P1ABaseFamily_piece.closed_inward_match
#print axioms P1ATorusChartPieces_piece.exists_final_inwardMatch

end Poincare4DModern.Core
