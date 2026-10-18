import Poincare4D.Freedman.Casson.FiniteCancellation.ActualFiniteMarkedPair
import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorRadiusChange

/-! Actual marked-pair recognition for every positive protected generator
radius. Radius comparison fixes the entire original outer solid torus before
the accepted original-radius finite marked-pair theorem is consumed. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.CassonDesignRealization.ArbitraryFinite
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CoreFramedTubeBridge ReferenceCancellation

private def shrink (b : Bool) {ρ δ : ℝ} (hρ : 0 < ρ) (hρδ : ρ ≤ δ)
    (hδR : δ < ExplicitProtectedTube.radius b) :
    SingleKinkCancellation.RestrictedFilled b
      (hδR.trans (ExplicitProtectedTube.radius_lt b)).le ≃ₜ
    SingleKinkCancellation.RestrictedFilled b
      ((hρδ.trans_lt hδR).trans (ExplicitProtectedTube.radius_lt b)).le :=
  GeneratorRadiusChange.filledHomeomorph b hρ hρδ
    (show δ < (δ + ExplicitProtectedTube.radius b) / 2 by linarith)
    (show (δ + ExplicitProtectedTube.radius b) / 2 < ExplicitProtectedTube.radius b by linarith)

private theorem shrink_outer (b : Bool) {ρ δ : ℝ} (hρ : 0 < ρ) (hρδ : ρ ≤ δ)
    (hδR : δ < ExplicitProtectedTube.radius b) (a : OuterTorus) :
    shrink b hρ hρδ hδR
      (adjunctionLower (i := attachingInclusion δ)
        (SingleKinkCancellation.restrictedTube b
          (hδR.trans (ExplicitProtectedTube.radius_lt b)).le) (outerMark b a)) =
    adjunctionLower (i := attachingInclusion ρ)
      (SingleKinkCancellation.restrictedTube b
        ((hρδ.trans_lt hδR).trans (ExplicitProtectedTube.radius_lt b)).le) (outerMark b a) :=
  GeneratorRadiusChange.filledHomeomorph_outerMark b hρ hρδ
    (show δ < (δ + ExplicitProtectedTube.radius b) / 2 by linarith)
    (show (δ + ExplicitProtectedTube.radius b) / 2 < ExplicitProtectedTube.radius b by linarith) a

private def radiusChange (b : Bool) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hR : r < ExplicitProtectedTube.radius b) (hS : s < ExplicitProtectedTube.radius b) :
    SingleKinkCancellation.RestrictedFilled b
      (hR.trans (ExplicitProtectedTube.radius_lt b)).le ≃ₜ
    SingleKinkCancellation.RestrictedFilled b
      (hS.trans (ExplicitProtectedTube.radius_lt b)).le := by
  classical
  exact if h : r ≤ s then (shrink b hr h hS).symm else shrink b hs (le_of_not_ge h) hR

private theorem radiusChange_outer (b : Bool) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hR : r < ExplicitProtectedTube.radius b) (hS : s < ExplicitProtectedTube.radius b)
    (a : OuterTorus) :
    radiusChange b hr hs hR hS
      (adjunctionLower (i := attachingInclusion r)
        (SingleKinkCancellation.restrictedTube b
          (hR.trans (ExplicitProtectedTube.radius_lt b)).le) (outerMark b a)) =
    adjunctionLower (i := attachingInclusion s)
      (SingleKinkCancellation.restrictedTube b
        (hS.trans (ExplicitProtectedTube.radius_lt b)).le) (outerMark b a) := by
  classical
  unfold radiusChange
  split_ifs with h
  · apply (shrink b hr h hS).injective
    rw [Homeomorph.apply_symm_apply, shrink_outer]
  · exact shrink_outer b hs (le_of_not_ge h) hR a

/-- Recognition of the same literal restricted single-kink filling at any
positive protected radius, with the original-radius compact-handle target. -/
def arbitraryRadiusMarkedPair (b : Bool) {r : ℝ} (hr : 0 < r)
    (hR : r < ExplicitProtectedTube.radius b) :
    SingleKinkCancellation.RestrictedFilled b
      (hR.trans (ExplicitProtectedTube.radius_lt b)).le ≃ₜ
      CassonFiniteStandardPair.OriginalCompactHandle :=
  ((radiusChange b hr (FiniteSingleCancellation.tubeRadius_pos (fun _ => b)) hR
    (ExplicitFiniteGeneratorTubes.radius_lt (fun _ => b) 0)).trans
      (FiniteSingleCancellation.filledToSingle (fun _ => b)).symm).trans
    (CassonFiniteStandardPair.exists_actual_finite_marked_pair (fun _ => b)).choose

/-- Every parameter of the complete original corrected outer solid torus
is sent to its identical compact-handle parameter, including the normal rim. -/
theorem arbitraryRadiusMarkedPair_outer (b : Bool) {r : ℝ} (hr : 0 < r)
    (hR : r < ExplicitProtectedTube.radius b) (p : FiniteKinkPorts.OuterTorus 1) :
    arbitraryRadiusMarkedPair b hr hR
      (adjunctionLower (i := attachingInclusion r)
        (SingleKinkCancellation.restrictedTube b
          (hR.trans (ExplicitProtectedTube.radius_lt b)).le)
        (outerMark b (FiniteSingleCancellation.outerCoordinates
          (FiniteCorrectedOuterMark.markingTwist (fun _ => b) p)))) =
      (⟨p.1, sphere_subset_closedBall p.1.property⟩, p.2) := by
  let sign : Fin 1 → Bool := fun _ => b
  have hF : FiniteSingleCancellation.filledToSingle sign
      (CassonFiniteStandardPair.correctedInclusion sign p) =
      adjunctionLower (i := attachingInclusion (FiniteSingleCancellation.tubeRadius sign))
        (SingleKinkCancellation.restrictedTube b (FiniteSingleCancellation.tubeRadius_le sign))
        (outerMark b (FiniteSingleCancellation.outerCoordinates
          (FiniteCorrectedOuterMark.markingTwist sign p))) := by
    change FiniteSingleCancellation.filledToSingle sign
      (CoreFramedTubeBridge.parentInclusion sign FiniteSingleCancellation.zeroCount
        FiniteSingleCancellation.childSigns (FiniteCorrectedOuterMark.correctedMark sign p)) = _
    rw [FiniteSingleCancellation.filledToSingle_parent,
      FiniteSingleCancellation.homeomorph_correctedMark]
  simp only [arbitraryRadiusMarkedPair, Homeomorph.trans_apply]
  rw [radiusChange_outer, ← hF, Homeomorph.symm_apply_apply]
  exact (CassonFiniteStandardPair.exists_actual_finite_marked_pair sign).choose_spec p

end Poincare4D.CassonDesignRealization.ArbitraryFinite
