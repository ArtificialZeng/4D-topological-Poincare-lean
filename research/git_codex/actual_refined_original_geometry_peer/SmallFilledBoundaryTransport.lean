import ActualCofaceRadiusTransport

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology

namespace Poincare4D.ActualCofaceSmallRadiusTransport
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CoreFramedTubeBridge GeneratorRadiusChange
open ActualSignedRamifiedDesignBridge ActualFilledCutBallBoundary

/-- The existing literal bidisk boundary pulled back to the same filling. -/
def radiusBoundary (s : Bool) {δ : ℝ} (hδ : 0<δ)
    (hδR : δ<ExplicitProtectedTube.radius s) : Set (Filled s hδR) :=
  filledBoundary s hδ (hδR.trans (ExplicitProtectedTube.radius_lt s)).le

/-- Genuine boundary invariance of the whole quotient radius comparison,
proved by the existing arbitrary-bidisk homeomorphism invariance. -/
theorem smallFilledHomeomorph_boundary_iff (s : Bool) {δ : ℝ} (hδ : 0<δ)
    (hδR : δ<ExplicitProtectedTube.radius s) (x : Filled s hδR) :
    smallFilledHomeomorph s hδ hδR x ∈
      radiusBoundary s (smallRadius_pos hδ) ((smallRadius_lt hδ).trans hδR) ↔
        x∈radiusBoundary s hδ hδR := by
  let Cδ := SingleKinkCancellation.cancellation s hδ
    (hδR.trans (ExplicitProtectedTube.radius_lt s)).le
  let Cρ := SingleKinkCancellation.cancellation s (smallRadius_pos hδ)
    (((smallRadius_lt hδ).trans hδR).trans (ExplicitProtectedTube.radius_lt s)).le
  let H : Bidisk 2 δ ≃ₜ Bidisk 2 (smallRadius δ) :=
    Cδ.symm.trans ((smallFilledHomeomorph s hδ hδR).trans Cρ)
  have h := homeomorph_mem_bidiskBoundary_iff (by norm_num : (0:ℝ)<2) hδ
    (by norm_num : (0:ℝ)<2) (smallRadius_pos hδ) H (Cδ x)
  change Cρ (smallFilledHomeomorph s hδ hδR x)∈bidiskBoundary 2 (smallRadius δ) ↔
    Cδ x∈bidiskBoundary 2 δ
  have he : H (Cδ x)=Cρ (smallFilledHomeomorph s hδ hδR x) := by
    change Cρ (smallFilledHomeomorph s hδ hδR (Cδ.symm (Cδ x)))=_
    exact congrArg (fun z => Cρ (smallFilledHomeomorph s hδ hδR z)) (Cδ.symm_apply_apply x)
  rw [he] at h
  exact h

/-- Entire original fixed actual boundary to the actual small-radius
boundary; this is NOT a Whitehead/coface framing identification. -/
def actualSmallBoundaryHomeomorph (s : Bool) : actualBoundary s ≃ₜ
    radiusBoundary s (smallRadius_pos (FiniteSingleCancellation.tubeRadius_pos (sgn s)))
      ((smallRadius_lt (FiniteSingleCancellation.tubeRadius_pos (sgn s))).trans
        (actualRadius_protected s)) :=
  (actualSmallFilledHomeomorph s).subtype (fun x =>
    (smallFilledHomeomorph_boundary_iff s (FiniteSingleCancellation.tubeRadius_pos (sgn s))
      (actualRadius_protected s) x).symm)

/-- The restricted map is still the actual whole-filling comparison. -/
theorem actualSmallBoundaryHomeomorph_val (s : Bool) (x : actualBoundary s) :
    (actualSmallBoundaryHomeomorph s x).val=actualSmallFilledHomeomorph s x.val := rfl

/-- Complete original coface formula survives boundary restriction. -/
theorem actualSmallBoundaryHomeomorph_sourceCoface_val (s : Bool) (a : Parameters) :
    (actualSmallBoundaryHomeomorph s (ActualBoundaryPsi.sourceCoface s a)).val =
      normalizedCoface s (smallRadius_pos (FiniteSingleCancellation.tubeRadius_pos (sgn s)))
        ((smallRadius_lt (FiniteSingleCancellation.tubeRadius_pos (sgn s))).trans
          (actualRadius_protected s)) a :=
  actualSmallFilledHomeomorph_sourceCoface s a

/-- Complete corrected original parent marking survives boundary restriction. -/
theorem actualSmallBoundaryHomeomorph_sourceOuter_val (s : Bool) (a : FiniteKinkPorts.OuterTorus 1) :
    (actualSmallBoundaryHomeomorph s (ActualBoundaryPsi.sourceOuter s a)).val =
      normalizedOuter s ((smallRadius_lt (FiniteSingleCancellation.tubeRadius_pos (sgn s))).trans
        (actualRadius_protected s)) a :=
  actualSmallFilledHomeomorph_sourceOuter s a

end Poincare4D.ActualCofaceSmallRadiusTransport
