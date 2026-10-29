import GFrameBoundaryObstructionCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualGFrameBoundaryObstruction
open Set Function Metric Bundle Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualNormalTransition ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming
open ActualOriginalSameCapBoundaryFrame ActualSmoothNormalTrivialization
open ActualWhitneyBoundaryExtension

/-- Exact extension criterion in the independently prescribed section's actual
G native coordinates; all global coordinates are constructed internally. -/
theorem actualGFrameBoundaryObstructionTarget_holds : actualGFrameBoundaryObstructionTarget := by
  intro X _ _ _ _ cap hd P G hfree E hactual horizontal sigma loop reading
  let B := gFrameCoordinates cap hd P G
  let e := diskTrivialization B
  have hcriterion := expanded_actual_boundary_extension_consumer
    cap disk (Homeomorph.refl _) e (diskTrivialization_baseSet B)
      (diskTrivialization_linear B) sigma
  have hreading : ∀ u : Circle, (loop u).val =
      (e ⟨boundaryBase (Homeomorph.refl disk) u,sigma.value u⟩).2 := by
    intro u
    exact (reading u).trans
      (gFrameCoordinates_boundary_reading cap hd P G hfree E hactual horizontal u (sigma.value u)).symm
  constructor
  · intro hext
    obtain ⟨c,hc,hnull⟩ := hcriterion.mp hext
    have hsame : c=loop := by
      ext u
      exact (hc u).trans (hreading u).symm
    exact hsame ▸ hnull
  · intro hnull
    exact hcriterion.mpr ⟨loop,hreading,hnull⟩

end Poincare4D.ActualGFrameBoundaryObstruction
#print axioms Poincare4D.ActualGFrameBoundaryObstruction.actualGFrameBoundaryObstructionTarget_holds
