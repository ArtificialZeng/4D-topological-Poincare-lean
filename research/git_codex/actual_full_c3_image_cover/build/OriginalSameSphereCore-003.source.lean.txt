import OriginalSameSphereTarget
import FullC3CoverPartialMain
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualFullC3ImageCover
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

theorem originalSameSphere_of_full_cover (hc : fullC3ImageCoverTarget) :
    originalSameSphereTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  dsimp only
  intro δ ρ hδ hδπ hρ
  obtain ⟨n,e,K,he,hK,hcover⟩ := hc T hT w
  exact ActualSameSphereNativeTransverse.sameSphereNativeTransverseTarget_holds
    T hT w δ ρ hδ hδπ hρ (Fin n) e K he hK hcover

/-- The actual entire SAME-sphere consumer retains every original conclusion;
its sole remaining geometric premise is the full junction-neighborhood producer. -/
theorem originalSameSphere_of_junction
    (hj : ActualJunctionTrackPieceCover.junctionTrackPieceCoverTarget) :
    originalSameSphereTarget :=
  originalSameSphere_of_full_cover (fullC3ImageCover_of_junction hj)
end Poincare4D.ActualFullC3ImageCover
#print axioms Poincare4D.ActualFullC3ImageCover.originalSameSphere_of_full_cover
#print axioms Poincare4D.ActualFullC3ImageCover.originalSameSphere_of_junction
