import CompressionMiddleGraph

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualIncomingJointCollar
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open CoreReembedding.WhitneyGeneralPosition (Ambient)
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualRoundedCompressionProfiles ActualRoundedCompressionSource

theorem compression_sh_smooth : ContMDiff 𝓘(ℝ,E2) 𝓘(ℝ,ℝ) ∞ CompressionSphere.sh := by
  exact (contDiff_snd : ContDiff ℝ ∞ (Prod.snd:ℂ × ℝ→ℝ)).comp_contMDiff sphereCoordinates_smooth

theorem compression_sxy_smooth : ContMDiff 𝓘(ℝ,E2) IPlane ∞ CompressionSphere.sxy := by
  exact (contDiff_fst : ContDiff ℝ ∞ (Prod.fst:ℂ × ℝ→ℂ)).comp_contMDiff sphereCoordinates_smooth

/-- Native smoothness of the one global formula, including both seams and poles.
This is NOT yet the missing injectivity of its derivative. -/
theorem roundedCompressionMap_smooth {X:Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (c:PartialDiffeomorph ICoord JFour Ambient X ∞) (d:ℂ→X) (ε:ℝ) (β:Circle)
    {θ ell:ℝ→ℝ} (hθ:ContDiff ℝ ∞ θ) (hl:ContDiff ℝ ∞ ell)
    (hjoint:ContMDiff ((𝓘(ℝ,ℝ)).prod IPlane) JFour ∞ (jointCap c d ε β)) :
    ContMDiff 𝓘(ℝ,E2) JFour ∞ (roundedCompressionMap c d ε β θ ell) := by
  have hs:ContMDiff 𝓘(ℝ,E2) ((𝓘(ℝ,ℝ)).prod IPlane) ∞
      (fun p:CellBoundary 3=>(θ (CompressionSphere.sh p),ell (CompressionSphere.sh p) • CompressionSphere.sxy p)) :=
    (hθ.comp_contMDiff compression_sh_smooth).prodMk
      ((hl.comp_contMDiff compression_sh_smooth).smul compression_sxy_smooth)
  exact hjoint.comp hs
end Poincare4D.ActualIncomingJointCollar
