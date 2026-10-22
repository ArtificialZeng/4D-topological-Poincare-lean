import CompressionMapSmooth

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualIncomingJointCollar
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open CoreReembedding.WhitneyGeneralPosition (Ambient)
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualRoundedCompressionSource ActualRoundedCompressionMiddle

/-- Genuine native middle/transition rank on the SAME original source sphere.
The pointwise scalar margin will be discharged by the actual profile producer. -/
theorem roundedCompressionMap_rank_middle {X:Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (c:PartialDiffeomorph ICoord JFour Ambient X ∞) (d:ℂ→X)
    {R ε:ℝ} (hR:0<R) (hε:0<ε) (hεR:ε<R)
    (hsrc:NativeImmersedCap.annulus R⊆c.source) (β:Circle)
    {θ ell:ℝ→ℝ} (hθ:ContDiff ℝ ∞ θ) (hl:ContDiff ℝ ∞ ell)
    (p:CellBoundary 3) (ht:deriv θ (CompressionSphere.sh p)≠0)
    (hp:ell (CompressionSphere.sh p)≠0)
    (hmargin:|‖ell (CompressionSphere.sh p) • CompressionSphere.sxy p‖-1|<ε/4) :
    Injective (mfderiv 𝓘(ℝ,E2) JFour (roundedCompressionMap c d ε β θ ell) p) := by
  let F:CellBoundary 3→Ambient:=profileGraph β θ ell ∘ sphereCoordinates
  have hF:ContMDiff 𝓘(ℝ,E2) ICoord ∞ F :=
    (profileGraph_smooth β hθ hl).comp_contMDiff sphereCoordinates_smooth
  have hsource:F p∈c.source := by
    apply hsrc
    refine ⟨?_,?_⟩
    · change |‖ell (CompressionSphere.sh p) • CompressionSphere.sxy p‖-1|<R
      linarith
    · simp [F,profileGraph,hR]
  have hc:ContMDiffAt ICoord JFour ∞ c.toPartialEquiv (F p) :=
    (c.contMDiffOn _ hsource).contMDiffAt (c.open_source.mem_nhds hsource)
  have hG:ContMDiff 𝓘(ℝ,ℂ × ℝ) ICoord ∞ (profileGraph β θ ell):=
    (profileGraph_smooth β hθ hl).contMDiff
  have hGinj:Injective (mfderiv 𝓘(ℝ,ℂ × ℝ) ICoord (profileGraph β θ ell) (sphereCoordinates p)) := by
    rw [mfderiv_eq_fderiv]
    exact profileGraph_rank β hθ hl (sphereCoordinates p) ht hp
  have hFinj:Injective (mfderiv 𝓘(ℝ,E2) ICoord F p) := by
    rw [mfderiv_comp p (hG.mdifferentiableAt (by simp))
      (sphereCoordinates_smooth.mdifferentiableAt (by simp))]
    exact hGinj.comp (sphereCoordinates_rank p)
  have hZ:Continuous (fun x:CellBoundary 3=>ell (CompressionSphere.sh x) • CompressionSphere.sxy x) :=
    ((hl.comp_contMDiff compression_sh_smooth).smul compression_sxy_smooth).continuous
  have hO:IsOpen {x:CellBoundary 3 | |‖ell (CompressionSphere.sh x) • CompressionSphere.sxy x‖-1|<ε/4} :=
    isOpen_lt ((hZ.norm.sub continuous_const).abs) continuous_const
  have heq:roundedCompressionMap c d ε β θ ell =ᶠ[𝓝 p] (c.toPartialEquiv ∘ F) := by
    filter_upwards [hO.mem_nhds hmargin] with x hx
    change jointCap c d ε β (θ (CompressionSphere.sh x),ell (CompressionSphere.sh x) • CompressionSphere.sxy x)=_
    rw [jointCap_plateau c hε β d (θ (CompressionSphere.sh x)) hx.le]
    rfl
  rw [heq.mfderiv_eq,ContinuousLinearMap.coe_comp]
  refine (tangentSpaceCast JFour ((c.toPartialEquiv ∘ F) p)
    (roundedCompressionMap c d ε β θ ell p)).injective.comp ?_
  rw [mfderiv_comp p (hc.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp))]
  obtain ⟨e,he⟩:=(PartialDiffeomorph.isLocalDiffeomorphAt ICoord JFour ∞ c hsource).isInvertible_mfderiv (by simp)
  have hci:Injective (mfderiv ICoord JFour c.toPartialEquiv (F p)) := by rw [←he];exact e.injective
  exact hci.comp hFinj
end Poincare4D.ActualIncomingJointCollar
