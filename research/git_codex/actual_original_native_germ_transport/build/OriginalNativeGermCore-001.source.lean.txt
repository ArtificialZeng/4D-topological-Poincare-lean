import OriginalNativeGermTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalNativeGermTransport
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly ActualPhaseLiftCompression ActualThirdCoreTrack
open ActualTruncatedThirdCoreIncidence (truncC3Map)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (JFour)

/-- Choose the actual original chart once. Every source-germ-preserving
modification then has the same native track and transverse tangent in it. -/
theorem originalNativeGermTransportTarget_holds : originalNativeGermTransportTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  dsimp only
  intro F hF
  obtain ⟨f,ψ,_hcont,hf,hsource,hcenter,hformula,hdet,hgerm,hmd,htrans,_hinc⟩ :=
    originalDiskNativeTarget_holds T hT w
  have hFf : ∀ a : OriginalExpandedDisk T w,F a=f a := by
    intro a
    obtain ⟨y,rfl⟩ := (diskGluing_quotient T w).surjective a
    rw [hF y,hf y]
  refine ⟨ψ,hsource,hcenter,hformula,hdet,?_⟩
  intro G hGF
  let q : E2 → ℂ := fun x => (ψ (e2Prod x):ℂ)
  have hq0 : q nativeCrossing=(originalDiskGluing T w (originalHit T w):ℂ) := by
    dsimp only [q,nativeCrossing]
    rw [ContinuousLinearEquiv.apply_symm_apply,hcenter]
  have hsrc : e2Prod nativeCrossing∈ψ.source := by
    simpa only [nativeCrossing,ContinuousLinearEquiv.apply_symm_apply] using hsource
  have hqc : ContinuousAt q nativeCrossing :=
    continuous_subtype_val.continuousAt.comp
      ((ψ.continuousAt hsrc).comp e2Prod.continuousAt)
  have hqt : Tendsto q (𝓝 nativeCrossing)
      (𝓝 (originalDiskGluing T w (originalHit T w):ℂ)) := hq0 ▸ hqc.tendsto
  have hnewold : diskChartedC3 T w (fun y : OriginalExpandedDisk T w => G y) ψ
      =ᶠ[𝓝 nativeCrossing] diskChartedC3 T w f ψ := by
    filter_upwards [hGF.comp_tendsto hqt] with x hx
    change G (q x)=f (ψ (e2Prod x))
    exact hx.trans (hFf _)
  refine ⟨hnewold.trans hgerm,hmd.congr_of_eventuallyEq hnewold,?_⟩
  exact native_transverse_congr_germ 𝓘(ℝ,ℝ × ℝ) _
    (diskChartedC3 T w f ψ)
    (diskChartedC3 T w (fun y : OriginalExpandedDisk T w => G y) ψ)
    0 nativeCrossing hnewold htrans

end Poincare4D.ActualOriginalNativeGermTransport
#print axioms Poincare4D.ActualOriginalNativeGermTransport.originalNativeGermTransportTarget_holds
