import OriginalDiskNativeCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalC3TransverseAssembly
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualTruncatedThirdCoreIncidence (TruncatedC3Source truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualPhaseLiftCompression ActualThirdCoreTrack
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionWholeImage

theorem originalDiskNativeTarget_holds : originalDiskNativeTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  let negative := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
  let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
  obtain ⟨f,hcont,hf,-,hi⟩ := originalDiskIncidenceTarget_holds T hT w
  obtain ⟨χ,hs,hcross,hform,hcomp⟩ := ActualC3LocalSourceChart.c3LocalSourceChartTarget_holds T hT w
  obtain ⟨ψ,hsource,hψ⟩ := quotient_chart_of_singleton_fibers
    (originalDiskGluing T w) (diskGluing_quotient T w) χ
    (original_chart_singleton_gluing_fibers T w χ hform)
  have hψform : ∀ x∈ψ.source, 0<x.1 ∧ x.1<1/4 ∧ 1/8<x.2 ∧ x.2<1/4 ∧
      (ψ x:ℂ)=originalSourceCollar (T.kinkCount 2 w) negative x := by
    intro x hx
    obtain ⟨ht,ht',hr,hr',h0,h1,hχ⟩ := hform x (hsource ▸ hx)
    refine ⟨ht,ht',hr,hr',?_⟩
    rw [hψ,hχ]
    rfl
  have hpos : 0 < sourcePlaneDet
      (fderiv ℝ (fun x => (ψ x:ℂ)) (1/8,7/36) (1,0))
      (fderiv ℝ (fun x => (ψ x:ℂ)) (1/8,7/36) (0,1)) := by
    have hg : (fun x => (ψ x:ℂ)) =ᶠ[𝓝 (1/8,7/36)]
        originalSourceCollar (T.kinkCount 2 w) negative := by
      filter_upwards [ψ.open_source.mem_nhds (hsource.symm ▸ hs)] with x hx
      exact (hψform x hx).2.2.2.2
    rw [hg.fderiv_eq]
    exact (originalSourceCollarTarget_holds (T.kinkCount 2 w) negative
      (1/8,7/36) (by norm_num)).2.2.1
  have he : diskChartedC3 T w f ψ=chartedC3 T w χ := by
    funext x
    dsimp only [diskChartedC3,chartedC3]
    rw [hψ,hf]
  have hg : diskChartedC3 T w f ψ =ᶠ[𝓝 nativeCrossing] nativeTrack c negative := by
    rw [he]
    exact original_chart_germ T hT w χ hs hcomp
  obtain ⟨hnd,hnt,-⟩ := thirdCoreNativeTarget_holds T hT w
  have hmd : MDifferentiableAt 𝓘(ℝ,E2) JFour (diskChartedC3 T w f ψ) nativeCrossing :=
    hnd.congr_of_eventuallyEq hg
  refine ⟨f,ψ,hcont,hf,hsource.symm ▸ hs,?_,hψform,hpos,hg,hmd,?_,hi⟩
  · rw [hψ,hcross]
    rfl
  · exact native_transverse_congr_germ 𝓘(ℝ,ℝ × ℝ)
      (originalTorusPatch c (crossingAngles negative).1 (-(crossingAngles negative).2))
      (nativeTrack c negative) (diskChartedC3 T w f ψ) 0 nativeCrossing hg hnt

/-- Literal frozen raw consumer on the genuine disk, with no success input. -/
theorem originalDiskNative_exact_consumer :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let negative := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
    let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
    ∃ (f : OriginalExpandedDisk T w → ieSet T (T.children 1 w).1)
      (ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w)),
      Continuous f ∧ (∀ y, f (originalDiskGluing T w y) = truncC3Map T w y) ∧
      (1/8,7/36)∈ψ.source ∧ ψ (1/8,7/36)=originalDiskGluing T w (originalHit T w) ∧
      (∀ x∈ψ.source, 0<x.1 ∧ x.1<1/4 ∧ 1/8<x.2 ∧ x.2<1/4 ∧
        (ψ x:ℂ)=originalSourceCollar (T.kinkCount 2 w) negative x) ∧
      0 < sourcePlaneDet
        (fderiv ℝ (fun x => (ψ x:ℂ)) (1/8,7/36) (1,0))
        (fderiv ℝ (fun x => (ψ x:ℂ)) (1/8,7/36) (0,1)) ∧
      (diskChartedC3 T w f ψ =ᶠ[𝓝 nativeCrossing] nativeTrack c negative) ∧
      MDifferentiableAt 𝓘(ℝ,E2) JFour (diskChartedC3 T w f ψ) nativeCrossing ∧
      NativeSheetTransverse 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E2)
        (originalTorusPatch c (crossingAngles negative).1 (-(crossingAngles negative).2))
        (diskChartedC3 T w f ψ) 0 nativeCrossing ∧
      OriginalSingleTorusIncidence c (crossingAngles negative).1 (-(crossingAngles negative).2) f
        (originalDiskGluing T w (originalHit T w)) := originalDiskNativeTarget_holds

end Poincare4D.ActualOriginalC3TransverseAssembly
#print axioms Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskNativeTarget_holds
