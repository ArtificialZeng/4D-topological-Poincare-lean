import OriginalC3AssemblyTarget
import C3LocalChart

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalC3TransverseAssembly
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualPhaseLiftCompression ActualThirdCoreTrack
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualTruncatedThirdCoreIncidence (TruncatedC3Source truncC3Map t₁)

/-- The SAME compact map in an original local source chart is literally the
already computed native track on a neighbourhood of the original crossing. -/
theorem original_chart_germ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (χ : OpenPartialHomeomorph (ℝ × ℝ) (TruncatedC3Source T w t₁))
    (hs : (1/8,7/36)∈χ.source)
    (hχ : ∀ x∈χ.source,∃ h0 : x.1∈I,
      fVal T (T.children 1 w).1 (truncC3Map T w (χ x))=
        thirdCoreTrack T w ⟨x.1,h0⟩
          (radialSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) x.2)) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    chartedC3 T w χ =ᶠ[𝓝 nativeCrossing]
      nativeTrack (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2)
        (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) := by
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let negative := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
  have hsrc : ∀ᶠ x in 𝓝 nativeCrossing, e2Prod x∈χ.source := by
    apply (χ.open_source.preimage e2Prod.continuous).mem_nhds
    simpa only [Set.mem_preimage,nativeCrossing,ContinuousLinearEquiv.apply_symm_apply] using hs
  have hdom : ∀ᶠ x in 𝓝 nativeCrossing, e2Prod x∈nativeParameterDomain negative := by
    apply ((nativeParameterDomain_open negative).preimage e2Prod.continuous).mem_nhds
    simpa only [Set.mem_preimage,nativeCrossing,ContinuousLinearEquiv.apply_symm_apply] using nativeParameterDomain_crossing negative
  filter_upwards [hsrc,hdom] with x hx ho
  obtain ⟨h0,he⟩ := hχ (e2Prod x) hx
  apply Subtype.ext
  apply Subtype.ext
  change fVal T (T.children 1 w).1 (truncC3Map T w (χ (e2Prod x))) = _
  rw [he]
  have hh := nativeTrack_original T hT w ⟨(e2Prod x).1,h0⟩ (e2Prod x).2 ho
  simpa only [Prod.eta,ContinuousLinearEquiv.symm_apply_apply] using hh.symm

/-- Germ replacement changes neither actual derivative nor its same-point
transport. No source smoothness is invented outside the local parametrization. -/
theorem native_transverse_congr_germ
    {E H A X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace A] [ChartedSpace H A]
    [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (JA : ModelWithCorners ℝ E H) (S : A→X) (f g : E2→X) (p : A) (x : E2)
    (h : g =ᶠ[𝓝 x] f)
    (ht : NativeSheetTransverse JA 𝓘(ℝ,E2) S f p x) :
    NativeSheetTransverse JA 𝓘(ℝ,E2) S g p x := by
  obtain ⟨hmeet,L,hL⟩ := ht
  have he : g x=f x := h.eq_of_nhds
  have hd : (mfderiv 𝓘(ℝ,E2) JFour g x : E2→L[ℝ]EuclideanSpace ℝ (Fin 4))=
      mfderiv 𝓘(ℝ,E2) JFour f x := by
    rw [h.mfderiv_eq]
    rfl
  refine ⟨hmeet.trans he.symm,L,?_⟩
  intro a b
  have hLL := hL a b
  rw [same_point_tangent_transport] at hLL ⊢
  rw [hd]
  exact hLL

end Poincare4D.ActualOriginalC3TransverseAssembly
