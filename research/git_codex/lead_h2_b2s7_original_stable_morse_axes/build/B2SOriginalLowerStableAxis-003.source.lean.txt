import B2SOriginalLowerModelTube

noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap LowerModel

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}

omit [T2Space P] in
private theorem height_smooth_five : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f :=
  fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.smooth

/-- The stable set of the original lower critical point, read in its original
Morse chart, lies in the zero negative-coordinate plane. -/
theorem lowerNative_negPart_zero_of_tendsto (C : NativePair S) {z : W U}
    (hz : z ∈ lowerNativeModelBall C)
    (hlim : Tendsto (fun t => C.flow.flow t z) atTop (𝓝 C.p)) :
    negPart (lowerChart C).hk ((lowerChart C).χ.symm z) = 0 := by
  let d := lowerChart C
  let y := fun t => d.χ.symm (C.flow.flow t z)
  have h_y0 : y 0 = d.χ.symm z := by simp only [y, C.flow.flow_zero]
  have hanti := C.flow.f_flow_antitone (height_smooth_five (S := S)) z
  have hlimf := S.smooth.continuous.continuousAt.tendsto.comp hlim
  have hheight (s : ℝ) : S.f C.p ≤ S.f (C.flow.flow s z) :=
    le_of_tendsto hlimf ((eventually_ge_atTop s).mono (fun t ht => hanti ht))
  have hode {t : ℝ} (ht : 0 ≤ t) (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt y (ModelField.modelField d.k d.r₀ (y s)) s :=
    lowerChart_flowODE C (lowerChart_flow_stays C hz ht (fun v _ => hheight v) s hs)
  have hchart_p : d.χ.symm C.p = 0 :=
    (congrArg d.χ.symm d.hχ0.symm).trans (d.χ.left_inv (d.hball d.zero_mem_ball))
  have hy : Tendsto y atTop (𝓝 (0 : Fin 5 → ℝ)) := by
    have h := (d.contMDiffAt_symm d.p_mem_image_ball).continuousAt.tendsto.comp hlim
    rwa [hchart_p] at h
  have hnlim : Tendsto (fun t => ‖negPart d.hk (y t)‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    have h := ((continuous_negPart d.hk).norm.pow 2).continuousAt.tendsto.comp hy
    simpa [Function.comp_def, ← ModelField.negPartL_apply] using h
  have hlow (t : ℝ) (ht : 0 ≤ t) :
      ‖negPart d.hk (y 0)‖ ^ 2 ≤ ‖negPart d.hk (y t)‖ ^ 2 :=
    ModelField.normSq_negPart_monotoneOn d.hk d.hr₀ (hode ht)
      (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hnonpos := ge_of_tendsto hnlim ((eventually_ge_atTop (0 : ℝ)).mono hlow)
  have hzero : ‖negPart d.hk (y 0)‖ ^ 2 = 0 := le_antisymm hnonpos (sq_nonneg _)
  simpa only [h_y0, pow_eq_zero_iff two_ne_zero, norm_eq_zero] using hzero

end Poincare4D.B2S
