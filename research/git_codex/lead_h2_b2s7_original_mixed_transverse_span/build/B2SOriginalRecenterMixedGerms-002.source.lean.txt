import B2SOriginalRecenterTransverse
import B2SOriginalStablePlaqueAdmissions
import B2SOriginalMixedSpan

noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap LowerModel

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
variable {X : OneCrossing C}

namespace OriginalCommonRegularTube

variable (B : OriginalCommonRegularTube X)

/-- Both original cut projections of the recentered orbit lie in the
corresponding open native Morse balls. -/
theorem recenter_central_cut_admission {s : ℝ} (hs : s ∈ Ioo B.cp B.cq) :
    C.flow.π B.cp (X.gamma (B.plaqueTime s)) ∈ lowerNativeModelBall C ∧
    C.flow.π B.cq (X.gamma (B.plaqueTime s)) ∈ upperNativeModelBall C := by
  have h := B.plaque_center_mem hs
  constructor
  · rw [originalProjection_crossing C X (Ioo_subset_Icc_self B.lower.sectionData.cut_mem)
      h.1.1.1.2 B.lower.sectionData.section_height]
    exact originalLowerCut_mem_nativeBall B.lower
  · rw [originalProjection_crossing C X (Ioo_subset_Icc_self B.upper.cut_mem)
      h.1.2.1.2 B.upper.section_height]
    exact originalUpperCut_mem_nativeBall B.upper

/-- The actual lower mixed read vanishes in a neighborhood of zero on the
recentered original stable plaque. -/
theorem recenter_lower_mixed_germ {s : ℝ} (hs : s ∈ Ioo B.cp B.cq) :
    (lowerMixedRead B ∘ B.recenterPlaque s ∘ X.v) =ᶠ[𝓝 0] (fun _ => 0) := by
  obtain ⟨r,hr,_,_,hv⟩ := B.recenter_original_plaques hs
  have hcont :=
    (original_projection_native_smooth C B.cp).continuous.comp
      ((B.recenterPlaque_smooth s).continuous.comp X.v_smooth.continuous)
  have hproj : (C.flow.π B.cp ∘ B.recenterPlaque s ∘ X.v) 0 ∈ lowerNativeModelBall C := by
    simp only [Function.comp_apply, X.v_zero, B.recenterPlaque_zero hs]
    exact (B.recenter_central_cut_admission hs).1
  have hball := hcont.continuousAt.eventually ((isOpen_lowerNativeModelBall C).mem_nhds hproj)
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr),hball] with w hw hp
  exact lowerTube_negPart_zero_of_tendsto B.lower (hv w hw).1.1.1 hp (hv w hw).2.2

/-- The actual upper mixed read vanishes in a neighborhood of zero on the
recentered original unstable plaque. -/
theorem recenter_upper_mixed_germ {s : ℝ} (hs : s ∈ Ioo B.cp B.cq) :
    (upperMixedRead B ∘ B.recenterPlaque s ∘ X.u) =ᶠ[𝓝 0] (fun _ => 0) := by
  obtain ⟨r,hr,_,hu,_⟩ := B.recenter_original_plaques hs
  have hcont :=
    (original_projection_native_smooth C B.cq).continuous.comp
      ((B.recenterPlaque_smooth s).continuous.comp X.u_smooth.continuous)
  have hproj : (C.flow.π B.cq ∘ B.recenterPlaque s ∘ X.u) 0 ∈ upperNativeModelBall C := by
    simp only [Function.comp_apply, X.u_zero, B.recenterPlaque_zero hs]
    exact (B.recenter_central_cut_admission hs).2
  have hball := hcont.continuousAt.eventually ((C.strip.isOpen_modelBall C.q (by simp)).mem_nhds hproj)
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr),hball] with w hw hp
  exact upperTube_posPart_zero_of_tendsto B.upper (hu w hw).1.1.2 hp (hu w hw).2.2

end OriginalCommonRegularTube
end Poincare4D.B2S
