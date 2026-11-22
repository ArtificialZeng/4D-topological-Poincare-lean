import B2SCommonRegularRead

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

def plaqueTime (s : ℝ) : ℝ := B.cp - s + B.lower.sectionData.τ

def recenterPlaque (s : ℝ) (x : W U) : W U :=
  C.flow.π s (C.flow.flow (B.plaqueTime s) x)

omit [T2Space P] in
theorem plaque_center_mem {s : ℝ} (hs : s ∈ Ioo B.cp B.cq) :
    X.gamma (B.plaqueTime s) ∈ B.domain := by
  rw [plaqueTime, X.orbit]
  exact B.center s hs

omit [T2Space P] in
theorem plaque_center_height {s : ℝ} (hs : s ∈ Ioo B.cp B.cq) :
    S.f (X.gamma (B.plaqueTime s)) = s := by
  rw [plaqueTime, X.orbit]
  exact B.move_height _ ⟨B.orbit_in_V, B.lower.sectionData.section_height⟩ _
    (Ioo_subset_Icc_self hs)

omit [T2Space P] in
theorem plaque_center_regular {s : ℝ} (hs : s ∈ Ioo B.cp B.cq) :
    X.gamma (B.plaqueTime s) ∈ C.flow.regularFlowDomain s := by
  have h := B.domain_safe (B.plaque_center_mem hs)
  have hh := B.plaque_center_height hs
  refine ⟨h.1.2, fun t ht p hp => ?_⟩
  rw [hh, sub_self, uIcc_self, mem_singleton_iff] at ht
  rw [ht, C.flow.flow_zero]
  exact C.strip.notMem_closedSmallBalls_iff.mp h.2 p hp

omit [T2Space P] in
theorem recenterPlaque_zero {s : ℝ} (hs : s ∈ Ioo B.cp B.cq) :
    B.recenterPlaque s (X.gamma 0) = X.gamma (B.plaqueTime s) := by
  have h := X.orbit (B.plaqueTime s) 0
  rw [add_zero] at h
  rw [recenterPlaque, ← h]
  exact C.flow.π_eq_self_of_level (B.plaque_center_height hs)

omit [T2Space P] in
theorem recenterPlaque_smooth (s : ℝ) :
    ContMDiff nativeModel nativeModel ∞ (B.recenterPlaque s) := by
  have hfix : ContMDiff nativeModel nativeModel ∞ (C.flow.flow (B.plaqueTime s)) :=
    C.flow.native_smooth.comp (contMDiff_const.prodMk contMDiff_id)
  have hproj : ContMDiff nativeModel nativeModel ∞ (C.flow.π s) :=
    C.flow.native_smooth.comp ((S.smooth.sub contMDiff_const).prodMk contMDiff_id)
  exact hproj.comp hfix

theorem recenterPlaque_near {s : ℝ} (hs : s ∈ Ioo B.cp B.cq) :
    ∀ᶠ x in 𝓝 (X.gamma 0), B.recenterPlaque s x ∈ B.domain ∧
      S.f (B.recenterPlaque s x) = s := by
  have hNative : Continuous (C.flow.flow (B.plaqueTime s)) :=
    C.flow.native_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hfix := X.orbit (B.plaqueTime s) 0
  rw [add_zero] at hfix
  have hReg := (C.flow.isOpen_regularFlowDomain S.smooth.continuous s).preimage hNative
  have hmem : X.gamma 0 ∈ (C.flow.flow (B.plaqueTime s)) ⁻¹' C.flow.regularFlowDomain s := by
    change C.flow.flow (B.plaqueTime s) (X.gamma 0) ∈ C.flow.regularFlowDomain s
    rw [← hfix]
    exact B.plaque_center_regular hs
  have hRoom := B.open_tube.preimage (B.recenterPlaque_smooth s).continuous
  have hRoomMem : X.gamma 0 ∈ B.recenterPlaque s ⁻¹' B.domain := by
    change B.recenterPlaque s (X.gamma 0) ∈ B.domain
    rw [B.recenterPlaque_zero hs]
    exact B.plaque_center_mem hs
  have hc : s ∈ Icc C.a C.b := Ioo_subset_Icc_self <| by
    have h := (B.domain_safe (B.plaque_center_mem hs)).1.2
    change S.f (X.gamma (B.plaqueTime s)) ∈ Ioo C.a C.b at h
    rwa [B.plaque_center_height hs] at h
  filter_upwards [hRoom.mem_nhds hRoomMem, hReg.mem_nhds hmem] with x hx hreg
  exact ⟨hx, C.flow.f_π (original_height_smooth_five S) hc hreg⟩

end OriginalCommonRegularTube
end Poincare4D.B2S
