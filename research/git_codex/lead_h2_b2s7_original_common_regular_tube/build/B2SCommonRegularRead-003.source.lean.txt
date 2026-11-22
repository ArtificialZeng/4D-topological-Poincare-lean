import B2SCommonRegularTube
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

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

variable {X : OneCrossing C}

namespace OriginalCommonRegularTube

variable (B : OriginalCommonRegularTube X)

abbrev cp : ℝ := B.lower.sectionData.cp
abbrev cq : ℝ := B.upper.cq
abbrev domain : Set (W U) := commonRegularDomain C B.lower B.upper B.V
abbrev sectionP : Set (W U) := commonRegularSection C B.cp B.V

def sectionQ : Set (W U) := commonRegularMove C B.cp B.cq '' B.sectionP

omit [T2Space P] in
theorem height_mem {x : W U} (hx : x ∈ B.domain) : S.f x ∈ Ioo B.cp B.cq :=
  ⟨hx.1.1.1.1,hx.1.2.1.1⟩

omit [T2Space P] in
theorem domain_safe {x : W U} (hx : x ∈ B.domain) : x ∈ commonRegularRoom C := by
  have hp := B.project_p x hx
  have h := B.stays (C.flow.π B.cp x) (subset_closure hp.1) (S.f x)
    (Ioo_subset_Icc_self (B.height_mem hx))
  rwa [B.inverse_p x hx] at h

omit [T2Space P] in
/-- The same-height inverse and both projected points are literal old flow
maps. The transition and its inverse are fixed time translations. -/
theorem project_commutes {x : W U} (hx : x ∈ B.domain) :
    C.flow.π B.cq x = C.flow.flow (B.cp - B.cq) (C.flow.π B.cp x) ∧
    C.flow.π B.cp x = C.flow.flow (B.cq - B.cp) (C.flow.π B.cq x) := by
  have hh := (B.project_move _ (B.project_p x hx) _ (Ioo_subset_Icc_self (B.height_mem hx))).2
  rw [B.inverse_p x hx] at hh
  change C.flow.π B.cq x = C.flow.flow (B.cp - B.cq) (C.flow.π B.cp x) at hh
  refine ⟨hh,?_⟩
  rw [hh, C.flow.add, show B.cp - B.cq + (B.cq - B.cp) = 0 by ring, C.flow.flow_zero]

omit [T2Space P] in
theorem projection_smooth :
    ContMDiff fiveModel fiveModel ∞ (C.flow.π B.cp) ∧
      ContMDiff fiveModel fiveModel ∞ (C.flow.π B.cq) :=
  ⟨C.flow.contMDiff_π (original_height_smooth_five S) B.cp,
    C.flow.contMDiff_π (original_height_smooth_five S) B.cq⟩

def productChart : B.domain ≃ₜ {z : ℝ × W U // z.1 ∈ Ioo B.cp B.cq ∧ z.2 ∈ B.sectionP} where
  toFun x := ⟨(S.f x, C.flow.π B.cp x), B.height_mem x.2, B.project_p x x.2⟩
  invFun z := ⟨commonRegularMove C B.cp z.1.1 z.1.2, B.move_mem _ z.2.2 _ z.2.1⟩
  left_inv x := Subtype.ext (B.inverse_p x x.2)
  right_inv z := by
    apply Subtype.ext
    exact Prod.ext (B.move_height _ z.2.2 _ (Ioo_subset_Icc_self z.2.1))
      ((B.project_move _ z.2.2 _ (Ioo_subset_Icc_self z.2.1)).1)
  continuous_toFun :=
    (((S.smooth.continuous.comp continuous_subtype_val).prodMk
      (B.projection_smooth.1.continuous.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun :=
    ((originalFlow_joint_continuous C).comp (((continuous_const.sub continuous_fst).prodMk
      continuous_snd).comp continuous_subtype_val)).subtype_mk _

omit [T2Space P] in
theorem unit_rate {x : W U} (hx : x ∈ B.domain) : dfV fiveModel S.f C.strip.V x = -1 := by
  have h := B.domain_safe hx
  exact C.strip.dfV_eq_neg_one_of_mem_unitRegion
    ⟨Ioo_subset_Icc_self h.1.2, fun p hp hm =>
      C.strip.notMem_closedSmallBalls_iff.mp h.2 p hp (C.strip.smallBall_subset_closedSmallBall p hp hm)⟩

omit [T2Space P] in
theorem both_reads_smooth :
    ContMDiffOn fiveModel 𝓘(ℝ,Fin 5 → ℝ) ∞ (lowerExtendedModelChart C B.cp) B.domain ∧
    ContMDiffOn fiveModel 𝓘(ℝ,Fin 5 → ℝ) ∞ (upperExtendedModelChart C B.cq) B.domain :=
  ⟨B.lower.extension_smooth.mono fun _ hx => Or.inr hx.1.1,
    B.upper.extension_smooth.mono fun _ hx => Or.inr hx.1.2⟩

omit [T2Space P] in
/-- Both extended reads have exactly the original height. This is a common
phase and its derivative follows from the actual unit-speed law. -/
theorem both_reads_height {x : W U} (hx : x ∈ B.domain) :
    morseNormalForm (lowerChart C).hk (S.f C.p) (lowerExtendedModelChart C B.cp x) = S.f x ∧
      morseNormalForm (upperNativeChart C).hk (S.f C.q) (upperExtendedModelChart C B.cq x) = S.f x :=
  ⟨B.lower.extension_height x (Or.inr hx.1.1), B.upper.extension_height x (Or.inr hx.1.2)⟩

omit [T2Space P] in
theorem phase_derivatives {x : W U} (hx : x ∈ B.domain) :
    dfV fiveModel ((morseNormalForm (lowerChart C).hk (S.f C.p)) ∘ lowerExtendedModelChart C B.cp)
      C.strip.V x = -1 ∧
    dfV fiveModel ((morseNormalForm (upperNativeChart C).hk (S.f C.q)) ∘ upperExtendedModelChart C B.cq)
      C.strip.V x = -1 := by
  have hp : ((morseNormalForm (lowerChart C).hk (S.f C.p)) ∘ lowerExtendedModelChart C B.cp)
      =ᶠ[𝓝 x] S.f := by
    filter_upwards [B.open_tube.mem_nhds hx] with y hy
    exact (B.both_reads_height hy).1
  have hq : ((morseNormalForm (upperNativeChart C).hk (S.f C.q)) ∘ upperExtendedModelChart C B.cq)
      =ᶠ[𝓝 x] S.f := by
    filter_upwards [B.open_tube.mem_nhds hx] with y hy
    exact (B.both_reads_height hy).2
  constructor
  · unfold dfV
    rw [hp.mfderiv_eq (I := fiveModel) (I' := 𝓘(ℝ,ℝ)), hp.eq_of_nhds]
    exact B.unit_rate hx
  · unfold dfV
    rw [hq.mfderiv_eq (I := fiveModel) (I' := 𝓘(ℝ,ℝ)), hq.eq_of_nhds]
    exact B.unit_rate hx

end OriginalCommonRegularTube
end Poincare4D.B2S
