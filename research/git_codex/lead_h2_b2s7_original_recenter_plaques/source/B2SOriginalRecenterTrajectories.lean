import B2SOriginalRecenterPlaques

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

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
variable {X : OneCrossing C}

namespace OriginalCommonRegularTube

variable (B : OriginalCommonRegularTube X)

/-- The exact time change on the original complete trajectory. -/
def plaqueShift (s : ℝ) (x : W U) : ℝ :=
  B.plaqueTime s + (S.f (C.flow.flow (B.plaqueTime s) x) - s)

omit [T2Space P] in
theorem recenter_flow (s : ℝ) (x : W U) (t : ℝ) :
    C.flow.flow t (B.recenterPlaque s x) = C.flow.flow (t + B.plaqueShift s x) x := by
  simp only [recenterPlaque, RelativeGradientFlow.π, plaqueShift, C.flow.add]
  congr 1
  ring

omit [T2Space P] in
theorem recenter_forward (s : ℝ) {x : W U}
    (hx : Tendsto (fun t => C.flow.flow t x) atTop (𝓝 C.p)) :
    Tendsto (fun t => C.flow.flow t (B.recenterPlaque s x)) atTop (𝓝 C.p) := by
  have ht : Tendsto (fun t : ℝ => t + B.plaqueShift s x) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  simpa only [Function.comp_def, B.recenter_flow] using hx.comp ht

omit [T2Space P] in
theorem recenter_backward (s : ℝ) {x : W U}
    (hx : Tendsto (fun t => C.flow.flow t x) atBot (𝓝 C.q)) :
    Tendsto (fun t => C.flow.flow t (B.recenterPlaque s x)) atBot (𝓝 C.q) := by
  have ht : Tendsto (fun t : ℝ => t + B.plaqueShift s x) atBot atBot :=
    tendsto_atBot_add_const_right _ _ tendsto_id
  simpa only [Function.comp_def, B.recenter_flow] using hx.comp ht

/-- Both original plaques admit a common positive source radius, retaining their
original limits and entering the given common tube at the exact requested height. -/
theorem recenter_original_plaques {s : ℝ} (hs : s ∈ Ioo B.cp B.cq) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      (∀ z ∈ Metric.ball 0 r,
        B.recenterPlaque s (X.u z) ∈ B.domain ∧
        S.f (B.recenterPlaque s (X.u z)) = s ∧
        Tendsto (fun t => C.flow.flow t (B.recenterPlaque s (X.u z))) atBot (𝓝 C.q)) ∧
      (∀ z ∈ Metric.ball 0 r,
        B.recenterPlaque s (X.v z) ∈ B.domain ∧
        S.f (B.recenterPlaque s (X.v z)) = s ∧
        Tendsto (fun t => C.flow.flow t (B.recenterPlaque s (X.v z))) atTop (𝓝 C.p)) := by
  have hu := X.u_smooth.continuous.continuousAt (x := 0)
  have hv := X.v_smooth.continuous.continuousAt (x := 0)
  rw [ContinuousAt, X.u_zero] at hu
  rw [ContinuousAt, X.v_zero] at hv
  obtain ⟨ru, hru, hu⟩ := Metric.eventually_nhds_iff.mp (hu.eventually (B.recenterPlaque_near hs))
  obtain ⟨rv, hrv, hv⟩ := Metric.eventually_nhds_iff.mp (hv.eventually (B.recenterPlaque_near hs))
  refine ⟨min 1 (min ru rv), lt_min (by norm_num) (lt_min hru hrv), min_le_left _ _, ?_, ?_⟩
  · intro z hz
    have he := hu (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz)
    exact ⟨he.1, he.2, B.recenter_backward s (X.u_limit z (Metric.ball_subset_ball (min_le_left _ _) hz))⟩
  · intro z hz
    have he := hv (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz)
    exact ⟨he.1, he.2, B.recenter_forward s (X.v_limit z (Metric.ball_subset_ball (min_le_left _ _) hz))⟩

end OriginalCommonRegularTube
end Poincare4D.B2S
