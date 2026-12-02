import B2SOriginalSupportedAscentFlow
import B2SCrossingEscapeConsumer

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap NativeFlow

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
variable {K O : Set (W U)} {L : W U → ℝ}

namespace OriginalSupportedAscentField

variable (A : OriginalSupportedAscentField C K O L)

/-- Native local uniqueness gives literal old trajectories through the
first possible contact with the closed modification support. -/
theorem modified_eq_old_through_avoidance {γ : ℝ → W U}
    (hγ : IsMIntegralCurve γ (toNativeField A.field)) {s T : ℝ}
    (havoid : ∀ t ∈ Ico s T, γ t ∉ A.changeSupport) :
    ∀ t ∈ Icc s T, γ t = C.flow.flow (t - s) (γ s) := by
  let δ : ℝ → W U := fun u => γ (u + s)
  have hδ : IsMIntegralCurve δ (toNativeField A.field) := hγ.comp_add s
  have hK : IsClosed A.changeSupport := A.relative_support.1.isClosed
  let Q : Set ℝ := {u | δ u = C.flow.flow u (γ s)}
  have hQ : IsClosed Q := isClosed_eq hδ.continuous (C.flow.native_integral (γ s)).continuous
  have hsub : Icc 0 (T - s) ⊆ Q := by
    refine Icc_subset_of_isClosed_of_step hQ (by simp [Q,δ,C.flow.initial]) ?_
    intro u hu huQ
    have huEq : δ u = C.flow.flow u (γ s) := huQ (right_mem_Icc.2 hu.1)
    have huAvoid : δ u ∉ A.changeSupport :=
      havoid (u + s) ⟨by linarith [hu.1],by linarith [hu.2]⟩
    have hold := (C.flow.native_integral (γ s)).isMIntegralCurveAt u
    have hmod : IsMIntegralCurveAt δ (toNativeField C.strip.V) u := by
      have hnear : ∀ᶠ v in 𝓝 u, δ v ∉ A.changeSupport :=
        hδ.continuous.continuousAt.preimage_mem_nhds (hK.isOpen_compl.mem_nhds huAvoid)
      filter_upwards [hnear] with v hv
      have he : toNativeField A.field (δ v) = toNativeField C.strip.V (δ v) :=
        congrArg (mfderiv fiveModel nativeModel (modelChange U).symm (δ v)) (A.agreement _ hv)
      exact (hδ v).congr_mfderiv (congrArg ((1 : ℝ →L[ℝ] ℝ).smulRight) he)
    have heq := NativeFlow.integralCurveAt_eventuallyEq
      ((toNativeField_smooth C.strip.V C.strip.smooth).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contMDiffAt
      hold hmod huEq.symm
    exact nhdsWithin_le_nhds (heq.mono fun _ he => he.symm)
  intro t ht
  have he : t - s ∈ Q := hsub ⟨sub_nonneg.2 ht.1,sub_le_sub_right ht.2 s⟩
  change δ (t-s) = _ at he
  simpa only [δ,sub_add_cancel] using he

end OriginalSupportedAscentField
end Poincare4D.B2S
