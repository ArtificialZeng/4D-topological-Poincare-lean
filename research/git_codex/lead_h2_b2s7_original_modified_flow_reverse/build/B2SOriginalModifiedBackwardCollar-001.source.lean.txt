import B2SOriginalModifiedExteriorRates

noncomputable section
open Set Function Filter Topology TopologicalSpace Bundle
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap NativeFlow

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
variable {K O : Set (W U)} {L : W U → ℝ}

namespace OriginalSupportedAscentField

variable (A : OriginalSupportedAscentField C K O L)

/-- The original upper collar has its exact affine law in the backwards
duration of the same modified native trajectory. -/
theorem modified_reverse_upper_collar (hOs : O ⊆ S.f ⁻¹' Ioo C.a C.b) :
    ∃ w : ℝ, 0 < w ∧ 2*w < C.b-C.a ∧
      ∀ {γ : ℝ → W U}, IsMIntegralCurve γ (toNativeField A.field) →
      ∀ t : ℝ, 0 ≤ t →
        (∀ u ∈ Icc 0 t, S.f (γ (-u)) ∈ Icc (C.b-w) C.b) →
        S.f (γ (-t)) = S.f (γ 0) + t := by
  obtain ⟨w,hw,hw2,hunit⟩ := A.modified_unit_height_collars hOs
  refine ⟨w,hw,hw2,?_⟩
  intro γ hγ t ht hstay
  have hr (u : ℝ) (hu : u ∈ Icc (-t) 0) : dfV fiveModel S.f A.field (γ u) = -1 := by
    have h := hstay (-u) ⟨neg_nonneg.2 hu.2,neg_le.1 hu.1⟩
    rw [neg_neg] at h
    exact (hunit _ (Or.inr h)).2
  have h := A.modified_exact_height_of_unit_rate hγ (neg_nonpos.2 ht) hr
  linarith

end OriginalSupportedAscentField
end Poincare4D.B2S
