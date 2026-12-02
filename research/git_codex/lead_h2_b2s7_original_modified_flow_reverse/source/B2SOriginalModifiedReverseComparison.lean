import B2SOriginalModifiedFlowCapture

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Bundle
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

omit [T2Space P] in
/-- Same original no-return pair, read in negative time. An alleged
backwards return reverses to a prohibited forward return. -/
theorem original_noReturn_negative_time (hnr : OriginalNoReturn C K O)
    {x : W U} (hx : x ∈ O) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hout : C.flow.flow (-s) x ∉ K) :
    C.flow.flow (-t) x ∉ O := by
  intro h
  have he₁ : C.flow.flow (t-s) (C.flow.flow (-t) x) = C.flow.flow (-s) x := by
    rw [C.flow.add, show -t + (t-s) = -s by ring]
  have he₂ : C.flow.flow t (C.flow.flow (-t) x) = x := C.flow.flow_flow_neg x t
  have hnr' := hnr _ h (t-s) t (sub_nonneg.2 hst) (sub_le_self _ hs)
  rw [he₁,he₂] at hnr'
  exact hnr' hout hx

namespace OriginalSupportedAscentField

variable (A : OriginalSupportedAscentField C K O L)

/-- Reverse trajectory equality through first contact uses the original
forward uniqueness theorem on strictly avoiding subsegments followed by
closure. No reverse native pair is needed. -/
theorem modified_reverse_eq_old_through_avoidance {γ : ℝ → W U}
    (hγ : IsMIntegralCurve γ (toNativeField A.field)) {s T : ℝ}
    (havoid : ∀ t ∈ Ico s T, γ (-t) ∉ A.changeSupport) :
    ∀ t ∈ Icc s T, γ (-t) = C.flow.flow (-(t - s)) (γ (-s)) := by
  let Q : Set ℝ := {t | γ (-t) = C.flow.flow (-(t-s)) (γ (-s))}
  have hQ : IsClosed Q := isClosed_eq (hγ.continuous.comp continuous_neg)
    ((C.flow.native_integral (γ (-s))).continuous.comp ((continuous_id.sub continuous_const).neg))
  have hsub : Ico s T ⊆ Q := by
    intro t ht
    have havoid' (u : ℝ) (hu : u ∈ Ico (-t) (-s)) : γ u ∉ A.changeSupport := by
      have hm : -u ∈ Ico s T := ⟨by linarith [hu.2],by linarith [hu.1,ht.2]⟩
      simpa only [neg_neg] using havoid (-u) hm
    have h := A.modified_eq_old_through_avoidance hγ havoid' (-s)
      ⟨neg_le_neg ht.1,le_rfl⟩
    change γ (-t) = C.flow.flow (-(t-s)) (γ (-s))
    rw [h,show -s - -t = t-s by ring,C.flow.flow_neg_flow]
  intro t ht
  rcases ht.1.eq_or_lt with he | hs
  · rw [← he,sub_self,neg_zero,C.flow.flow_zero]
  · have hm : t ∈ closure (Ico s T) := by
      rw [closure_Ico (hs.trans_le ht.2).ne]
      exact ht
    exact closure_minimal hsub hQ hm

omit [T2Space P] in
/-- The same uniform compact residence bound works in negative time.
If a trajectory stayed on the whole backward interval, the existing
positive-time bound applied at its earlier endpoint would be violated. -/
theorem modified_reverse_compact_exit_bound (hK : IsCompact K)
    (hL : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ L) :
    ∃ B : ℝ, 0 < B ∧ ∀ {γ : ℝ → W U}, IsMIntegralCurve γ (toNativeField A.field) →
      ∀ s : ℝ, γ (-s) ∈ K → ∃ t ∈ Ioc s (s + B), γ (-t) ∉ K := by
  obtain ⟨B,hB,hExit⟩ := A.modified_compact_exit_bound hK hL
  refine ⟨B,hB,?_⟩
  intro γ hγ s hs
  by_contra! hnot
  have h₁ := hnot (s+B) ⟨by linarith,le_rfl⟩
  obtain ⟨v,hv,hout⟩ := hExit hγ (-(s+B)) h₁
  have hv' : -v ∈ Icc s (s+B) := ⟨by linarith [hv.2],by linarith [hv.1]⟩
  rcases hv'.1.eq_or_lt with he | he
  · exact hout (by rwa [← neg_neg v,← he])
  · exact hout (by simpa only [neg_neg] using hnot (-v) ⟨he,hv'.2⟩)

end OriginalSupportedAscentField
end Poincare4D.B2S
