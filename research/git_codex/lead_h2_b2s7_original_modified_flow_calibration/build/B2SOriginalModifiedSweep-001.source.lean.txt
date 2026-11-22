import B2SOriginalModifiedTransitProducer
import B2SSweptCalibration

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap NativeCancelTimeCalculus NativeCancelDynamicsTools

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {K O : Set (W U)} {L : W U → ℝ}

namespace OriginalSupportedAscentField
variable (A : OriginalSupportedAscentField C K O L)

/-- Both the actual modification support and the original chart balls are
excluded before invoking the old strip's exact unit-rate theorem. -/
def sweptBad : Set (W U) := A.changeSupport ∪ C.strip.closedSmallBalls

/-- Original signed time maps sweep the actual compact bad set over the
duration needed for the two native hitting-time calibrations. -/
def calibrationSweep : Set (W U) := originalSweep C (C.b-C.a) A.sweptBad

theorem sweptBad_compact : IsCompact A.sweptBad :=
  A.relative_support.1.union (isCompact_iUnion fun z => C.strip.isCompact_closedSmallBall z.1 z.2)

theorem calibrationSweep_compact : IsCompact A.calibrationSweep :=
  originalSweep_compact C _ A.sweptBad_compact

theorem changeSupport_subset_calibrationSweep : A.changeSupport ⊆ A.calibrationSweep := by
  have hab : C.a ≤ C.b := le_of_lt (C.window.2.1.trans (C.window.2.2.1.trans C.window.2.2.2.1))
  exact subset_union_left.trans (subset_originalSweep (sub_nonneg.2 hab) A.sweptBad)

/-- Differentiating the old height against this actual field off both
pieces of the bad set gives the original strip speed. -/
theorem sweptBad_exterior_unit {x : W U} (hx : S.f x ∈ Icc C.a C.b)
    (hbad : x ∉ A.sweptBad) : dfV fiveModel S.f A.field x = -1 := by
  have hsupport : x ∉ A.changeSupport := fun h => hbad (Or.inl h)
  have hballs : x ∉ C.strip.closedSmallBalls := fun h => hbad (Or.inr h)
  simp only [dfV, A.agreement x hsupport]
  exact C.strip.unit x hx (fun p hp hm =>
    C.strip.notMem_closedSmallBalls_iff.mp hballs p hp
      (C.strip.smallBall_subset_closedSmallBall p hp hm))

section
variable [T2Space P] {c : SourceData fiveModel S.f C.a C.b} (T : Transit c)

/-- Old-orbit avoidance on the exact signed interval gives comparison
through either terminal time by native ODE uniqueness. The actual
transit consequently avoids both pieces of the bad set. -/
theorem cancellationFlow_eq_original_off_calibrationSweep
    (hfield : T.cancellationField = A.field)
    {x : W U} (hx : x ∉ A.calibrationSweep) {t : ℝ}
    (ht : t ∈ Icc (-(C.b-C.a)) (C.b-C.a)) :
    T.cancellationFlow t x = C.flow.flow t x ∧ T.cancellationFlow t x ∉ A.sweptBad := by
  have hL : 0 ≤ C.b-C.a := sub_nonneg.2 c.lt.le
  let V := (A.changeSupport)ᶜ
  have hV : IsOpen V := A.relative_support.1.isClosed.isOpen_compl
  have hagree : ∀ y ∈ V, C.strip.V y = T.cancellationField y := by
    intro y hy
    rw [hfield]
    exact (A.agreement y hy).symm
  have havoid (s : ℝ) (hs : s ∈ Icc (-(C.b-C.a)) (C.b-C.a)) :
      C.flow.flow s x ∉ A.sweptBad := fun h =>
    hx (mem_originalSweep_iff.mpr ⟨s,hs,h⟩)
  have hold (s : ℝ) (hs : s ∈ Icc (-(C.b-C.a)) (C.b-C.a)) :
      C.flow.flow s x ∈ V := fun h => havoid s hs (Or.inl h)
  have hzero : C.flow.flow 0 x = T.cancellationFlow 0 x :=
    (C.flow.initial x).trans (T.cancellationFlow_zero x).symm
  have hsm := C.strip.smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have he : T.cancellationFlow t x = C.flow.flow t x := by
    by_cases hs : 0 ≤ t
    · exact integralCurve_eq_on_Icc_of_agree hsm hV hagree (C.flow.integral x)
        (T.isMIntegralCurve_cancellationFlow x) hzero
        (fun s hs => hold s ⟨(neg_nonpos.mpr hL).trans hs.1,hs.2.le⟩) t ⟨hs,ht.2⟩
    · exact integralCurve_eq_on_Icc_neg_of_agree hsm hV hagree (C.flow.integral x)
        (T.isMIntegralCurve_cancellationFlow x) hzero
        (fun s hs => hold s ⟨hs.1.le,hs.2.trans hL⟩) t ⟨ht.1,le_of_not_ge hs⟩
  exact ⟨he,he.symm ▸ havoid t ht⟩

end
end OriginalSupportedAscentField
end Poincare4D.B2S
