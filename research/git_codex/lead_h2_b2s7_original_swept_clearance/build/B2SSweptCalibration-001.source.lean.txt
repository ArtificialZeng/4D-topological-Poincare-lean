import B2SSweptClearance
import NativeCancelDynamicsTools

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap NativeCancelTimeCalculus NativeCancelDynamicsTools
open NativeCancelInteriorBadSet
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {X : OneCrossing C}
  {hp : C.p ∈ ({C.p,C.q} : Finset (W U))} {hq : C.q ∈ ({C.p,C.q} : Finset (W U))}
  (k : NativeCancelFieldAssembly.Parameters C.strip C.flow hp hq)

omit [T2Space P] in
/-- Containment of the actual bad set is exactly containment of the carrier
and both already fixed chart balls. -/
theorem original_badSet_subset_iff {O : Set (W U)} :
    badSet k ⊆ O ↔
      k.carrier ⊆ O ∧ C.strip.closedSmallBall C.p hp ⊆ O ∧ C.strip.closedSmallBall C.q hq ⊆ O := by
  change ((k.carrier ∪ C.strip.closedSmallBall C.p hp) ∪ C.strip.closedSmallBall C.q hq) ⊆ O ↔ _
  simp only [union_subset_iff, and_assoc]

omit [T2Space P] in
/-- By time reversal, the exact source support of bounded-time visits to
a set is its symmetric sweep by the original flow. -/
theorem mem_originalSweep_iff {L : ℝ} {B : Set (W U)} {x : W U} :
    x ∈ originalSweep C L B ↔ ∃ t ∈ Icc (-L) L, C.flow.flow t x ∈ B := by
  constructor
  · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
    refine ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    rwa [C.flow.flow_neg_flow]
  · rintro ⟨t, ht, hx⟩
    exact ⟨(-t, C.flow.flow t x), ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, hx⟩,
      C.flow.flow_neg_flow x t⟩

variable {c : SourceData fiveModel S.f C.a C.b} (tr : Transit c)
  (hfield : tr.cancellationField = k.field)

include hfield in
/-- Away from the exact original finite sweep of the bad set, both
time directions of the native cancellation flow agree with the
original trajectory. -/
theorem cancellationFlow_eq_original_off_sweep {L : ℝ} (hL : 0 ≤ L) {x : W U}
    (hx : x ∉ originalSweep C L (badSet k)) {t : ℝ} (ht : t ∈ Icc (-L) L) :
    tr.cancellationFlow t x = C.flow.flow t x := by
  let V := (badSet k)ᶜ
  have hV : IsOpen V := (isClosed_badSet k).isOpen_compl
  have hagree : ∀ y ∈ V, C.strip.V y = tr.cancellationField y := by
    intro y hy
    rw [hfield, k.field_eq_old_of_notMem (fun hm => hy (carrier_subset_badSet k hm))]
  have havoid (s : ℝ) (hs : s ∈ Icc (-L) L) : C.flow.flow s x ∈ V :=
    fun h => hx (mem_originalSweep_iff.mpr ⟨s, hs, h⟩)
  have hzero : C.flow.flow 0 x = tr.cancellationFlow 0 x :=
    (C.flow.initial x).trans (tr.cancellationFlow_zero x).symm
  have hsm := C.strip.smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  by_cases h₀ : 0 ≤ t
  · exact integralCurve_eq_on_Icc_of_agree hsm hV hagree (C.flow.integral x)
      (tr.isMIntegralCurve_cancellationFlow x) hzero
      (fun s hs => havoid s ⟨(neg_nonpos.mpr hL).trans hs.1, hs.2.le⟩) t ⟨h₀, ht.2⟩
  · exact integralCurve_eq_on_Icc_neg_of_agree hsm hV hagree (C.flow.integral x)
      (tr.isMIntegralCurve_cancellationFlow x) hzero
      (fun s hs => havoid s ⟨hs.1.le, hs.2.trans hL⟩) t ⟨ht.1, le_of_not_ge h₀⟩

include hfield in
/-- Localization of the actual calibrated function at the exact strip width.
The one residual geometric premise places this supplied bad set in the
selected neighborhood. -/
theorem sweptCalibration_of_badSet_subset
    (R : OriginalSweptRoom X (C.b - C.a)) (hB : badSet k ⊆ R.O) :
    OriginalSweptCalibration R k tr := by
  let K := originalSweep C (C.b - C.a) (badSet k)
  have hKc : IsCompact K := originalSweep_compact C _ (isCompact_badSet k)
  have hKsub : K ⊆ originalSweep C (C.b - C.a) (closure R.O) :=
    originalSweep_mono (hB.trans subset_closure)
  have hKroom : K ⊆ originalCancellationRoom D := hKsub.trans R.sweep_in
  have hKsupport : InteriorSupport Z D K :=
    ⟨hKc, fun _ hx => ⟨(hKroom hx).1, fun hn => (hKroom hx).2 (subset_closure hn)⟩⟩
  have hunit : ∀ z, S.f z ∈ Icc C.a C.b → z ∉ badSet k →
      dfV fiveModel S.f tr.cancellationField z = -1 := by
    intro z hz hn
    rw [hfield]
    exact dfV_eq_neg_one_of_notMem_badSet k hz hn
  have hheight : EqOn (NativeRelativeCancelTransit.calibrated tr) S.f Kᶜ := by
    intro x hx
    apply NativeAvoidingTransit.calibrated_eq_of_finite_avoidance tr (badSet k) hunit
    intro t ht
    rw [cancellationFlow_eq_original_off_sweep k tr hfield R.L_nonneg hx ht]
    exact fun h => hx (mem_originalSweep_iff.mpr ⟨t, ht, h⟩)
  have hfield' (x : W U) (hx : x ∉ K) : k.field x = C.strip.V x :=
    k.field_eq_old_of_notMem (fun h => hx (subset_originalSweep R.L_nonneg _
      (carrier_subset_badSet k h)))
  have hopen : IsOpen Kᶜ := hKc.isClosed.isOpen_compl
  refine ⟨K, rfl, hKsub, hKsupport, hKroom, fun x hx => R.sweep_interior x (hKsub hx),
    hheight, hfield', Kᶜ, hopen, ?_, ?_⟩
  · exact fun _ hx hn => (hKroom hn).2 hx
  · exact fun x hx => eventuallyEq_of_mem (hopen.mem_nhds hx) hheight

end Poincare4D.B2S
