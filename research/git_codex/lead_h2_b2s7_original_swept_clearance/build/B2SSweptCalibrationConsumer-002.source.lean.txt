import B2SSweptCalibration
import NativeCancelChosenTransit

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap NativeCancelTimeCalculus
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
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

/-- The one compact actual swept support and its open seed neighborhood. -/
theorem exists_original_compact_swept_support (X : OneCrossing C) {L : ℝ} (hL : 0 ≤ L)
    (hclear : closure (range X.gamma) ⊆ interior Z.carrier \ closure D.N) :
    ∃ O K : Set (W U), IsOpen O ∧ closure (range X.gamma) ⊆ O ∧ IsCompact (closure O) ∧
      K = originalSweep C L (closure O) ∧ IsCompact K ∧
      K ⊆ interior Z.carrier \ closure D.N ∧
      (∀ x ∈ K, nativeModel.IsInteriorPoint x) := by
  obtain ⟨R⟩ := exists_originalSweptRoom X hL hclear
  exact ⟨R.O, originalSweep C L (closure R.O), R.open_O, R.orbit_in, R.compact_closure,
    rfl, originalSweptRoom_support_compact R, R.sweep_in, R.sweep_interior⟩

/-- A longer granted finite room serves the exact strip-width read with the
same neighborhood and the smaller time interval. -/
def stripWidthRoom_of_bounded_room {L : ℝ}
    (R : OriginalSweptRoom X L) (hL : C.b - C.a ≤ L) :
    OriginalSweptRoom X (C.b - C.a) := by
  have hs : originalSweep C (C.b - C.a) (closure R.O) ⊆ originalSweep C L (closure R.O) :=
    image_mono (prod_mono_left (Icc_subset_Icc (neg_le_neg hL) hL))
  exact ⟨sub_nonneg.mpr
      ((C.window.2.1.trans C.window.2.2.1).trans C.window.2.2.2.1).le,
    R.O, R.open_O, R.orbit_in, R.compact_closure, hs.trans R.sweep_in,
    fun x hx => R.sweep_interior x (hs hx)⟩

/-- A real canonical chosen transit supplies the calibration directly when
its exact bad set is contained in the selected room. -/
theorem canonical_sweptCalibration (R : OriginalSweptRoom X (C.b - C.a))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.f) {ε : ℝ} (hε : 0 < ε)
    (hchart : ∀ r hr, (C.strip.chart r hr).r₀ ^ 2 < 2 * ε ∧ 8 * ε < C.strip.rm r hr ^ 2)
    (hlt : S.f C.p + 2 * ε < S.f C.q)
    (B : CanonicalBufferCone C.strip C.flow hp hq ε)
    (N : NativeFullCancelConsts B.data B.σ ε)
    (G : NativeGood B N hg hε hchart hlt)
    (Φ : Flow ℝ (W U)) :
    let k := GoodCancelConsts.parameters B N hg hε hchart hlt
    (∀ x, IsMIntegralCurve (fun t => Φ t x) k.field) →
    NativeCancelInteriorBadSet.badSet k ⊆ R.O →
    ∃ (c : SourceData fiveModel S.f C.a C.b) (tr : Transit c),
      tr.cancellationField = k.field ∧ tr.cancellationFlow = Φ ∧
        OriginalSweptCalibration R k tr := by
  intro k hcurve hB
  obtain ⟨c, tr, hfield, hflow⟩ := NativeCancelChosenTransit.nativeChosenTransitTarget_holds
    C.strip C.flow hg hp hq hε hchart hlt B N G Φ hcurve
  exact ⟨c, tr, hfield, hflow, sweptCalibration_of_badSet_subset k tr hfield R hB⟩

omit [T2Space P] in
/-- The existing calibrated no-change facts assemble the original Changes
relation for a supplied resulting state, with the exact off-support match
between the original strip field and the state field. -/
theorem changes_of_originalSweptCalibration
    {k : NativeCancelFieldAssembly.Parameters C.strip C.flow hp hq}
    {c : SourceData fiveModel S.f C.a C.b} {tr : Transit c}
    {R : OriginalSweptRoom X (C.b - C.a)} (H : OriginalSweptCalibration R k tr)
    (T : MorseState D) (hf : T.f = NativeRelativeCancelTransit.calibrated tr)
    (hV : T.V = k.field)
    (hmatch : ∀ x ∉ originalSweep C (C.b - C.a) (NativeCancelInteriorBadSet.badSet k),
      C.strip.V x = S.V x) :
    Changes S T := by
  obtain ⟨K, hK, _, hs, _, _, heq, hv, _⟩ := H
  refine ⟨K, hs, ?_, ?_⟩
  · rw [hf]
    exact heq
  · intro x hx
    rw [hV]
    exact (hv x hx).trans (hmatch x (hK ▸ hx))

end Poincare4D.B2S
