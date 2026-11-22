import B2CPreparedZeroOneR3b
import B2CReferenceAmbientBandR3

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace Filter
open scoped Manifold ContDiff Topology Classical
namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z} {A : AdmissibleInputR3 D}

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

/-- The frozen ambient strip forces a compact ambient height band,
including the portion outside the carrier. -/
theorem native_pair_forces_compact_ambient_bandR3b {S : MorseState D} (C : NativePair S) :
    IsCompact (S.f ⁻¹' Icc C.a C.b) := by
  classical
  have hCover : S.f ⁻¹' Icc C.a C.b ⊆ tsupport C.strip.V ∪ {C.p,C.q} := by
    intro x hx
    by_contra! hn
    have hpair : x ∉ ({C.p,C.q} : Finset (W U)) := by
      intro h
      apply hn
      exact Or.inr (by simpa only [Finset.mem_insert, Finset.mem_singleton, mem_insert_iff,
        mem_singleton_iff] using h)
    have hz : C.strip.V x = 0 := by
      by_contra! hv
      exact hn (Or.inl (subset_tsupport C.strip.V hv))
    have hd := C.strip.neg x hx hpair
    let df : TangentSpace fiveModel x →L[ℝ] ℝ := mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x
    change df (C.strip.V x) < (0 : ℝ) at hd
    rw [hz,map_zero] at hd
    exact (lt_irrefl _ hd)
  exact (C.strip.compact.union (isCompact_singleton.union isCompact_singleton)).of_isClosed_subset
    (isClosed_Icc.preimage S.smooth.continuous) hCover

/-- Each middle interval is seen outside the carrier arbitrarily far
from any given compact set. This concerns only the prescribed reference. -/
def B2CNoncompactExteriorBandsR3b (A : AdmissibleInputR3 D) : Prop :=
  ∀ a b, A.δ < a → a < b → b < 1-A.δ →
    ∀ K : Set (W U), IsCompact K →
      ∃ x : W U, x ∉ Z.carrier ∧ x ∉ K ∧ D.base x ∈ Icc a b

theorem no_active_pair_of_noncompact_exterior_bandsR3b
    (H : B2CNoncompactExteriorBandsR3b A) (S : MorseState D)
    (C : NativePair S) :
    ¬ B2CActiveStripBand A S C.strip := by
  intro Hactive
  have hLt := C.window.2.1.trans (C.window.2.2.1.trans C.window.2.2.2.1)
  obtain ⟨x,hx,hNo,hHeight⟩ := H C.a C.b Hactive.a_in hLt Hactive.b_in
    (S.f ⁻¹' Icc C.a C.b) (native_pair_forces_compact_ambient_bandR3b C)
  apply hNo
  change S.f x ∈ Icc C.a C.b
  rw [(state_reference_exterior_germ S hx).eq_of_nhds]
  exact hHeight

theorem no_prepared_zero_one_supply_with_noncompact_exteriorR3b
    (H : B2CNoncompactExteriorBandsR3b A) (hπ : Pi1Data Z) (S : AdmissibleState A)
    (hO : Ordered S.val) (hPos : 0 < countIndex S.val 0) :
    ¬ B2CPreparedZeroOneCrossingSupplyR3b A := by
  intro supply
  obtain ⟨T,_,_,_,C,_,hC,_⟩ := supply hπ S hO hPos
  exact no_active_pair_of_noncompact_exterior_bandsR3b H T.val C hC

end Poincare4D.B2S.StandaloneR3b
