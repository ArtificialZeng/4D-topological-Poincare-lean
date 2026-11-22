import B2CExteriorBandR3b
import B2CExteriorPi1R3b
import B2CZeroOneNativeBirthState

noncomputable section
set_option autoImplicit false
open Set Metric TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S.ExteriorModel
open Poincare4D.B2S ZeroOne
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem center_room (s : Sphere4) :
    liftW (.inl s,(⟨1/2,by constructor <;> norm_num⟩ : unitInterval)) ∈
      originalCancellationRoom boundaryData := by
  let x := liftW (.inl s,(⟨1/2,by constructor <;> norm_num⟩ : unitInterval))
  refine ⟨?_,?_⟩
  · change x ∈ interior carrier
    rw [carrier_clopen.2.interior_eq]
    exact lift_left s _
  change x ∉ closure boundaryData.N
  have hC : closure boundaryData.N ⊆ height ⁻¹' (Iic (1/8) ∪ Ici (7/8)) :=
    closure_minimal (preimage_mono (union_subset_union Iio_subset_Iic_self Ioi_subset_Ici_self))
      ((isClosed_Iic.union isClosed_Ici).preimage height_smooth.continuous)
  intro h
  have hm := hC h
  change (1/2 : ℝ) ≤ 1/8 ∨ 7/8 ≤ (1/2 : ℝ) at hm
  norm_num at hm

theorem exterior_model_zero_one_height :
    ∃ e : PartialDiffeomorph 𝓘(ℝ,E5) nativeModel E5 MW ∞,
      Nonempty (ZeroOne.NativeBirthHeight seed e (1/4) (1/2) (3/4)) := by
  let s := Classical.choice (inferInstance : Nonempty Sphere4)
  let x := liftW (.inl s,(⟨1/2,by constructor <;> norm_num⟩ : unitInterval))
  have hx : seed.f x = 1/2 := rfl
  have hreg : ¬ IsCriticalPointAt nativeModel seed.f x := by
    intro h
    have h' : x ∈ Crit seed := ⟨lift_left s _,h⟩
    rw [seed_critical_empty] at h'
    exact h'
  have hint : nativeModel.IsInteriorPoint x := by
    apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
    change x ∉ nativeModel.boundary MW
    rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) cap]
    rintro (⟨z,hz⟩ | ⟨z,hz⟩)
    · have h : seed.f (bottom (cap : Set Base) z) = 0 := rfl
      rw [hz,hx] at h
      norm_num at h
    · have h : seed.f (top (cap : Set Base) z) = 1 := rfl
      rw [hz,hx] at h
      norm_num at h
  obtain ⟨e,he,he0,hlevel⟩ := exists_native_regular_height_chart seed x hint hreg
  have hlevel' : ∀ y ∈ e.source, seed.f (e y) = 1/2 + y 0 := by simpa only [hx] using hlevel
  obtain ⟨B⟩ := ZeroOne.exists_native_birth_height seed e he (he0.symm ▸ center_room s)
    (he0.symm ▸ hreg) (a := 1/4) (b := 3/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlevel'
  exact ⟨e,⟨B⟩⟩

/-- The counter-instance has genuinely ordered critical data with positive
index-zero count and the required literal fundamental-group condition. -/
theorem exists_ordered_exterior_zero_oneR3b :
    ∃ S : StandaloneR3b.AdmissibleState admissible, Ordered S.val ∧ 0 < countIndex S.val 0 := by
  obtain ⟨e,⟨B⟩⟩ := exterior_model_zero_one_height
  have hEmpty : oldMorseChartRegions seed = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨z,_⟩ := mem_iUnion.mp hy
    exact (show z.val ∈ (∅ : Set MW) from seed_critical_empty ▸ z.property).elim
  obtain ⟨_,T,hT,_,_⟩ := ZeroOne.exists_native_birth_state B (by rw [hEmpty]; exact disjoint_empty _)
  let p := e (Poincare4D.B2S.axis B.localBirth.r)
  let q := e (Poincare4D.B2S.axis (-B.localBirth.r))
  have hc : Crit T = {p,q} := by
    change {x | x ∈ triad.carrier ∧ IsCriticalPointAt nativeModel T.f x} = _
    rw [hT,B.critical_exact,seed_critical_empty,empty_union]
  have h₀ : Index T p = 0 := by
    change morseIndex nativeModel T.f p = 0
    rw [hT]
    exact B.low_index
  have h₁ : Index T q = 1 := by
    change morseIndex nativeModel T.f q = 1
    rw [hT]
    exact B.high_index
  have hWin (z : MW) (hz : z ∈ e '' B.localBirth.K) : T.f z ∈ Ioo (1/4 : ℝ) (3/4) := by
    rw [hT]
    obtain ⟨y,hy,rfl⟩ := hz
    exact B.new_band y (B.localBirth.inside hy)
  have hBand (z : MW) (hz : z ∈ Crit T) : T.f z ∈ Ioo admissible.δ (1-admissible.δ) := by
    rw [hc] at hz
    have hLevel : T.f z ∈ Ioo (1/4 : ℝ) (3/4) := by
      rcases hz with (rfl | rfl)
      · exact hWin _ B.low_in_support
      · exact hWin _ B.high_in_support
    change T.f z ∈ Ioo (1/8 : ℝ) (1-1/8)
    exact ⟨by linarith [hLevel.1],by linarith [hLevel.2]⟩
  refine ⟨⟨T,hBand⟩,?_,?_⟩
  · intro x hx y hy h
    rw [hc] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (lt_irrefl _ h).elim
    · rw [hT, B.low_value, B.high_value]
      linarith [pow_pos B.localBirth.positive 3]
    · rw [h₁,h₀] at h
      omega
    · exact (lt_irrefl _ h).elim
  · apply Nat.zero_lt_of_ne_zero
    intro h
    exact (b2c_countIndex_zero_iff _ _).mp h _ (hc.symm ▸ mem_insert _ _) h₀

theorem exterior_model_no_prepared_zero_oneR3b :
    ¬ StandaloneR3b.B2CPreparedZeroOneCrossingSupplyR3b admissible := by
  obtain ⟨S,ho,hpos⟩ := exists_ordered_exterior_zero_oneR3b
  exact StandaloneR3b.no_prepared_zero_one_supply_with_noncompact_exteriorR3b
    noncompact_exterior exterior_product_pi1R3b S ho hpos

end Poincare4D.B2S.ExteriorModel
