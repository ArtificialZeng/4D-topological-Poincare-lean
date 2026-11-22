import B2CProductZeroOneExerciseR3b
import B2CBandedSeedHeightR3b

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts ZeroOne
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance : IsManifold fiveModel ∞ ProductNativeR3b := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ ProductNativeR3b
  infer_instance

/-- A genuine two-critical height exercises the seed-height input. -/
theorem exists_product_banded_seed_height_with_critical_pointsR3b :
    ∃ (M : B2CBandedSeedHeightR3b compactProductInputR3b) (p q : ProductNativeR3b),
      p ≠ q ∧ {x | x ∈ productTriadR2.carrier ∧ IsCriticalPointAt nativeModel M.f x} = {p,q} ∧
        B2S1R3b compactProductInputR3b := by
  obtain ⟨B⟩ := exists_product_zero_one_born_state
  have hCrit : {x | x ∈ productTriadR2.carrier ∧ IsCriticalPointAt nativeModel B.birth.f x} =
      {B.p,B.q} := by
    rw [← B.height]
    exact B.critical
  let K := B.e '' B.birth.localBirth.K
  let M : B2CBandedSeedHeightR3b compactProductInputR3b := {
    f := B.birth.f
    smooth := B.birth.smooth
    range := B.birth.range
    K := K
    compact := B.birth.support.1
    clear := (image_mono B.birth.localBirth.inside).trans B.birth.ball_inside
    physical := by
      rintro _ ⟨y,hy,rfl⟩
      exact product_window_nativeInterior productSeedR2
        (Ioo_subset_Icc_self (B.birth.old_band y (B.birth.localBirth.inside hy)))
    eq_off := fun _ hx => (B.birth.germ_off _ hx).eq_of_nhds
    descent_off := fun x _ _ => productDescentR2 x
    finite := by rw [hCrit]; exact (finite_singleton _).insert _
    critical_in := by
      intro x hx hc
      have h : x ∈ ({B.p,B.q} : Set ProductNativeR3b) := hCrit ▸ ⟨hx,hc⟩
      rcases h with rfl | rfl
      · exact B.birth.low_in_support
      · exact B.birth.high_in_support
    nondegenerate := B.birth.nondegenerate
    middle := by
      intro x hx hc
      rw [← B.height] at hc ⊢
      exact B.T.property x ⟨hx,hc⟩ }
  let : CompactSpace ProductNativeR3b := ⟨productTriadR2.compact⟩
  exact ⟨M,B.p,B.q,B.p_distinct_q,hCrit,b2s1R3b_of_banded_seed_height M⟩

end Poincare4D.B2S.StandaloneR3b
