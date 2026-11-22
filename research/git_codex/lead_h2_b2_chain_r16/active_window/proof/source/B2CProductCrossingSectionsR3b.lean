import B2CProductAxisLimitsR3b
import B2CProductConnectingUniquenessR3b
import B2CClearanceR3b

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Topology Classical
namespace Poincare4D.B2S
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {B : B2CProductBornStateR3b} (G : B2CProductCubicStripR3b B)

abbrev productBornPairR3b : NativePair B.T.val := B.nativePair G.strip G.flow

/-- The two local same-level sections for the constructed product orbit.
Their signed limits are for the same complete native strip. -/
structure B2CProductCrossingSectionsR3b where
  u : (Fin (Index B.T.val (productBornPairR3b G).q - 1) → ℝ) → ProductNativeR3b
  v : (Fin (5 - Index B.T.val (productBornPairR3b G).p - 1) → ℝ) → ProductNativeR3b
  u_smooth : ContMDiff 𝓘(ℝ, Fin (Index B.T.val (productBornPairR3b G).q - 1) → ℝ)
    nativeModel ∞ u
  v_smooth : ContMDiff 𝓘(ℝ, Fin (5 - Index B.T.val (productBornPairR3b G).p - 1) → ℝ)
    nativeModel ∞ v
  u_zero : u 0 = G.gamma 0
  v_zero : v 0 = G.gamma 0
  u_level : ∀ z ∈ ball 0 1, B.T.val.f (u z) = B.T.val.f (G.gamma 0)
  v_level : ∀ z ∈ ball 0 1, B.T.val.f (v z) = B.T.val.f (G.gamma 0)
  u_limit : ∀ z ∈ ball 0 1, Tendsto (fun t => G.flow.flow t (u z)) atBot (𝓝 B.q)
  v_limit : ∀ z ∈ ball 0 1, Tendsto (fun t => G.flow.flow t (v z)) atTop (𝓝 B.p)
  u_immersion : Function.Injective
    (mfderiv 𝓘(ℝ,Fin (Index B.T.val (productBornPairR3b G).q - 1) → ℝ) nativeModel u 0)
  v_immersion : Function.Injective
    (mfderiv 𝓘(ℝ,Fin (5 - Index B.T.val (productBornPairR3b G).p - 1) → ℝ) nativeModel v 0)
  transverse : LinearMap.range
      (mfderiv 𝓘(ℝ,Fin (Index B.T.val (productBornPairR3b G).q - 1) → ℝ) nativeModel u 0).toLinearMap ⊔
    LinearMap.range
      (mfderiv 𝓘(ℝ,Fin (5 - Index B.T.val (productBornPairR3b G).p - 1) → ℝ) nativeModel v 0).toLinearMap =
    LinearMap.ker (mfderiv nativeModel 𝓘(ℝ,ℝ) B.T.val.f (G.gamma 0)).toLinearMap

/-- The orbit, its uniqueness, and exact critical locus come from the
constructed strip. Only the two same-level sections enter this adapter. -/
def product_crossing_of_sectionsR3b (R : B2CProductCrossingSectionsR3b G) :
    OneCrossing (productBornPairR3b G) where
  gamma := G.gamma
  orbit := G.gamma_orbit
  lower_limit := G.gamma_limits.1
  upper_limit := G.gamma_limits.2
  in_tube := by
    rintro _ ⟨t,rfl⟩
    change B.T.val.f (G.gamma t) ∈ Icc productBirthOuterA productBirthOuterB
    rw [(G.gamma_read_axis t).2]
    exact Ioo_subset_Icc_self (B.born_points_in_band
      (B.openBox_sub (B.center_in (Ioo_subset_Icc_self (G.gamma_read_axis t).1))))
  unique := fun _ hp hq => G.connecting_unique hp hq
  critical_exact := by
    intro x _
    have h : IsCriticalPointAt nativeModel B.T.val.f x ↔ x ∈ Crit B.T.val :=
      ⟨fun h => ⟨mem_univ x,h⟩,fun h => h.2⟩
    rw [h,B.critical]
    rfl
  u := R.u
  v := R.v
  u_smooth := R.u_smooth
  v_smooth := R.v_smooth
  u_zero := R.u_zero
  v_zero := R.v_zero
  u_level := R.u_level
  v_level := R.v_level
  u_limit := R.u_limit
  v_limit := R.v_limit
  u_immersion := R.u_immersion
  v_immersion := R.v_immersion
  transverse := R.transverse

theorem product_cancellation_of_sectionsR3b (R : B2CProductCrossingSectionsR3b G) :
    ∃ T : AdmissibleState compactProductA3b, Changes B.T.val T.val ∧ Crit T.val = ∅ := by
  obtain ⟨T,ht,hc,hi⟩ := b2s7R3b_holds compactProductA3b B.T (productBornPairR3b G)
    (B.active_pair_strip G.strip G.flow) (product_crossing_of_sectionsR3b G R)
  refine ⟨T,ht,?_⟩
  rw [hc,B.critical]
  exact Set.sdiff_self

end Poincare4D.B2S
