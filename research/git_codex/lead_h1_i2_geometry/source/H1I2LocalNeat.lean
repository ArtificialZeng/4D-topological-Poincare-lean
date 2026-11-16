import H1I2LocalRetract
import H1I2EndpointCollars
import HLFMain
noncomputable section
set_option autoImplicit false
open Set Function Topology Filter TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem ambient_locallyPathConnected : LocallyPathConnectedSpace (W U) := by
  letI : LocallyPathConnectedSpace P := ChartedSpace.locallyPathConnectedSpace Euclidean4 P
  letI : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  exact (CappedBoundary.cappedOpen U).isOpen.locallyPathConnectedSpace

/-- The accepted level flow, with a clamped time, retracts an open neighbourhood
onto the neat tail locally, fixing every old-tail point in its source. -/
theorem neat_hasLocalRetraction {X : Set (W U)} (N : NeatFrontier U X) :
    HasLocalRetraction X := by
  intro a
  by_cases hi : a.val ∈ interior X
  · refine ⟨interior X, isOpen_interior, hi,
      fun x => ⟨x.val, interior_subset x.property⟩, ?_, ?_⟩
    · exact continuous_subtype_val.subtype_mk _
    · intro x hx; rfl
  have hfront : a.val ∈ frontier X := ⟨subset_closure a.property, hi⟩
  have hlevel : N.ρ a.val = N.c := by rwa [neat_frontier_eq N] at hfront
  obtain ⟨R, hR, haR, ε, hε, ⟨C⟩⟩ :=
    hcCompactLevelCollarsTarget_holds X N {a.val} isCompact_singleton
      (by
        intro w hw
        have he : w = a.val := mem_singleton_iff.mp hw
        subst w
        exact hlevel)
  let O : Set (W U) := R ∩ {w | |N.c - N.ρ w| < ε}
  have hO : IsOpen O := hR.inter
    (isOpen_lt (continuous_const.sub N.smooth.continuous).abs continuous_const)
  have haO : a.val ∈ O := ⟨haR (by simp), by simp [hlevel, hε]⟩
  let clock : O → ℝ := fun w => max (N.c - N.ρ w.val) 0
  have ht : Continuous clock :=
    (continuous_const.sub (N.smooth.continuous.comp continuous_subtype_val)).max continuous_const
  have htime (w : O) : clock w ∈ Ioo (-ε) ε := by
    have hb : |N.c - N.ρ w.val| < ε := w.property.2
    constructor
    · exact lt_of_lt_of_le (neg_neg_of_pos hε) (le_max_right _ _)
    · exact max_lt_iff.mpr ⟨(le_abs_self _).trans_lt hb, hε⟩
  let f : O → W U := fun w => C.fflow (w.val, clock w)
  have hf : Continuous f := C.fflow_smooth.continuousOn.comp_continuous
    (continuous_subtype_val.prodMk ht) (fun w => ⟨w.property.1, htime w⟩)
  have hfX (w : O) : f w ∈ X := by
    have hh := C.fflow_level w.val w.property.1 (clock w) (htime w)
    have hge : N.c ≤ N.ρ (f w) := by
      change N.c ≤ N.ρ (C.fflow (w.val, clock w))
      rw [hh]
      have hm := le_max_left (N.c - N.ρ w.val) 0
      change N.c ≤ N.ρ w.val + max (N.c - N.ρ w.val) 0
      linarith
    exact (Set.ext_iff.mp N.eq (f w)).mpr hge
  refine ⟨O, hO, haO, fun w => ⟨f w, hfX w⟩, hf.subtype_mk _, ?_⟩
  intro w hwX
  have hrho : N.c ≤ N.ρ w.val := (Set.ext_iff.mp N.eq w.val).mp hwX
  have hc : clock w = 0 := max_eq_right (sub_nonpos.mpr hrho)
  change C.fflow (w.val, clock w) = w.val
  rw [hc]
  exact C.fflow_zero w.val w.property.1

theorem neat_locallyPathConnected {X : Set (W U)} (N : NeatFrontier U X) :
    LocallyPathConnectedSpace X := by
  letI := ambient_locallyPathConnected (U := U)
  exact locallyPathConnected_of_localRetraction (neat_hasLocalRetraction N)
end Poincare4D.H1.Handle.H1I2
