import I5XInteriorFill
import H1I2LocalNeat

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem exists_frontier_retract_neighborhood {X : Set (W U)} (N : NeatFrontier U X)
    (hK : IsCompact (frontier X)) :
    ∃ O : Set (W U), IsOpen O ∧ frontier X ⊆ O ∧
    ∃ r : C(O, frontier X),
      (∀ x : O, x.val ∈ frontier X → (r x).val = x.val) ∧
      ∀ x : O, x.val ∈ interiorStratum U → (r x).val ∈ interiorStratum U := by
  obtain ⟨R, hR, hKR, ε, hε, ⟨C⟩⟩ :=
    hcCompactLevelCollarsTarget_holds X N (frontier X) hK N.frontier_subset
  let O : Set (W U) := R ∩ {w | |N.c - N.ρ w| < ε}
  have hO : IsOpen O := hR.inter
    (isOpen_lt (continuous_const.sub N.smooth.continuous).abs continuous_const)
  have hcontains : frontier X ⊆ O := by
    intro w hw
    refine ⟨hKR hw, ?_⟩
    change |N.c - N.ρ w| < ε
    rw [show N.ρ w = N.c from N.frontier_subset hw, sub_self, abs_zero]
    exact hε
  let clock : O → ℝ := fun w => N.c - N.ρ w.val
  have ht : Continuous clock := continuous_const.sub (N.smooth.continuous.comp continuous_subtype_val)
  have htime (w : O) : clock w ∈ Ioo (-ε) ε := abs_lt.mp w.property.2
  let f : O → W U := fun w => C.fflow (w.val, clock w)
  have hf : Continuous f := C.fflow_smooth.continuousOn.comp_continuous
    (continuous_subtype_val.prodMk ht) (fun w => ⟨w.property.1, htime w⟩)
  have hfX (w : O) : f w ∈ frontier X := by
    rw [neat_frontier_eq N]
    change N.ρ (C.fflow (w.val, clock w)) = N.c
    rw [C.fflow_level w.val w.property.1 (clock w) (htime w)]
    simp [clock]
  refine ⟨O, hO, hcontains, ⟨fun w => ⟨f w, hfX w⟩, hf.subtype_mk _⟩, ?_, ?_⟩
  · intro w hw
    change C.fflow (w.val, clock w) = w.val
    have hzero : clock w = 0 := sub_eq_zero.mpr (N.frontier_subset hw).symm
    rw [hzero, C.fflow_zero w.val w.property.1]
  · intro w hw
    change f w ∉ range (bottom (U : Set P)) ∪ range (top (U : Set P))
    rintro (hb | htop)
    · exact hw (Or.inl ((C.fflow_strata w.val w.property.1 (clock w) (htime w) .bottom).mp hb))
    · exact hw (Or.inr ((C.fflow_strata w.val w.property.1 (clock w) (htime w) .top).mp htop))

theorem frontier_locallyPathConnected_of_compact {X : Set (W U)}
    (N : NeatFrontier U X) (hK : IsCompact (frontier X)) :
    LocallyPathConnectedSpace (frontier X) := by
  let := H1I2.ambient_locallyPathConnected (U := U)
  obtain ⟨O, hO, hFO, r, hr, _⟩ := exists_frontier_retract_neighborhood N hK
  exact H1I2.locallyPathConnected_of_localRetraction
    (fun a => ⟨O, hO, hFO a.property, r, r.continuous, hr⟩)

/-- The entire compact neat frontier can push into its own interior stratum. -/
theorem exists_frontier_interior_homotopy {X : Set (W U)} (N : NeatFrontier U X)
    (hK : IsCompact (frontier X)) :
    ∃ e : C(frontier X, frontier X),
      Nonempty ((ContinuousMap.id (frontier X)).Homotopy e) ∧
      ∀ x, (e x).val ∈ interiorStratum U := by
  letI : CompactSpace (frontier X) := isCompact_iff_compactSpace.mp hK
  obtain ⟨O, hO, hFO, r, hfix, hstr⟩ := exists_frontier_retract_neighborhood N hK
  let f : C(frontier X, W U) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨F, hzero, hF, hI⟩ :=
    exists_interior_push_in_neighborhood hO f (fun x => hFO x.property)
  let G : C(unitInterval × (frontier X), frontier X) :=
    r.comp ⟨fun z => ⟨F z, hF z⟩, F.continuous.subtype_mk _⟩
  let e : C(frontier X, frontier X) := G.comp
    ⟨fun x => (1, x), continuous_const.prodMk continuous_id⟩
  let H : (ContinuousMap.id (frontier X)).Homotopy e :=
    { toFun := G
      continuous_toFun := G.continuous
      map_zero_left := by
        intro x
        apply Subtype.ext
        change (r ⟨F (0, x), hF (0, x)⟩).val = x.val
        have hx : F (0, x) ∈ frontier X := by
          rw [hzero]
          exact x.property
        exact (hfix ⟨F (0, x), hF (0, x)⟩ hx).trans (hzero x)
      map_one_left := fun _ => rfl }
  exact ⟨e, ⟨H⟩, fun x => hstr ⟨F (1, x), hF (1, x)⟩ (hI x)⟩

end Poincare4D.H1.Handle.I5X
