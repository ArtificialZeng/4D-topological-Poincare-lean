import A2XLayout

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.A2X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5 H2F
open DifferentialGeometry.Topology

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {w : Windows O} {i : ℕ}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

namespace FittedPatches

variable (D : FittedPatches w i)

/-- The inner face of each of the three upper collared footprints meets
the pushed Q at its literal collar image. -/
theorem upper_joins_Q {B : Set (P ⊕ U)} {hc : IsCompact B}
    (hB : B ⊆ D.yToward ∪ D.qAway ∪ D.qToward) (hfm : w.first i ≤ w.middle i) :
    (D.triad B hc).upper ⊆ range (D.Qimage hfm) := by
  rintro _ ⟨⟨m,a⟩,⟨hm,ha⟩,rfl⟩
  have he : a = D.depth := ha
  subst a
  have h0 : (collarZero : ℝ) < D.upperClearance := D.upperClearance_pos
  have hx : foot U m ∈ w.Q i := D.upper_contained m (hB hm) collarZero h0
  refine ⟨⟨foot U m,hx⟩,?_⟩
  exact D.track_at_foot (forward_Q_in_whole i hfm hx)

/-- The away slab has an inner face resident on the actual pushed Y. -/
theorem yAway_joins_Y (hmf : w.middle i ≤ w.finish i) :
    ((D.Yslabs.away).upper ∩ range (D.Yimage hmf)).Nonempty := by
  obtain ⟨m,hm,hx⟩ := D.yAway_resident
  refine ⟨(boundaryCollar U).map (m,D.depth),
    ⟨(m,D.depth),⟨interior_subset hm,rfl⟩,rfl⟩,⟨⟨foot U m,hx⟩,?_⟩⟩
  exact D.track_at_foot (forward_Y_in_whole i hmf hx)

end FittedPatches

/-- A2 uses carrier identities. Later markings on the same carriers and
the later B/X choices retain exactly the same collar, slabs and push. -/
theorem actualA2_of_carriers (h : E1SelectionR2 w) (L : Layout w)
    (hcar : ∀ i,
      (L.Yplus i).carrier = ((a2Layout h).Yplus i).carrier ∧
      (L.Qplus i).carrier = ((a2Layout h).Qplus i).carrier ∧
      (L.Z i).carrier = ((a2Layout h).Z i).carrier) :
    A2TargetR2 L (actualSlabLayout h L) (actualSlabPush h L) := by
  refine ⟨⟨1, ?_⟩, ?_⟩
  · apply (fittedAt h 1).yAway_adds
    rw [← first_zero_of_e1R2 h]
    exact e1_first_strict h.1 (show 0 < 1 by decide)
  intro i
  let D := fittedAt h i
  have hyl := D.footprint_on (hc := D.yAway_compact) D.yAway_side
  have hyu := D.footprint_on (hc := D.yToward_compact) D.yToward_side
  have hql := D.footprint_on (hc := D.qAway_compact) D.qAway_side
  have hqu := D.footprint_on (hc := D.qToward_compact) D.qToward_side
  rw [lowerSide_eq] at hyl
  rw [upperSide_eq] at hyu hql hqu
  refine ⟨?_,?_,?_,D.avoids_slab_interiors,D.yToward_in_Q,hyl,hyu,hql,hqu⟩
  · rw [(hcar i).1, actualSlabPush_Ymap]
    exact D.Yplus_carrier (h.1.2.2.1 i).2.1.le
  · rw [(hcar i).2.1, actualSlabPush_Qmap]
    exact D.Qplus_carrier (h.1.2.2.1 i).1.le
  · rw [(hcar i).2.2]
    exact D.Z_carrier

/-- T3. The frozen global A2 conclusion on the literal selected windows. -/
theorem actualA2_holds (h : E1SelectionR2 w) :
    A2TargetR2 (a2Layout h) (actualSlabLayout h (a2Layout h)) (actualSlabPush h (a2Layout h)) :=
  actualA2_of_carriers h _ (fun _ => ⟨rfl,rfl,rfl⟩)

/-- Non-vacuity and assembly on each actual anchored output. The window
choice is the accepted arithmetic supplier. -/
theorem actualA2_at (O : AnchoredOutput seed) :
    ∃ w : Windows O, E1SelectionR2 w ∧ H6ConsecutiveWindows w ∧
      ∃ (L : Layout w) (S : SlabLayout L) (E : ∀ i, SlabPushR2 S i),
        S.collar = boundaryCollar U ∧ A2TargetR2 L S E := by
  obtain ⟨w,hw,hadj⟩ := e1R2_arithmetic_exists O
  exact ⟨w,hw,hadj,a2Layout hw,actualSlabLayout hw (a2Layout hw),
    actualSlabPush hw (a2Layout hw),rfl,actualA2_holds hw⟩

end Poincare4D.A2X
