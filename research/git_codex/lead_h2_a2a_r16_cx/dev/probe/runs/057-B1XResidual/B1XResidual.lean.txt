import B1XFaceDomains

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.B1X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5 H2F
open DifferentialGeometry.Topology A2X B2S

section Region

variable {P : Type} [TopologicalSpace P] {U : Opens P} {Z : RelTriad U}
  {F : Set (W U)} {hF : F ⊆ Z.carrier}

def markedFaceDomain {X : Type} [TopologicalSpace X] (f : C(X,Z.carrier)) : Set Z.carrier :=
  range (inc F Z.carrier hF) ∪ range f

/-- Restriction of a corner deformation to any smaller domain still
containing the full target face. -/
def restrictCorner (R : CornerRetractionR2 Z F hF) (D : Set Z.carrier)
    (hD : D ⊆ R.region) (hface : range (inc F Z.carrier hF) ⊆ D) :
    CornerRetractionR2 Z F hF where
  region := D
  contains := fun x _ => hface (mem_range_self x)
  retract := R.retract.comp (inc D R.region hD)
  fixes x := R.fixes x
  deform := R.deform.compContinuousMap (inc D R.region hD)

theorem fullDomain_of_included {X : Type} [TopologicalSpace X]
    (f : C(X,Z.carrier)) (R : CornerRetractionR2 Z F hF)
    (hr : range f ⊆ R.region) :
    ∃ R' : CornerRetractionR2 Z F hF, R'.region = markedFaceDomain (hF := hF) f := by
  have hf : range (inc F Z.carrier hF) ⊆ R.region := by
    rintro _ ⟨x,rfl⟩
    exact R.contains (mem_univ x)
  exact ⟨restrictCorner R _ (union_subset hf hr) subset_union_left,rfl⟩

end Region

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {w : Windows O}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable (h : E1SelectionR2 w) (i : ℕ)

abbrev actualLowerRegion : Set ((a2Layout h).Yplus i).carrier :=
  markedFaceDomain (hF := ((a2Layout h).Yplus i).lower_in) (actualLowerPushed h i)

abbrev actualUpperRegion : Set ((a2Layout h).Yplus i).carrier :=
  markedFaceDomain (hF := ((a2Layout h).Yplus i).upper_in) (actualUpperPushed h i)

include h in
theorem actual_raw_faces_nonempty :
    (w.Ylower i).Nonempty ∧ (w.Yupper i).Nonempty := by
  have hh := (h.1.2.2.1 i).1
  obtain ⟨p,hps,hp⟩ := side_meets_open_shell O (lowerSide w i) hh
  obtain ⟨q,hqs,hq⟩ := side_meets_open_shell O (upperSide w i) hh
  rw [lowerSide_eq] at hps
  rw [upperSide_eq] at hqs
  exact ⟨⟨p,Or.inl ⟨⟨interior_subset hp.1,fun he => hp.2 (interior_subset he)⟩,hps⟩⟩,
    ⟨q,Or.inl ⟨⟨interior_subset hq.1,fun he => hq.2 (interior_subset he)⟩,hqs⟩⟩⟩

theorem actual_minimal_regions_nonempty :
    (actualLowerRegion h i).Nonempty ∧ (actualUpperRegion h i).Nonempty := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := actual_raw_faces_nonempty h i
  exact ⟨⟨_,Or.inr (mem_range_self (⟨x,hx⟩ : w.Ylower i))⟩,
    ⟨_,Or.inr (mem_range_self (⟨y,hy⟩ : w.Yupper i))⟩⟩

/-- T2 exact residual on the actual minimal domains, each consisting of
the marked target face and the image of its pushed raw face. -/
theorem actual_face_maps_iff_minimal :
    Nonempty (SlabFaceMapsR2 (actualSlabPush h (a2Layout h) i)) ↔
      (∃ R : CornerRetractionR2 ((a2Layout h).Yplus i) ((a2Layout h).Yplus i).lower
        ((a2Layout h).Yplus i).lower_in, R.region = actualLowerRegion h i) ∧
      (∃ R : CornerRetractionR2 ((a2Layout h).Yplus i) ((a2Layout h).Yplus i).upper
        ((a2Layout h).Yplus i).upper_in, R.region = actualUpperRegion h i) := by
  constructor
  · rintro ⟨I⟩
    constructor
    · apply fullDomain_of_included (actualLowerPushed h i) I.lowerRet
      rintro _ ⟨x,rfl⟩
      exact I.lower_range x
    · apply fullDomain_of_included (actualUpperPushed h i) I.upperRet
      rintro _ ⟨x,rfl⟩
      exact I.upper_range x
  · rintro ⟨⟨L,hl⟩,⟨R,hr⟩⟩
    refine ⟨actualFaceMapsOfRetractions h i L R ?_ ?_⟩
    · rw [hl]
      exact subset_union_right
    · rw [hr]
      exact subset_union_right

/-- Exact assembly statement with no hidden face-map inhabitation
assumption. The two families on the right are still open. -/
theorem actual_B1_exists_iff :
    (∃ I : ∀ i, SlabFaceMapsR2 (actualSlabPush h (a2Layout h) i),
      B1TargetR2 (a2Layout h) I) ↔
      (∀ i, Nonempty (SlabFaceMapsR2 (actualSlabPush h (a2Layout h) i))) ∧
      (∀ i, Pi1Data ((a2Layout h).Yplus i) ∧ Pi1Data ((a2Layout h).Qplus i)) := by
  constructor
  · rintro ⟨I,hI⟩
    exact ⟨fun i => ⟨I i⟩,(actualB1_iff_enlarged_groups h I).mp hI⟩
  · rintro ⟨hf,hg⟩
    let I := fun i => Classical.choice (hf i)
    exact ⟨I,(actualB1_iff_enlarged_groups h I).mpr hg⟩

end Poincare4D.B1X
