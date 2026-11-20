import B1XCorner
import B1XRawGroups

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.B1X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5 H2F
open H1.Handle DifferentialGeometry.Topology A2X B2S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {w : Windows O}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable (h : E1SelectionR2 w) (i : ℕ)

def actualCarrierMap : C(w.Y i, ((a2Layout h).Yplus i).carrier) :=
  ⟨fun x => ⟨(actualSlabPush h (a2Layout h) i).Ymap x,actual_Ymap_in_carrier h i x⟩,
    (actualSlabPush h (a2Layout h) i).Ymap.continuous.subtype_mk _⟩

def actualLowerPushed : C(w.Ylower i, ((a2Layout h).Yplus i).carrier) :=
  (actualCarrierMap h i).comp (inc _ _ (rawLower_subset_Y (h.1.2.2.1 i).1))

def actualUpperPushed : C(w.Yupper i, ((a2Layout h).Yplus i).carrier) :=
  (actualCarrierMap h i).comp (inc _ _ (rawUpper_subset_Y (h.1.2.2.1 i).1))

abbrev actualLowerSlabRet :
    CornerRetractionR2 ((a2Layout h).Yplus i) ((a2Layout h).Yplus i).lower
      ((a2Layout h).Yplus i).lower_in :=
  OnActualSlabs.lower (fittedAt h i) (h.1.2.2.1 i).2.1.le

abbrev actualUpperSlabRet :
    CornerRetractionR2 ((a2Layout h).Yplus i) ((a2Layout h).Yplus i).upper
      ((a2Layout h).Yplus i).upper_in :=
  OnActualSlabs.upper (fittedAt h i) (h.1.2.2.1 i).2.1.le

/-- The actual raw upper face includes residents off the entire slab
region. The certified slab deformation does not cover this domain. -/
theorem actual_upper_escapes_slab_region :
    ¬ range (actualUpperPushed h i) ⊆ (actualUpperSlabRet h i).region := by
  intro hr
  let D := fittedAt h i
  let hfm := (h.1.2.2.1 i).1
  let hmf := (h.1.2.2.1 i).2.1
  obtain ⟨x,hxs,hx⟩ := side_meets_open_shell O (upperSide w i) hfm
  rw [← foot_image_endBases (U := U)] at hxs
  obtain ⟨m,hm,rfl⟩ := hxs
  have hY : foot U m ∈ w.Y i := ⟨interior_subset hx.1,fun h => hx.2 (interior_subset h)⟩
  have hEnd : foot U m ∈ w.upperEnd i := by
    rw [← upperSide_eq, ← foot_image_endBases]
    exact mem_image_of_mem _ hm
  let z : w.Yupper i := ⟨foot U m,Or.inl ⟨hY,hEnd⟩⟩
  have hz := hr (mem_range_self z)
  change D.track (1,⟨foot U m,forward_Y_in_whole i hmf.le hY⟩) ∈
    (boundaryCollar U).map '' ((D.yAway ∪ D.yToward) ×ˢ Icc collarZero D.depth) at hz
  rw [D.track_at_foot] at hz
  rw [(boundaryCollar U).embedding.injective.mem_set_image] at hz
  rcases hz.1 with hay | hty
  · have ha := D.yAway_side hay
    rcases sides_opposite w i with ⟨hl,hu⟩ | ⟨hl,hu⟩
    · rw [hl] at ha
      rw [hu] at hm
      obtain ⟨p,hp⟩ := ha
      obtain ⟨u,hu'⟩ := hm
      exact Sum.inl_ne_inr (hp.trans hu'.symm)
    · rw [hl] at ha
      rw [hu] at hm
      obtain ⟨u,hu'⟩ := ha
      obtain ⟨p,hp⟩ := hm
      exact Sum.inl_ne_inr (hp.trans hu'.symm)
  · exact hx.2 (D.upper_contained m (Or.inl (Or.inl hty)) collarZero D.upperClearance_pos).1

/-- Assemble the frozen full maps from the two precisely covered
deformations on the same actual Yplus. These two cover clauses are open. -/
def actualFaceMapsOfRetractions
    (Rlo : CornerRetractionR2 ((a2Layout h).Yplus i) ((a2Layout h).Yplus i).lower
      ((a2Layout h).Yplus i).lower_in)
    (Rhi : CornerRetractionR2 ((a2Layout h).Yplus i) ((a2Layout h).Yplus i).upper
      ((a2Layout h).Yplus i).upper_in)
    (hlo : range (actualLowerPushed h i) ⊆ Rlo.region)
    (hhi : range (actualUpperPushed h i) ⊆ Rhi.region) :
    SlabFaceMapsR2 (actualSlabPush h (a2Layout h) i) where
  in_carrier := actual_Ymap_in_carrier h i
  lower_in := rawLower_subset_Y (h.1.2.2.1 i).1
  upper_in := rawUpper_subset_Y (h.1.2.2.1 i).1
  lowerRet := Rlo
  upperRet := Rhi
  lower_range x := hlo (mem_range_self x)
  upper_range x := hhi (mem_range_self x)

variable {i}

/-- After the actual raw groups are computed, the frozen B1 claim is
equivalent to the two component-aware comparisons of enlarged pairs,
conditional on the missing full family of face deformations. -/
theorem actualB1_iff_enlarged_groups
    (I : ∀ i, SlabFaceMapsR2 (actualSlabPush h (a2Layout h) i)) :
    B1TargetR2 (a2Layout h) I ↔
      ∀ i, Pi1Data ((a2Layout h).Yplus i) ∧ Pi1Data ((a2Layout h).Qplus i) := by
  rw [b1_iff_marked_groups I]
  constructor
  · intro H j
    exact (H j).2
  · intro H j
    exact ⟨raw_Y_groups h j,(H j).1,(H j).2⟩

end Poincare4D.B1X
