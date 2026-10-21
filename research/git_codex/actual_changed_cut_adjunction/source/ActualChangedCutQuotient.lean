import ActualChangedCutFreeLabels

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualChangedCutAdjunction
open ActualHalfhandleAdjunction ActualChangedCutAttachment
  ActualWholeHandleFreeFrontier ActualWholeCalibratedHalfhandle ActualPhysicalBaseAdjunction

open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  OriginalFinitePi0Augmentation OriginalFiniteProperCollapse ActualPhysicalStageRefinement
  ActualCofinalFiniteAugmentation ActualCofinalPhysicalHalfhandles ActualStrictPhysicalTails
  ActualWholeHalfhandleTailAdjunction ActualNativeHalfhandlePhysicalFaces
  ActualWholeCalibratedHalfhandle ActualStrictHalfhandleInterior ActualChangedCutAttachment
  ActualWholeHalfhandleNativeExtension ActualClosedCompactComponentDeletion

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

/-- The actual old/free attaching seam, retaining both rim and roof, is
precisely the image of explicit original axial-foot labels. -/
theorem seam_image_eq (F : CofinalFamily R) (n : ℕ) :
    retainedOldCut F n∩remainingFreeFaces F n=freeMap F n '' freeFeet F n := by
  rw [←range_freeMap]
  ext x
  constructor
  · rintro ⟨hr,⟨z,rfl⟩⟩
    exact ⟨z,(freeMap_mem_retained_iff F n z).mp hr,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨(freeMap_mem_retained_iff F n z).mpr hz,mem_range_self z⟩

/-- Actual compact retained old piece plus finite disjoint full free faces,
before any geometric identification. -/
abbrev ChangedSource (F : CofinalFamily R) (n : ℕ) := retainedOldCut F n ⊕ FreeLabels F n

instance changedSourceCompact (F : CofinalFamily R) (n : ℕ) : CompactSpace (ChangedSource F n) :=
  inferInstance

/-- Independent geometric relation: only original axial feet of a free
face are attached to their SAME actual point on the retained old piece.
No equality of arbitrary comparison fibers appears in this definition. -/
def seamRelation (F : CofinalFamily R) (n : ℕ) : ChangedSource F n→ChangedSource F n→Prop :=
  ClosedFeet.relation (retainedOldCut F n) (freeMap F n) (freeFeet F n)

def seamSetoid (F : CofinalFamily R) (n : ℕ) : Setoid (ChangedSource F n) :=
  Relation.EqvGen.setoid (seamRelation F n)

/-- Literal ambient comparison, original inclusion on the retained piece
and the SAME selected actual map on every complete remaining free face. -/
def changedComparison (F : CofinalFamily R) (n : ℕ) :
    ChangedSource F n→CappedCylinder (U:Set P) :=
  ClosedFeet.comparison (retainedOldCut F n) (freeMap F n)

/-- The kernel characterization is a THEOREM from actual disjointness,
embedding and exact seam geometry. It is not the gluing definition. -/
theorem seam_eqvGen_iff (F : CofinalFamily R) (n : ℕ) (x y : ChangedSource F n) :
    Relation.EqvGen (seamRelation F n) x y ↔ changedComparison F n x=changedComparison F n y :=
  ClosedFeet.eqvGen_iff (retainedOldCut F n) (freeMap F n) (freeFeet F n)
    (freeMap_injective F n) (freeMap_mem_retained_iff F n) x y

theorem continuous_changedComparison (F : CofinalFamily R) (n : ℕ) :
    Continuous (changedComparison F n) :=
  ClosedFeet.continuous_comparison (retainedOldCut F n) (freeMap F n) (continuous_freeMap F n)

theorem isClosedMap_changedComparison (F : CofinalFamily R) (n : ℕ) :
    IsClosedMap (changedComparison F n) :=
  ClosedFeet.isClosedMap_comparison (retainedOldCut F n) (freeMap F n)
    (retainedOldCut_isClosed F n) (continuous_freeMap F n)

/-- The actual comparison image is exactly the SAME new frontier, using
the proved global changed-cut decomposition. -/
theorem range_changedComparison (F : CofinalFamily R) (n : ℕ) :
    range (changedComparison F n)=frontier (physicalTail F (n+1)) := by
  change range (Sum.elim (Subtype.val : retainedOldCut F n→CappedCylinder (U:Set P))
    (freeMap F n))=frontier (physicalTail F (n+1))
  rw [Sum.elim_range,Subtype.range_val,range_freeMap]
  exact (frontier_eq_retained_union_free F n).symm

/-- Actual compact finite adjunction by the original foot-rim/roof seam is
homeomorphic to the SAME literal new frontier, with its actual topology. -/
def changedCutHomeomorph (F : CofinalFamily R) (n : ℕ) :
    Quotient (seamSetoid F n) ≃ₜ frontier (physicalTail F (n+1)) :=
  (ClosedFeet.homeomorph (retainedOldCut F n) (freeMap F n) (freeFeet F n)
    (retainedOldCut_isClosed F n) (continuous_freeMap F n)
    (freeMap_injective F n) (freeMap_mem_retained_iff F n)).trans
    (Homeomorph.setCongr (range_changedComparison F n))

/-- The comparison is exact on every original source point, not only the
seam or zero physical clock. -/
@[simp] theorem changedCutHomeomorph_mk_val (F : CofinalFamily R) (n : ℕ)
    (x : ChangedSource F n) :
    (changedCutHomeomorph F n (Quotient.mk _ x)).val=changedComparison F n x := rfl

@[simp] theorem changedCutHomeomorph_old (F : CofinalFamily R) (n : ℕ)
    (a : retainedOldCut F n) :
    (changedCutHomeomorph F n (Quotient.mk _ (Sum.inl a))).val=a.val := rfl

@[simp] theorem changedCutHomeomorph_free (F : CofinalFamily R) (n : ℕ)
    (z : FreeLabels F n) :
    (changedCutHomeomorph F n (Quotient.mk _ (Sum.inr z))).val=freeMap F n z := rfl

end Poincare4D.ActualChangedCutAdjunction
