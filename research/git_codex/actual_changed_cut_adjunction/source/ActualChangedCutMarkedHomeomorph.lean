import ActualChangedCutQuotient

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualChangedCutAdjunction
open ActualHalfhandleAdjunction ActualChangedCutAttachment
  ActualWholeHandleFreeFrontier ActualWholeCalibratedHalfhandle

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

/-- Independent source bottom marking: literal old bottom points, and
original clock0 only on bottom free branches. No top branch is marked. -/
def bottomMarkedSource (F : CofinalFamily R) (n : ℕ) : ChangedSource F n→Prop
  | Sum.inl a => a.val∈range (bottom (U:Set P))
  | Sum.inr ⟨Sum.inl _,q⟩ => (q.val.2:ℝ)=0
  | Sum.inr ⟨Sum.inr _,_⟩ => False

/-- Independent symmetric source top marking, with genuine U-valued top. -/
def topMarkedSource (F : CofinalFamily R) (n : ℕ) : ChangedSource F n→Prop
  | Sum.inl a => a.val∈range (top (U:Set P))
  | Sum.inr ⟨Sum.inl _,_⟩ => False
  | Sum.inr ⟨Sum.inr _,q⟩ => (q.val.2:ℝ)=0

theorem bottomMarkedSource_iff_actual (F : CofinalFamily R) (n : ℕ) (x : ChangedSource F n) :
    bottomMarkedSource F n x ↔ changedComparison F n x∈range (bottom (U:Set P)) := by
  cases x with
  | inl a => rfl
  | inr z =>
    obtain ⟨s,q⟩ := z
    cases s with
    | inl i => exact (((physicalFamily (F.stage (n+1))).Sb i).calibrated.mem_bottom_iff q.val).symm
    | inr j => exact ⟨False.elim,fun h=>((physicalFamily (F.stage (n+1))).St j).calibrated.not_bottom q.val h⟩

theorem topMarkedSource_iff_actual (F : CofinalFamily R) (n : ℕ) (x : ChangedSource F n) :
    topMarkedSource F n x ↔ changedComparison F n x∈range (top (U:Set P)) := by
  cases x with
  | inl a => rfl
  | inr z =>
    obtain ⟨s,q⟩ := z
    cases s with
    | inl i => exact ⟨False.elim,fun h=>((physicalFamily (F.stage (n+1))).Sb i).calibrated.not_top q.val h⟩
    | inr j => exact (((physicalFamily (F.stage (n+1))).St j).calibrated.mem_top_iff q.val).symm

/-- The actual explicit seam preserves the independent physical marking. -/
theorem bottomMarkedSource_eqvGen_iff (F : CofinalFamily R) (n : ℕ)
    {x y : ChangedSource F n} (h : Relation.EqvGen (seamRelation F n) x y) :
    bottomMarkedSource F n x ↔ bottomMarkedSource F n y := by
  rw [bottomMarkedSource_iff_actual,bottomMarkedSource_iff_actual,
    (seam_eqvGen_iff F n x y).mp h]

theorem topMarkedSource_eqvGen_iff (F : CofinalFamily R) (n : ℕ)
    {x y : ChangedSource F n} (h : Relation.EqvGen (seamRelation F n) x y) :
    topMarkedSource F n x ↔ topMarkedSource F n y := by
  rw [topMarkedSource_iff_actual,topMarkedSource_iff_actual,
    (seam_eqvGen_iff F n x y).mp h]

/-- The quotient bottom marking is descended from its explicit geometric
source predicate, independently of changedCutHomeomorph. -/
def bottomMarkedQuotient (F : CofinalFamily R) (n : ℕ) : Quotient (seamSetoid F n)→Prop :=
  Quotient.lift (bottomMarkedSource F n)
    (fun _ _ h=>propext (bottomMarkedSource_eqvGen_iff F n h))

def topMarkedQuotient (F : CofinalFamily R) (n : ℕ) : Quotient (seamSetoid F n)→Prop :=
  Quotient.lift (topMarkedSource F n)
    (fun _ _ h=>propext (topMarkedSource_eqvGen_iff F n h))

/-- BOTH markings are preserved by the SAME genuine actual adjunction H. -/
theorem bottomMarkedQuotient_iff_actual (F : CofinalFamily R) (n : ℕ)
    (q : Quotient (seamSetoid F n)) :
    bottomMarkedQuotient F n q ↔ (changedCutHomeomorph F n q).val∈range (bottom (U:Set P)) := by
  refine Quotient.inductionOn q ?_
  intro x
  exact bottomMarkedSource_iff_actual F n x

theorem topMarkedQuotient_iff_actual (F : CofinalFamily R) (n : ℕ)
    (q : Quotient (seamSetoid F n)) :
    topMarkedQuotient F n q ↔ (changedCutHomeomorph F n q).val∈range (top (U:Set P)) := by
  refine Quotient.inductionOn q ?_
  intro x
  exact topMarkedSource_iff_actual F n x

/-- Original-data terminal: the full explicit compact finite seam adjunction
is the SAME actual new frontier, pointwise on the whole source and with both
literal physical ends simultaneously preserved by one homeomorphism. -/
theorem exists_actual_changed_cut_marked_homeomorph (F : CofinalFamily R) (n : ℕ) :
    ∃H : Quotient (seamSetoid F n) ≃ₜ frontier (physicalTail F (n+1)),
      (∀x : ChangedSource F n,(H (Quotient.mk _ x)).val=changedComparison F n x) ∧
      (∀q,bottomMarkedQuotient F n q ↔ (H q).val∈range (bottom (U:Set P))) ∧
      (∀q,topMarkedQuotient F n q ↔ (H q).val∈range (top (U:Set P))) :=
  ⟨changedCutHomeomorph F n,changedCutHomeomorph_mk_val F n,
    bottomMarkedQuotient_iff_actual F n,topMarkedQuotient_iff_actual F n⟩

end Poincare4D.ActualChangedCutAdjunction
