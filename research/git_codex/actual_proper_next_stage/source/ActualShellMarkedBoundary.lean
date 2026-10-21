import ActualShellBoundary
import ActualChangedCutMarkedHomeomorph

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualProperNextStage
open ProperCobordism OriginalCountableMorseDecomposition
  ActualCofinalFiniteAugmentation ActualCofinalPhysicalHalfhandles ActualStrictPhysicalTails
  ActualPhysicalCompactCuts ActualChangedCutAdjunction

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

/-- Literal identity-on-W comparison from both original adjacent cuts to the
ENTIRE actual shell frontier. No interior-shell product is involved. -/
def shellBoundaryComparison (F : CofinalFamily R) (n : ℕ) :
    frontier (physicalTail F (n+1)) ⊕ frontier (physicalTail F (n+2)) →
      frontier (actualShell F (n+1) (n+2))
  | Sum.inl x => ⟨x.val,by rw [actual_shell_frontier]; exact Or.inl x.property⟩
  | Sum.inr x => ⟨x.val,by rw [actual_shell_frontier]; exact Or.inr x.property⟩

theorem shellBoundaryComparison_continuous (F : CofinalFamily R) (n : ℕ) :
    Continuous (shellBoundaryComparison F n) := by
  apply continuous_sum_dom.mpr
  constructor
  · exact continuous_subtype_val.subtype_mk _
  · exact continuous_subtype_val.subtype_mk _

theorem shellBoundaryComparison_bijective (F : CofinalFamily R) (n : ℕ) :
    Bijective (shellBoundaryComparison F n) := by
  constructor
  · intro x y h
    have he := congrArg Subtype.val h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext he)
      | inr y =>
        exact False.elim (Set.disjoint_left.mp (actual_shell_boundaries_disjoint F n)
          x.property (he.symm ▸ y.property))
    | inr x =>
      cases y with
      | inl y =>
        exact False.elim (Set.disjoint_left.mp (actual_shell_boundaries_disjoint F n)
          y.property (he ▸ x.property))
      | inr y => exact congrArg Sum.inr (Subtype.ext he)
  · intro y
    have hy : y.val∈frontier (physicalTail F (n+1)) ∪ frontier (physicalTail F (n+2)) :=
      (actual_shell_frontier F n).subset y.property
    rcases hy with h | h
    · exact ⟨Sum.inl ⟨y.val,h⟩,Subtype.ext rfl⟩
    · exact ⟨Sum.inr ⟨y.val,h⟩,Subtype.ext rfl⟩

/-- The topology of the WHOLE shell boundary is exactly the disjoint sum of
its two compact original cuts, with the same ambient point in every case. -/
def shellBoundaryHomeomorph (F : CofinalFamily R) (n : ℕ) :
    frontier (physicalTail F (n+1)) ⊕ frontier (physicalTail F (n+2)) ≃ₜ
      frontier (actualShell F (n+1) (n+2)) := by
  letI : CompactSpace (frontier (physicalTail F (n+1))) :=
    isCompact_iff_compactSpace.mp (physicalFrontier_isCompact F (n+1))
  letI : CompactSpace (frontier (physicalTail F (n+2))) :=
    isCompact_iff_compactSpace.mp (physicalFrontier_isCompact F (n+2))
  exact (Equiv.ofBijective _ (shellBoundaryComparison_bijective F n)).toHomeomorphOfContinuousClosed
    (shellBoundaryComparison_continuous F n) (shellBoundaryComparison_continuous F n).isClosedMap

@[simp] theorem shellBoundaryHomeomorph_inl_val (F : CofinalFamily R) (n : ℕ)
    (x : frontier (physicalTail F (n+1))) :
    (shellBoundaryHomeomorph F n (Sum.inl x)).val=x.val := rfl

@[simp] theorem shellBoundaryHomeomorph_inr_val (F : CofinalFamily R) (n : ℕ)
    (x : frontier (physicalTail F (n+2))) :
    (shellBoundaryHomeomorph F n (Sum.inr x)).val=x.val := rfl

/-- The independent explicit geometric source of the two original cuts.
Its two seams are the already proved whole-foot/rim/roof relations. -/
abbrev ShellBoundarySource (F : CofinalFamily R) (n : ℕ) :=
  Quotient (seamSetoid F n) ⊕ Quotient (seamSetoid F (n+1))

/-- Independent bottom and top markings on the two-cut source, descended
from the existing original geometric label predicates, before the comparison. -/
def shellBottomMarked (F : CofinalFamily R) (n : ℕ) : ShellBoundarySource F n→Prop :=
  Sum.elim (bottomMarkedQuotient F n) (bottomMarkedQuotient F (n+1))

def shellTopMarked (F : CofinalFamily R) (n : ℕ) : ShellBoundarySource F n→Prop :=
  Sum.elim (topMarkedQuotient F n) (topMarkedQuotient F (n+1))

/-- The two ACTUAL changed-cut adjunctions identify the WHOLE boundary of the
FULL adjacent shell. This consumes both prior marked homeomorphisms, without
identifying the old cut with the changed cut or the shell with a product. -/
def shellMarkedBoundaryHomeomorph (F : CofinalFamily R) (n : ℕ) :
    ShellBoundarySource F n ≃ₜ frontier (actualShell F (n+1) (n+2)) :=
  ((changedCutHomeomorph F n).sumCongr (changedCutHomeomorph F (n+1))).trans
    (shellBoundaryHomeomorph F n)

/-- EVERY original outer source point, including its full seam and both
physical corners, is interpreted by precisely its original comparison value. -/
@[simp] theorem shellMarkedBoundaryHomeomorph_outer_mk (F : CofinalFamily R) (n : ℕ)
    (x : ChangedSource F n) :
    (shellMarkedBoundaryHomeomorph F n (Sum.inl (Quotient.mk _ x))).val =
      changedComparison F n x := rfl

/-- The same exact all-source formula holds on the next original inner cut. -/
@[simp] theorem shellMarkedBoundaryHomeomorph_inner_mk (F : CofinalFamily R) (n : ℕ)
    (x : ChangedSource F (n+1)) :
    (shellMarkedBoundaryHomeomorph F n (Sum.inr (Quotient.mk _ x))).val =
      changedComparison F (n+1) x := rfl

theorem shellBottomMarked_iff_actual (F : CofinalFamily R) (n : ℕ)
    (q : ShellBoundarySource F n) :
    shellBottomMarked F n q ↔
      (shellMarkedBoundaryHomeomorph F n q).val∈range (bottom (U:Set P)) := by
  cases q with
  | inl q => exact bottomMarkedQuotient_iff_actual F n q
  | inr q => exact bottomMarkedQuotient_iff_actual F (n+1) q

theorem shellTopMarked_iff_actual (F : CofinalFamily R) (n : ℕ)
    (q : ShellBoundarySource F n) :
    shellTopMarked F n q ↔
      (shellMarkedBoundaryHomeomorph F n q).val∈range (top (U:Set P)) := by
  cases q with
  | inl q => exact topMarkedQuotient_iff_actual F n q
  | inr q => exact topMarkedQuotient_iff_actual F (n+1) q

/-- ONE genuine whole-boundary H, exact on both full original sources and
preserving BOTH original physical end markings simultaneously. -/
theorem exists_actual_full_shell_marked_boundary (F : CofinalFamily R) (n : ℕ) :
    ∃H : ShellBoundarySource F n ≃ₜ frontier (actualShell F (n+1) (n+2)),
      (∀x : ChangedSource F n,(H (Sum.inl (Quotient.mk _ x))).val=changedComparison F n x) ∧
      (∀x : ChangedSource F (n+1),(H (Sum.inr (Quotient.mk _ x))).val=changedComparison F (n+1) x) ∧
      (∀q,shellBottomMarked F n q ↔ (H q).val∈range (bottom (U:Set P))) ∧
      (∀q,shellTopMarked F n q ↔ (H q).val∈range (top (U:Set P))) :=
  ⟨shellMarkedBoundaryHomeomorph F n,shellMarkedBoundaryHomeomorph_outer_mk F n,
    shellMarkedBoundaryHomeomorph_inner_mk F n,shellBottomMarked_iff_actual F n,
    shellTopMarked_iff_actual F n⟩

end Poincare4D.ActualProperNextStage
