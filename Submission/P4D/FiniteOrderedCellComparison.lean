import Submission.P4D.Port436
import Submission.P4D.DerivedCellRelativeComparison
import Submission.P4D.OrderedManifoldCellOverlap
import Submission.P4D.RelativeComparisonComposition
import Submission.P4D.LowIndexCut

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Finite comparison on the original ordered chart-image cells. The actual
old/new attaching equality is proved, not an input to this finite consumer.
All formal homotopies retain their original whole restriction. -/
noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory Poincare4D Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyCellSelection EdwardsKirbyDerivedHandlePair
open LashofOrderedManifoldCells LashofRelativeComparisonComposition
namespace LashofFiniteOrderedCellComparison
local instance : DecidableEq Euclidean4 := Classical.decEq Euclidean4

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [TopologicalSpace.MetrizableSpace M] [ChartedSpace Euclidean4 M]
  (R S L : Geometry.SimplicialComplex ℝ Euclidean4) [Finite R.faces]
  {n : ℕ} (order : Fin n ≃ ↥(S.faces \ L.faces))
  (c : OpenPartialHomeomorph Euclidean4 M) (D : Set M)
  (hSR : S.faces ⊆ R.faces) (hLS : L.faces ⊆ S.faces)
  (he : Monotone fun j => (order j).val.card)
  (hR : IsCombinatorialManifoldWithBoundary 4 R)
  (hB : ∀ i : Fin n, (order i).val ∉ (boundaryComplex 4 R).faces)
  (hCell : ∀ t ∈ S.faces, cell R t ⊆ c.source)
  (hD : IsClosed D)
  (hDisj : ∀ i : Fin n, Disjoint (c '' cell R (order i).val) D)

local notation "A" => manifoldCarrier R S L order c D

include hSR hLS he hR hB hCell hD hDisj

/-- One actual original low-index cell, in its original finite order.
Its actual attaching trace and closed old stage are supplied geometrically. -/
theorem original_low_index_step (i : Fin n) (hi : (order i).val.card ≤ 4) :
    NestedComparison (A i.val) (A (i.val + 1))
      (manifoldCarrier_mono R S L order c D (Nat.le_succ i.val)) := by
  have hs := (order i).property.1
  have hpos : 0 < (order i).val.card :=
    Finset.card_pos.mpr (S.nonempty_of_mem_faces hs)
  have hk : (order i).val.card - 1 ≤ 3 := by omega
  have hcard : (order i).val.card = ((order i).val.card - 1) + 1 := by omega
  have hClosed := isClosed_manifoldCarrier R S L order c D hSR hLS hCell hD i.val
  have hOverlap := manifoldCarrier_inter_cell R S L order c D hSR hLS he hCell i (hDisj i)
  have h := LashofDerivedCellRelativeComparison.derived_low_index_union_relative_comparison
    R (hSR hs) hR (hB i) c (hCell _ hs) hClosed hOverlap hcard hk
  change NestedComparison (A i.val) (A i.val ∪ c '' cell R (order i).val)
    subset_union_left at h
  simpa only [manifoldCarrier_succ] using h

#print axioms original_low_index_step

/-- The actual finite low-index prefix retains the original map and the
entire formal homotopy on the original initial carrier. -/
theorem original_low_index_prefix (m : ℕ) (hm : m ≤ n)
    (hLow : ∀ i : Fin n, i.val < m → (order i).val.card ≤ 4) :
    NestedComparison (A 0) (A m)
      (manifoldCarrier_mono R S L order c D (Nat.zero_le m)) := by
  induction m with
  | zero => exact nested_sets_refl _
  | succ m ih =>
    have hm' : m < n := by omega
    have hprev := ih (by omega) (fun i hi => hLow i (by omega))
    have hnext := original_low_index_step R S L order c D hSR hLS he hR hB
      hCell hD hDisj ⟨m,hm'⟩ (hLow ⟨m,hm'⟩ (by simp))
    exact nested_sets_trans
      (manifoldCarrier_mono R S L order c D (Nat.zero_le m))
      (manifoldCarrier_mono R S L order c D (Nat.le_succ m)) hprev hnext

#print axioms original_low_index_prefix

/-- Choose precisely the low-index part of the original order and compare
on that whole actual carrier. Top-dimensional faces are not included. -/
theorem exists_original_low_index_comparison :
    ∃ m : ℕ, m ≤ n ∧
      (∀ i : Fin n, i.val < m ↔ (order i).val.card ≤ 4) ∧
      previousFaces S L order m = L.faces ∪
        {t | t ∈ S.faces ∧ t ∉ L.faces ∧ t.card ≤ 4} ∧
      NestedComparison (A 0) (A m)
        (manifoldCarrier_mono R S L order c D (Nat.zero_le m)) := by
  obtain ⟨m,hm,hiff,hfaces⟩ := DS054LowIndexCut.exists_original_low_index_cut S L order he
  exact ⟨m,hm,hiff,hfaces,original_low_index_prefix R S L order c D hSR hLS he
    hR hB hCell hD hDisj m hm (fun i hi => (hiff i).mp hi)⟩

#print axioms exists_original_low_index_comparison

end LashofFiniteOrderedCellComparison
