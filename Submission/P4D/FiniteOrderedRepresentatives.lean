import Submission.P4D.Port436
import Submission.P4D.FiniteOrderedCellComparison
import Submission.P4D.PointRepresentativeComparison

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual representatives for the entire original low-index finite prefix.
The comparison is supplied by the proved finite geometric construction. -/
noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory Poincare4D Classical
open scoped Simplicial ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyCellSelection EdwardsKirbyDerivedHandlePair
open LashofOrderedManifoldCells LashofFormalSpatialGerms
open LashofPointRelativeRepresentatives
open LashofRegularGermSSet (Parameter)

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

/-- The chosen original prefix contains exactly all the low-index relative
faces. Original input representatives on its initial carrier extend over
that full prefix, retaining the original entire interval homotopy locally.
There is no comparison, fibration or representative-realization input. -/
theorem exists_original_low_index_representatives :
    ∃ m : ℕ, m ≤ n ∧
      (∀ i : Fin n, i.val < m ↔ (order i).val.card ≤ 4) ∧
      previousFaces S L order m = L.faces ∪
        {t | t ∈ S.faces ∧ t ∉ L.faces ∧ t.card ≤ 4} ∧
      ∀ (fOld : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Euclidean4 (A 0))
        (φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌) M Euclidean4 (A m))
        (hOld : FormalRepresentative (E := Euclidean4) unitInterval M Euclidean4 (A 0)),
        germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval))) =
          germ (regularDifferentialRepresentative (E := Euclidean4) fOld) →
        germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) =
          germ (restrictRepresentative
            (manifoldCarrier_mono R S L order c D (Nat.zero_le m)) φ) →
        IntervalRepresentativeComparison fOld φ hOld := by
  obtain ⟨m,hm,hiff,hfaces,hcomp⟩ := exists_original_low_index_comparison R S L order c D
    hSR hLS he hR hB hCell hD hDisj
  refine ⟨m,hm,hiff,hfaces,?_⟩
  intro fOld φ hOld h₀ h₁
  exact exists_interval_representative_comparison
    (manifoldCarrier_mono R S L order c D (Nat.zero_le m)) hcomp fOld φ hOld h₀ h₁

#print axioms exists_original_low_index_representatives
end LashofFiniteOrderedCellComparison
