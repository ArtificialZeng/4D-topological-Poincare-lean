import OrderedManifoldCells
import OrderedCellTrace
import LowIndexCut
import OriginalTopcellHoleFamily
noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyCellSelection EdwardsKirbyDerivedHandlePair LashofOrderedManifoldCells
namespace DS057OriginalPerforatedCarrierSpec

def TopFaces (S L : Geometry.SimplicialComplex ℝ Euclidean4) : Set (Finset Euclidean4) :=
  {s | s ∈ S.faces ∧ s ∉ L.faces ∧ s.card = 5}

def PerforatedCarrierGoal : Prop :=
  ∀ {M : Type*} [TopologicalSpace M] [T2Space M]
    (R S L : Geometry.SimplicialComplex ℝ Euclidean4) [Finite R.faces]
    (_hSR : S.faces ⊆ R.faces) (_hLS : L.faces ⊆ S.faces)
    {n : ℕ} (order : Fin n ≃ ↥(S.faces \ L.faces))
    (_he : Monotone fun j => (order j).val.card)
    (_hcard : ∀ i : Fin n, (order i).val.card ≤ 5)
    (m : ℕ) (_hm : m ≤ n)
    (_hcut : ∀ i : Fin n, i.val < m ↔ (order i).val.card ≤ 4)
    (χ : OpenPartialHomeomorph Euclidean4 M) (D : Set M)
    (_hCell : ∀ t ∈ S.faces, cell R t ⊆ χ.source)
    (_hDisj : ∀ i : Fin n, Disjoint (χ '' cell R (order i).val) D)
    (c : TopFaces S L → OpenPartialHomeomorph Euclidean4 Euclidean4)
    (_hsrc : ∀ s, (c s).source = univ)
    (_hunit : ∀ s, c s '' closedBall (0 : Euclidean4) 1 = cell R s.val)
    (_hsphere : ∀ s, c s '' sphere (0 : Euclidean4) 1 = lowerTrace R s.val)
    (ρ : TopFaces S L → ℝ) (_hρ : ∀ s, 0 < ρ s) (_hρhalf : ∀ s, ρ s < 1/2),
    let hole : TopFaces S L → Set M := fun s => χ '' (c s '' ball (0 : Euclidean4) (ρ s))
    let closedHole : TopFaces S L → Set M := fun s => χ '' (c s '' closedBall (0 : Euclidean4) (ρ s))
    let shell : TopFaces S L → Set M := fun s => (χ '' cell R s.val) \ hole s
    let A : ℕ → Set M := manifoldCarrier R S L order χ D
    (∀ s : TopFaces S L, A m ∩ (χ '' cell R s.val) = χ '' lowerTrace R s.val) ∧
    Disjoint (A m) (⋃ s, closedHole s) ∧
    (A m ∪ ⋃ s, shell s) = A n \ (⋃ s, hole s) ∧
    Disjoint D (⋃ s, closedHole s) ∧
    (D \ (⋃ s, hole s)) = D ∧
    (∀ s, shell s = χ '' (c s '' (closedBall (0 : Euclidean4) 1 \ ball (0 : Euclidean4) (ρ s)))) ∧
    (∀ C : Set Euclidean4, C ⊆ ⋃ t ∈ S.faces, cell R t →
      (χ '' C) \ (⋃ s, closedHole s) ⊆ A m ∪ ⋃ s, shell s)

#check PerforatedCarrierGoal
#check DS053OrderedCellTrace.cell_inter_protectedCarrier_eq_lowerTrace
#check DS054LowIndexCut.previousFaces_eq_of_iff
#check DS054LowIndexCut.exists_original_low_index_cut
#check LashofOrderedManifoldCells.manifoldCarrier_last
#check LashofOrderedManifoldCells.manifoldCarrier_mono
#check DS056OriginalTopcellHoleFamily.exists_original_topcell_hole_family
#check disjoint_derivedNeighborhoodCell_space
end DS057OriginalPerforatedCarrierSpec
