import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.OrderedCellProtection
open Set EdwardsKirbyCellSelection
noncomputable section
set_option autoImplicit false
namespace DS054LowIndexCut
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (S L : Geometry.SimplicialComplex ℝ E) {n : ℕ}
  (e : Fin n ≃ ↥(S.faces \ L.faces))
  (he : Monotone fun j => (e j).val.card)
def OriginalLowIndexCut : Prop :=
  ∃ m : ℕ, m ≤ n ∧
    (∀ i : Fin n, i.val < m ↔ (e i).val.card ≤ 4) ∧
    previousFaces S L e m = L.faces ∪
      {t | t ∈ S.faces ∧ t ∉ L.faces ∧ t.card ≤ 4}
#check OriginalLowIndexCut S L e
end DS054LowIndexCut
