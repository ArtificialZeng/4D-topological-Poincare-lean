import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.OrderedCellProtection
import Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.DerivedHandlePair

/-! Type-check the ORIGINAL ordered-cell contract only; no target proof. -/
set_option autoImplicit false
open Set
open DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyCellSelection EdwardsKirbyDerivedHandlePair

namespace DS053Specification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (R S L : Geometry.SimplicialComplex ℝ E) {n : ℕ}
  (e : Fin n ≃ ↥(S.faces \ L.faces))
  (i : Fin n) (D : Set E)

#check (∀ (_hSR : S.faces ⊆ R.faces) (_hLS : L.faces ⊆ S.faces)
    (_he : Monotone fun j => (e j).val.card)
    (_hAD : Disjoint (cell R (e i).val) D),
    cell R (e i).val ∩ protectedCarrier S L e R D i.val =
      lowerTrace R (e i).val : Prop)

-- The real downstream adjoining hypotheses supplied by the target equality.
#check (lowerTrace R (e i).val ⊆ protectedCarrier S L e R D i.val : Prop)
#check ((derivedNeighborhoodCell R (e i).val).space ∩
    protectedCarrier S L e R D i.val ⊆ lowerTrace R (e i).val : Prop)

#check previousFaces_subset
#check previousFaces_no_coface
#check proper_faces_previous
#check subset_or_subset_of_nonempty_derivedNeighborhoodCell_inter
#check Geometry.SimplicialComplex.nonempty_of_mem_faces
#check protectedCarrier
#check lowerTrace
#check lowerTrace_eq_preceding_filtration

end DS053Specification
