import OrderedManifoldCellOverlap
import LowIndexCut
import OriginalTopcellHoleFamily

/-! A narrowly scoped elaboration calibration for the existing DS057 draft.
No perforated-carrier conclusion is proved here. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyCellSelection EdwardsKirbyDerivedHandlePair LashofOrderedManifoldCells
namespace DS057ScopeGuidance

variable (S L : Geometry.SimplicialComplex ℝ Euclidean4)
  {n : ℕ} (order : Fin n ≃ ↥(S.faces \ L.faces))
  (m : ℕ)
  (hcut : ∀ i : Fin n, i.val < m ↔ (order i).val.card ≤ 4)

-- hcut occurs only in the proof, so it must be included explicitly.
include hcut in
 theorem topIndex_not_low
    (s : {s : Finset Euclidean4 | s ∈ S.faces ∧ s ∉ L.faces ∧ s.card = 5}) :
    m ≤ (order.symm ⟨s.val, s.property.1, s.property.2.1⟩).val := by
  let a : ↥(S.faces \ L.faces) := ⟨s.val, s.property.1, s.property.2.1⟩
  have hival : (order (order.symm a)).val = s.val :=
    congrArg Subtype.val (order.apply_symm_apply a)
  by_contra h
  change ¬ m ≤ (order.symm a).val at h
  have hlt : (order.symm a).val < m := by omega
  have hc := (hcut (order.symm a)).mp hlt
  rw [hival, s.property.2.2] at hc
  omega

#check LashofOrderedManifoldCells.manifoldCarrier_inter_cell
#check LashofOrderedManifoldCells.manifoldCarrier_mono
#print axioms topIndex_not_low
end DS057ScopeGuidance
