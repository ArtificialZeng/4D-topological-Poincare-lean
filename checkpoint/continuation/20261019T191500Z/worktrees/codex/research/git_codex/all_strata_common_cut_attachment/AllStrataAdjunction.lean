import AllStrataCells
import DifferentialGeometry.Topology.Attachment.Union

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.AllStrataCommonCut
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles ProperMorseSlabCrossing ProperMorseHandleAttachment
open HCCommonEndCutContract CommonEndCutProducer
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ε : ℝ}
  {N : Set (CappedCylinder (U : Set P))} {F : JointFamily U g f₀ f₁ u v N}

theorem oldMaps_separated (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) :
    Pairwise (fun i j : Index F c => Disjoint (range (oldMap F c i)) (range (oldMap F c j))) := by
  intro i j hij
  rcases i with p | (p | p) <;> rcases j with q | (q | q)
  · exact F.interior.separated (by intro h; exact hij (congrArg Sum.inl (Subtype.ext h)))
  · exact interior_disjoint_bottom U F p.val q.val
  · exact interior_disjoint_top U F p.val q.val
  · exact (interior_disjoint_bottom U F q.val p.val).symm
  · exact F.bottom.separated (by
      intro h
      exact hij (congrArg Sum.inr (congrArg Sum.inl (Subtype.ext h))))
  · exact F.opposite p.val q.val
  · exact (interior_disjoint_top U F q.val p.val).symm
  · exact (F.opposite q.val p.val).symm
  · exact F.top.separated (by
      intro h
      exact hij (congrArg Sum.inr (congrArg Sum.inr (Subtype.ext h))))

namespace CutFamily
variable (T : CutFamily F c ε)

abbrev cells (_T : CutFamily F c ε) := (i : Index F c) × cellSpace F c i

def allCellMap (q : T.cells) : CappedCylinder (U:Set P) := T.cellMap q.1 q.2

theorem allCellMap_injective : Injective T.allCellMap := by
  rintro ⟨i,p⟩ ⟨j,q⟩ h
  change T.cellMap i p=T.cellMap j q at h
  by_cases hij : i=j
  · subst j
    exact congrArg (Sigma.mk i) ((T.cellMap_embedding i).injective h)
  · exact False.elim ((disjoint_left.mp (oldMaps_separated F c hij))
      (T.cellMap_mem_old i p) (h.symm ▸ T.cellMap_mem_old j q))

theorem continuous_allCellMap : Continuous T.allCellMap := by
  exact continuous_sigma (fun i => (T.cellMap_embedding i).continuous)

abbrev lowerSet := {z : CappedCylinder (U:Set P) | g z≤c-T.δ}
abbrev face := {q : T.cells // onFace F c q.1 q.2}
abbrev inclusion : T.face → T.cells := Subtype.val

def attaching (q : T.face) : T.lowerSet :=
  ⟨T.allCellMap q.val,(T.cellMap_lower_iff q.val.1 q.val.2).mpr q.property⟩

abbrev adjunction := AdjunctionSpace T.inclusion T.attaching
abbrev lowerCopy := adjunctionLower (i:=T.inclusion) T.attaching
abbrev cellCopy := adjunctionCell T.inclusion T.attaching

/-- All original same-value interior, bottom and top cells are simultaneously
attached to the same original lower cut. The target is the exact literal union,
not an unproved entire-upper identification. -/
def unionHomeomorph [T2Space P] (hg : Continuous g) :
    T.adjunction ≃ₜ (T.lowerSet ∪ range T.allCellMap : Set (CappedCylinder (U:Set P))) := by
  let := indexFintype F c
  exact adjunctionHomeomorphUnionImage T.inclusion T.attaching T.allCellMap (fun _ => rfl)
    T.allCellMap_injective T.continuous_allCellMap
    (fun q hq => ⟨⟨q,(T.cellMap_lower_iff q.1 q.2).mp hq⟩,rfl⟩)
    (isClosed_le hg continuous_const)

theorem unionHomeomorph_lower [T2Space P] (hg : Continuous g) (x : T.lowerSet) :
    (T.unionHomeomorph hg (T.lowerCopy x)).val=x.val := by
  let := indexFintype F c
  exact congrArg Subtype.val (adjunctionHomeomorphUnionImage_lower T.inclusion T.attaching
    T.allCellMap (fun _ => rfl) T.allCellMap_injective T.continuous_allCellMap
    (fun q hq => ⟨⟨q,(T.cellMap_lower_iff q.1 q.2).mp hq⟩,rfl⟩)
    (isClosed_le hg continuous_const) x)

theorem unionHomeomorph_cell [T2Space P] (hg : Continuous g) (q : T.cells) :
    (T.unionHomeomorph hg (T.cellCopy q)).val=T.allCellMap q := rfl

/-- Exact trace for any subset of the actual cylinder, in particular either end.
The cell contribution is explicitly retained. -/
theorem unionHomeomorph_trace [T2Space P] (hg : Continuous g)
    (Q : Set (CappedCylinder (U:Set P))) (z : T.adjunction) :
    (T.unionHomeomorph hg z).val∈Q ↔
      (∃x : T.lowerSet,x.val∈Q ∧ z=T.lowerCopy x) ∨
      (∃q : T.cells,T.allCellMap q∈Q ∧ z=T.cellCopy q) := by
  constructor
  · intro hz
    obtain ⟨q,rfl⟩ := Quot.exists_rep z
    rcases q with q | x
    · exact Or.inr ⟨q,hz,rfl⟩
    · exact Or.inl ⟨x,hz,rfl⟩
  · rintro (⟨x,hx,rfl⟩ | ⟨q,hq,rfl⟩)
    · simpa only [T.unionHomeomorph_lower] using hx
    · simpa only [T.unionHomeomorph_cell] using hq

end CutFamily
#print axioms CutFamily.unionHomeomorph
#print axioms CutFamily.unionHomeomorph_trace
end Poincare4D.AllStrataCommonCut
