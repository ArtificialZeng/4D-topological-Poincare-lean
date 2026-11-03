import SelectedCellCollapseTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalSelectedCellCollapse
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ProperCobordism ProperJointHandles AllStrataCommonCut
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

theorem handleIndexHomeomorph_fst_norm (k : ℕ) (h : k=2) (q : StandardHandle 2 3) :
    ‖((handleIndexHomeomorph k h q).1 : EuclideanSpace ℝ (Fin k))‖=‖q.1.val‖ := by
  subst k
  rfl

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ε : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ u v N}

def selectedPhysical (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    StandardHandle 2 3 → CappedCylinder (U:Set P) :=
  T.cellMap (.inl p) ∘ selectedCellParameters F p h₂

def unselectedPhysical (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) : Set (CappedCylinder (U:Set P)) :=
  ⋃j : {j : Index F c // j≠.inl p},range (T.cellMap j.val)

def discardedPhysical (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) : Set (CappedCylinder (U:Set P)) :=
  T.lowerSet ∪ unselectedPhysical T p

theorem selectedPhysical_embedding (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    IsClosedEmbedding (selectedPhysical T p h₂) :=
  (T.cellMap_embedding (.inl p)).comp (selectedCellParameters F p h₂).isClosedEmbedding

theorem selectedPhysical_lower_iff (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (q : StandardHandle 2 3) :
    g (selectedPhysical T p h₂ q)≤c-T.δ ↔ ‖q.1.val‖=1 := by
  change g (T.cellMap (.inl p) (selectedCellParameters F p h₂ q))≤_ ↔ _
  rw [T.cellMap_lower_iff]
  change ‖((selectedCellParameters F p h₂ q).1 : EuclideanSpace ℝ (Fin (F.interior.k p.val)))‖=1 ↔ _
  rw [show ‖((selectedCellParameters F p h₂ q).1 : EuclideanSpace ℝ (Fin (F.interior.k p.val)))‖=
      ‖q.1.val‖ from handleIndexHomeomorph_fst_norm _ h₂ q]

/-- ALL other entire original cells form a closed set, including when there
are no other cells. This uses actual finite index and compact full source cells. -/
theorem unselectedPhysical_isClosed [T2Space P] (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) : IsClosed (unselectedPhysical T p) := by
  let := indexFintype F c
  unfold unselectedPhysical
  apply isClosed_iUnion_of_finite
  intro j
  exact (isCompact_range (T.cellMap_embedding j.val).continuous).isClosed

theorem discardedPhysical_isClosed [T2Space P] (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (hg : Continuous g) :
    IsClosed (discardedPhysical T p) :=
  (isClosed_le hg continuous_const).union (unselectedPhysical_isClosed T p)

end Poincare4D.ActualOriginalSelectedCellCollapse
#print axioms Poincare4D.ActualOriginalSelectedCellCollapse.selectedPhysical_lower_iff
#print axioms Poincare4D.ActualOriginalSelectedCellCollapse.discardedPhysical_isClosed
