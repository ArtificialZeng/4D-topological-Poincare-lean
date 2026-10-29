import MarkedGraphGluingTarget
import NativePatchMapCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalPatchGluing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars ActualOriginalOpenWindows
open ActualOriginalTubeWindows ActualOriginalOpenNeighborhood
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
  {D : ResidualTubePair cap g S C J} {B : ∀ i,BranchPacket D i} {H : SeparatedOriginalCollars D B}
  {L : WindowLocalizedResidualTubes D B H}

lemma tube_value_mem (L : WindowLocalizedResidualTubes D B H) (t : Bool) (u : tubeSource L t) :
    tubeMap D t u.val∈tubeImage L t := by
  rw [←tube_patch_range L t]
  exact mem_range_self u

lemma cell_value_mem (N : PhysicalOpenNeighborhood D B H L) (j : JointIndex cap g S C)
    (v : openPolydisk (cellRadius J j)) :
    cellInverse J j v.val∈interior (jointCells J.mixed J.capSelf J.opposingSelf j) := by
  rw [←cell_patch_range N j]
  exact mem_range_self v

lemma edge_physical (N : PhysicalOpenNeighborhood D B H L) {p q : PatchPoint L}
    (h : GlueEdge L p q) : physical L p=physical L q := by
  rcases p with ⟨(t|i),u⟩ <;> rcases q with ⟨(s|j),v⟩
  · exact False.elim h
  · change tubeMap D t u.val=cellInverse J j v.val
    have hs : tubeMap D t u.val∈cellChartSource J j :=
      ((Set.ext_iff.mp (N.cells.interior_chart j) _).mp h.1).1
    calc
      tubeMap D t u.val=cellInverse J j (cellChart J j (tubeMap D t u.val)) :=
        (cell_inverse_left J j _ hs).symm
      _=cellInverse J j v.val := congrArg _ h.2.symm
  · exact False.elim h
  · exact False.elim h

lemma generated_physical (N : PhysicalOpenNeighborhood D B H L) {p q : PatchPoint L}
    (h : glueSetoid L p q) : physical L p=physical L q := by
  change Relation.EqvGen (GlueEdge L) p q at h
  induction h with
  | rel p q h => exact edge_physical N h
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

lemma tube_cell_related (N : PhysicalOpenNeighborhood D B H L) (t : Bool)
    (j : JointIndex cap g S C) (u : tubeSource L t) (v : openPolydisk (cellRadius J j))
    (heq : tubeMap D t u.val=cellInverse J j v.val) :
    glueSetoid L (⟨Sum.inl t,u⟩ : PatchPoint L) ⟨Sum.inr j,v⟩ := by
  have hi : tubeMap D t u.val∈interior (jointCells J.mixed J.capSelf J.opposingSelf j) :=
    heq.symm ▸ cell_value_mem N j v
  have hv : v.val=cellChart J j (tubeMap D t u.val) := by
    rw [heq]
    exact (cell_inverse_right J j v).symm
  exact Relation.EqvGen.rel _ _ ⟨hi,hv⟩

lemma tube_tube_related (L : WindowLocalizedResidualTubes D B H) (t s : Bool)
    (u : tubeSource L t) (v : tubeSource L s) (heq : tubeMap D t u.val=tubeMap D s v.val) :
    glueSetoid L (⟨Sum.inl t,u⟩ : PatchPoint L) ⟨Sum.inl s,v⟩ := by
  cases t <;> cases s
  · have huv := (tube_patch_embedding L false).injective heq
    subst v
    exact Relation.EqvGen.refl _
  · exact False.elim (Set.disjoint_left.mp L.images_disjoint (tube_value_mem L true v)
      (heq ▸ tube_value_mem L false u))
  · exact False.elim (Set.disjoint_left.mp L.images_disjoint (tube_value_mem L true u)
      (heq.symm ▸ tube_value_mem L false v))
  · have huv := (tube_patch_embedding L true).injective heq
    subst v
    exact Relation.EqvGen.refl _

lemma cell_cell_related (N : PhysicalOpenNeighborhood D B H L) (i j : JointIndex cap g S C)
    (u : openPolydisk (cellRadius J i)) (v : openPolydisk (cellRadius J j))
    (heq : cellInverse J i u.val=cellInverse J j v.val) :
    glueSetoid L (⟨Sum.inr i,u⟩ : PatchPoint L) ⟨Sum.inr j,v⟩ := by
  by_cases hij : i=j
  · subst j
    have huv := (cell_patch_embedding N i).injective heq
    subst v
    exact Relation.EqvGen.refl _
  · exact False.elim (Set.disjoint_left.mp (N.open_cells_disjoint hij) (cell_value_mem N i u)
      (heq.symm ▸ cell_value_mem N j v))

/-- Kernel characterization is a THEOREM from actual graph edges, injective
patches and physical separation. It is not the definition of the setoid. -/
lemma physical_generated (N : PhysicalOpenNeighborhood D B H L) {p q : PatchPoint L}
    (heq : physical L p=physical L q) : glueSetoid L p q := by
  rcases p with ⟨(t|i),u⟩ <;> rcases q with ⟨(s|j),v⟩
  · exact tube_tube_related L t s u v heq
  · exact tube_cell_related N t j u v heq
  · exact Relation.EqvGen.symm _ _ (tube_cell_related N s i v u heq.symm)
  · exact cell_cell_related N i j u v heq

lemma graph_relation_iff (N : PhysicalOpenNeighborhood D B H L) (p q : PatchPoint L) :
    glueSetoid L p q ↔ physical L p=physical L q :=
  ⟨generated_physical N,physical_generated N⟩

end Poincare4D.ActualOriginalPatchGluing
#print axioms Poincare4D.ActualOriginalPatchGluing.graph_relation_iff
