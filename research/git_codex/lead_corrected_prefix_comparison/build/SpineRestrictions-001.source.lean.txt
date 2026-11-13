import FiniteSpinesTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.FiniteSpinesAssembly
open Set Metric Topology
open FiniteBranchingPlumbingTower

/-- Restrict the same all-node block and edge witnesses to the visible layers. -/
def restrictSpines {T : LevelTree} (D : PlacementContract.SpineData T) (m : ℕ) :
    PlacementContractR2.FiniteSpines T m where
  block d v := D.block d.val v
  edge d a := D.edge d.val a
  edge_eq d a z := D.edge_eq d.val a z

@[simp] theorem restrict_block {T : LevelTree} (D : PlacementContract.SpineData T) (m : ℕ)
    (d : Fin (m+1)) (v : Vertex T d.val) : (restrictSpines D m).block d v = D.block d.val v := rfl

@[simp] theorem restrict_edge {T : LevelTree} (D : PlacementContract.SpineData T) (m : ℕ)
    (d : Fin m) (a : PortIndex T d.val) : (restrictSpines D m).edge d a = D.edge d.val a := rfl

 theorem restrict_connecting {T : LevelTree} (D : PlacementContract.SpineData T) (m : ℕ)
    (d : Fin m) (a : PortIndex T d.val) :
    PlacementContractR2.connecting (restrictSpines D m) d a =
      PlacementContract.connecting T D d.val a := rfl

 theorem restrict_lowerSpine {T : LevelTree} (D : PlacementContract.SpineData T) (m : ℕ)
    (j : Fin (m+1)) : PlacementContractR2.lowerSpine (restrictSpines D m) j =
      PlacementContract.lowerSpine T D m j := rfl

/-- Extract the topological field of a supplied revision-2 geometric tower. -/
 theorem finiteSpines_of_geometricTower {T : LevelTree} {m : ℕ}
    (G : PlacementContractR2.GeometricTower T m) : Nonempty (PlacementContractR2.FiniteSpines T m) :=
  ⟨G.spines⟩

 theorem generatorPositive_of_finiteSpines (h : finiteSpinesTarget) : generatorPositiveTarget := by
  intro T d a z
  obtain ⟨F⟩ := h T (d+1)
  have hz := (F.edge ⟨d,by omega⟩ a z).property
  rw [F.edge_eq] at hz
  exact hz

/-- Select depth-d data from the finite record of depth d+1. -/
def allNodesFromFinite (h : finiteSpinesTarget) (T : LevelTree) : PlacementContract.SpineData T where
  block d v := (Classical.choice (h T (d+1))).block ⟨d,by omega⟩ v
  edge d a := (Classical.choice (h T (d+1))).edge ⟨d,by omega⟩ a
  edge_eq d a z := (Classical.choice (h T (d+1))).edge_eq ⟨d,by omega⟩ a z

 theorem allNodeSpines_of_finiteSpines (h : finiteSpinesTarget) : allNodeSpinesTarget :=
  fun T => ⟨allNodesFromFinite h T⟩

 theorem finiteSpines_of_allNodeSpines (h : allNodeSpinesTarget) : finiteSpinesTarget := by
  intro T m
  obtain ⟨D⟩ := h T
  exact ⟨restrictSpines D m⟩

 theorem coherentSpines_of_allNodeSpines (h : allNodeSpinesTarget) : coherentSpinesTarget := by
  intro T
  obtain ⟨D⟩ := h T
  refine ⟨D,fun m => ⟨restrictSpines D m,?_,?_,?_,?_⟩⟩
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · exact fun _ => rfl

 theorem coherentSpines_of_finiteSpines (h : finiteSpinesTarget) : coherentSpinesTarget :=
  coherentSpines_of_allNodeSpines (allNodeSpines_of_finiteSpines h)

end Poincare4D.FiniteSpinesAssembly
