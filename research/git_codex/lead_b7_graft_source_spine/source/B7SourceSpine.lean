import B7SourceSpineTransport

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
namespace Poincare4D.B7GraftSource
open FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex rootVertex rootVertex_unique)
open PlacementContractR3
open Thm51Rows34.R2 (BlockPin)

variable (Q : LevelTree) (T : PortIndex Q 0 → LevelTree)

private theorem coreLayer (n d : ℕ) (h : d ≤ n) :
    (⋃ v : Vertex (tree Q T) (d+1),
      B7A.coreRange (tree Q T) (n+1) (d+1) (Nat.succ_le_succ h) v) =
      ⋃ a, into Q T a n '' (⋃ v : Vertex (T a) d, B7A.coreRange (T a) n d h v) := by
  calc
    _ = ⋃ w : RawVertex Q T d, B7A.coreRange (tree Q T) (n+1) (d+1)
        (Nat.succ_le_succ h) ((vertexEquiv Q T d).symm w) :=
      ((vertexEquiv Q T d).symm.surjective.iUnion_comp _).symm
    _ = _ := by
      rw [iUnion_sigma]
      simp only [image_iUnion, image_coreRange, vertex]

private theorem cylinderLayer (n d : ℕ) (h : d ≤ n) :
    (⋃ p : PortIndex (tree Q T) (d+1),
      B7A.cylinderRange (tree Q T) (n+1) (d+1) (Nat.succ_le_succ h) p) =
      ⋃ a, into Q T a n '' (⋃ p : PortIndex (T a) d, B7A.cylinderRange (T a) n d h p) := by
  calc
    _ = ⋃ p : Σ a : PortIndex Q 0, PortIndex (T a) d,
        B7A.cylinderRange (tree Q T) (n+1) (d+1) (Nat.succ_le_succ h)
          ((positivePorts Q T d).symm p) :=
      ((positivePorts Q T d).symm.surjective.iUnion_comp _).symm
    _ = _ := by
      rw [iUnion_sigma]
      simp only [image_iUnion, image_cylinderRange, port]

private theorem coreZero (n : ℕ) :
    (⋃ v : Vertex (tree Q T) 0, B7A.coreRange (tree Q T) (n+1) 0 (Nat.zero_le _) v) =
      B7A.coreRange (tree Q T) (n+1) 0 (Nat.zero_le _) (rootVertex Q) := by
  apply Subset.antisymm
  · apply iUnion_subset
    intro v
    rw [show v = rootVertex Q from rootVertex_unique Q v]
  · exact subset_iUnion _ (rootVertex Q)

private theorem coreLayers (n j : ℕ) (hj : j ≤ n) :
    (⋃ d : Fin (j+2), ⋃ v : Vertex (tree Q T) d.val,
      B7A.coreRange (tree Q T) (n+1) d.val (by omega) v) =
      B7A.coreRange (tree Q T) (n+1) 0 (Nat.zero_le _) (rootVertex Q) ∪
        (⋃ a, into Q T a n '' (⋃ d : Fin (j+1), ⋃ v : Vertex (T a) d.val,
          B7A.coreRange (T a) n d.val (by omega) v)) := by
  rw [iUnion_fin_add_one_eq_iUnion_succ]
  simp only [Fin.val_zero, coreZero]
  apply congrArg (fun s => B7A.coreRange (tree Q T) (n+1) 0 (Nat.zero_le _) (rootVertex Q) ∪ s)
  calc
    _ = ⋃ d : Fin (j+1), ⋃ a, into Q T a n '' (⋃ v : Vertex (T a) d.val,
        B7A.coreRange (T a) n d.val (by omega) v) := by
      apply iUnion_congr
      intro d
      exact coreLayer Q T n d.val (by omega)
    _ = _ := by rw [iUnion_comm]; simp only [image_iUnion]

private theorem cylinderLayers (n j : ℕ) (hj : j ≤ n) :
    (⋃ d : Fin (j+1), ⋃ p : PortIndex (tree Q T) d.val,
      B7A.cylinderRange (tree Q T) (n+1) d.val (by omega) p) =
      (⋃ a, B7A.cylinderRange (tree Q T) (n+1) 0 (Nat.zero_le _) (rootPortEquiv Q T a)) ∪
        (⋃ a, into Q T a n '' (⋃ d : Fin j, ⋃ p : PortIndex (T a) d.val,
          B7A.cylinderRange (T a) n d.val (by omega) p)) := by
  rw [iUnion_fin_add_one_eq_iUnion_succ]
  simp only [Fin.val_zero]
  have hroot : (⋃ p : PortIndex (tree Q T) 0,
      B7A.cylinderRange (tree Q T) (n+1) 0 (Nat.zero_le _) p) =
      ⋃ a, B7A.cylinderRange (tree Q T) (n+1) 0 (Nat.zero_le _) (rootPortEquiv Q T a) :=
    ((rootPortEquiv Q T).surjective.iUnion_comp _).symm
  rw [hroot]
  apply congrArg (fun s =>
    (⋃ a, B7A.cylinderRange (tree Q T) (n+1) 0 (Nat.zero_le _) (rootPortEquiv Q T a)) ∪ s)
  calc
    _ = ⋃ d : Fin j, ⋃ a, into Q T a n '' (⋃ p : PortIndex (T a) d.val,
        B7A.cylinderRange (T a) n d.val (by omega) p) := by
      apply iUnion_congr
      intro d
      exact cylinderLayer Q T n d.val (by omega)
    _ = _ := by rw [iUnion_comm]; simp only [image_iUnion]

/-- The exact decomposition on the existing finite graft tower and the given child spines. -/
theorem sourceSpineTarget_holds : sourceSpineTarget := by
  intro Q m n G T H pin j hj
  rw [B7A.lowerSpine_model _ (sourceTower_pin G H)]
  have hchildren (a : PortIndex Q 0) :
      lowerSpine (H a).spines ⟨j,Nat.lt_succ_of_le hj⟩ =
        B7A.modelSpine (T a) n ⟨j,Nat.lt_succ_of_le hj⟩ :=
    B7A.lowerSpine_model _ (pin a) _
  simp only [hchildren, B7A.modelSpine, image_union, iUnion_union_distrib]
  rw [coreLayers Q T n j hj, cylinderLayers Q T n j hj]
  ext x
  simp only [mem_union]
  tauto

end Poincare4D.B7GraftSource
