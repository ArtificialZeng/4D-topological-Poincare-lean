import TorusOff
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.Thm51Rows34.Review
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3

theorem spines_eq_carried_of_blocks {T : LevelTree} {m : ℕ} (D : Spines T m)
    (hb : ∀ d v, D.block d v = BlockSpineInstances.blockSpine (T.sign d.val v)) :
    D = carriedSpines T m := by
  have hblock : D.block = (carriedSpines T m).block := funext fun d => funext fun v => hb d v
  have hedge : D.edge = (carriedSpines T m).edge := by
    funext d a
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact (D.edge_eq d a z).trans ((carriedSpines T m).edge_eq d a z).symm
  cases D
  cases hc : carriedSpines T m
  simp_all

/-- Proof fields in the independently written wrappers cannot change their record equality. -/
theorem wrapper_body_eq (T : LevelTree) (m : ℕ)
    (he : ∀ d a z, ((FiniteSpinesAssembly.finiteSpines T m).edge d a z).val =
      generatorCircle T d.val a z) :
    carriedSpines T m = spinesOfEdges T m (FiniteSpinesAssembly.finiteSpines T m).edge he := rfl

/-- Conditional adapter showing exactly what a block pin supplies. -/
theorem row3Output_for_pinned_prefix (hr : row3OutputTarget) {T : LevelTree} {m : ℕ}
    (hm : 2 ≤ m) (G : GeometricTower T m)
    (pin : ∀ d v, G.spines.block d v = BlockSpineInstances.blockSpine (T.sign d.val v)) :
    Nonempty (Row3Output (restrictSpines hm G.spines)) := by
  have hp : restrictSpines hm G.spines = carriedSpines T 2 :=
    spines_eq_carried_of_blocks _ (fun d v => pin ⟨d.val,by omega⟩ v)
  rw [hp]
  exact hr T (fun d hd v => G.nonterminal ⟨d,by omega⟩ v)

/-- A record at a tree with second-stage kinks supplies the asserted avoidance, conditionally. -/
theorem output_implies_torus_off {T : LevelTree} (R : Row3Output (carriedSpines T 2))
    (v : Vertex T 1) (k : Fin (T.kinkCount 1 v)) (p : S1 × S1) :
    distinguishedTorus T 2 1 one_le_two v k p ∉ lowerSpine (carriedSpines T 2) 1 := by
  rw [← R.torus_eq v k p]
  exact (R.torus v k p).property

example : CircleFilling (carriedSpines linearTree 2) 1
    (linkingCircle linearTree 2 1 one_le_two (0 : Fin 1)) := linearFilling
example : ∃ x, x ∉ range (zeroInternal 2 2).into := zeroInternal_proper 2 2
example : ¬ LowNonterminal zeroTree 2 := by
  intro h
  exact Nat.lt_irrefl 0 (h 0 (by norm_num) (FiniteBranchingPlumbingTower.rootVertex zeroTree))
/-- This is a vacuous no-linking instance, because the upper part has no vertices. -/
theorem zero_noLinking (m n : ℕ) (D : Spines zeroTree m) :
    (zeroInternal m n).NoLinking D := by
  intro γ hγ
  have h := hγ one
  obtain ⟨d,hd⟩ := mem_iUnion.mp h
  obtain ⟨v,_⟩ := mem_iUnion.mp hd
  exact Fin.elim0 v

end Poincare4D.Thm51Rows34.Review
