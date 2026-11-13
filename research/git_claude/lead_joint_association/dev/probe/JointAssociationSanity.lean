import JointAssociationTarget
noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.JointAssociation
open FiniteBranchingPlumbingTower IdealAdapter IdealDesign ActualAlphaDesign

abbrev unary := unaryTree (fun _ => false)
abbrev unaryStep : Step := ⟨1,0,false⟩

theorem unary_path (d : ℕ) (v : Vertex unary d) :
    vertexPath unary d v = List.replicate d unaryStep := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [vertexPath_succ,ih]
    have hs : vertexStep unary d v = unaryStep := rfl
    rw [hs,List.replicate_succ']

def oneGenerator : Fin 1 ≃ Σ _i : Fin 1, PortIndex unary 5 where
  toFun := fun _ => ⟨0,⟨(0 : Fin 1),(0 : Fin 1)⟩⟩
  invFun := fun _ => 0
  left_inv := fun x => (Fin.eq_zero x).symm
  right_inv := by
    rintro ⟨i,v,k⟩
    have hi := Fin.eq_zero i
    have hv := Fin.eq_zero v
    have hk := Fin.eq_zero k
    subst i; subst v; subst k
    rfl

/-- An honest nonempty finite package/generator association on the unary tree. -/
def unaryOrdered : OrderedAssociation unary where
  base_infinite := fun _ _ => Nat.zero_lt_succ 0
  trees := fun _ => unary
  infinite := fun _ _ _ => Nat.zero_lt_succ 0
  prefix_coherent := fun _ _ _ _ => rfl
  top := fun _ _ _ => rfl
  count := fun _ => 1
  rootOrder := fun _ => Equiv.refl _
  packageTree := fun _ _ => unary
  package_infinite := fun _ _ _ _ => Nat.zero_lt_succ 0
  generatorCount := fun _ => 1
  generatorOrder := fun _ => oneGenerator
  terminalOrder := fun _ => Equiv.refl _
  childOrder := fun _ _ => Equiv.refl _
  local_paths := by
    intro e d _
    simp only [unary_path]
    ext p
    simp only [mem_range, mem_iUnion, mem_image]
    constructor
    · rintro ⟨v,rfl⟩
      refine ⟨0,List.replicate d unaryStep,⟨(0 : Fin 1),unary_path d (0 : Fin 1)⟩,?_⟩
      exact (List.replicate_add (startDepth e) d unaryStep).symm.trans (unary_path _ v).symm
    · rintro ⟨i,p,⟨v,rfl⟩,rfl⟩
      refine ⟨(0 : Fin 1),?_⟩
      exact (unary_path _ (0 : Fin 1)).trans ((List.replicate_add (startDepth e) d unaryStep).trans
        (congrArg (fun p => List.replicate (startDepth e) unaryStep ++ p) (unary_path d v).symm))
  terminal_path := by
    intro e j
    simp only [unary_path]
    change List.replicate (6*(e.length+1)) unaryStep =
      List.replicate (6*e.length) unaryStep ++ List.replicate 6 unaryStep
    rw [← List.replicate_add]
    congr 1
  child_path := by
    intro e b i
    simp only [unary_path]
    congr 1
    simp [startDepth,blockDepth]

theorem unaryOrdered_nonempty : Nonempty (OrderedAssociation unary) := ⟨unaryOrdered⟩
theorem unaryOrdered_code : IsCantorTreeCode unary unaryOrdered.readout := unaryOrdered.readout_valid

/-- Repetition over words also works for the level-varying unary tree. -/
theorem varying_repeated_valid : IsCantorTreeCode (forkTree true) (repeatedCode (forkTree true)) :=
  repeatedCode_valid (fun _ _ => Nat.zero_lt_succ 0)

theorem varying_signs : (forkTree true).sign 0 (0 : Fin 1) (0 : Fin 1) ≠ (forkTree true).sign 6 (0 : Fin 1) (0 : Fin 1) := by decide

/-- The same nonuniform tree fails the fixed local-package tail equation after
six stages. A repeated word-code therefore cannot justify repeating its package. -/
theorem varying_fixed_package_obstruction :
    vertexPath (forkTree true) 7 (0 : Fin 1) ≠
      vertexPath (forkTree true) 6 (0 : Fin 1) ++ vertexPath (forkTree true) 1 (0 : Fin 1) := by
  intro he
  have hs := congrArg (fun l : List Step => (l[6]?).map Step.s) he
  change (some true : Option Bool) = some false at hs
  cases hs

/-- A code proof alone lacks the ordered-package fields and the geometric fields. -/
example : True := by
  fail_if_success
    have bad : OrderedAssociation (forkTree true) := varying_repeated_valid
  trivial

end Poincare4D.JointAssociation
