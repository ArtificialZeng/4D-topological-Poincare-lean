import R10FFrameR45
import R10FUnaryPin
import R10FSanity

/-!
# R4.5 Non-Vacuity Across Unary, Opposite-Sign, and Branching Mixed-Sign Trees

Compiled non-vacuity theorems for the INPUT types of EVERY R4.5 leaf on:
1. `JointAssociation.unary` (`sign = false`, width `1`), with `DefinesActual`.
2. `unaryPos` (`sign = true`, width `1`), with `DefinesActual`.
3. `binaryMixed` (branching binary tree, `width d = 2^d`, BOTH kink signs `false`
   and `true` at every vertex of every depth), with `DefinesActual`.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.R45

open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex)
open CoreCassonTarget (rootKinks)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open IdealAdapter IdealDesign ActualAlphaDesign
open JointAssociation (unary unaryOrdered OrderedAssociation Word startDepth)
open PlacementContractR3 PlacementContractR4
open ActualStableStage (definingData)
open R41 R42 R43 R44

section PositiveUnary

/-- Unary tree with positive kink sign (`true`) at every level. -/
abbrev unaryPos : LevelTree := unaryTree (fun _ => true)
abbrev unaryPosStep : Step := ⟨1, 0, true⟩

theorem unaryPos_nonterminal : CoreCassonTarget.NoTerminalVertices unaryPos :=
  fun _ _ => Nat.zero_lt_succ 0

theorem unaryPos_sign_true : unaryPos.sign 0 (0 : Fin 1) (0 : Fin 1) = true := rfl
theorem unary_sign_false : unary.sign 0 (0 : Fin 1) (0 : Fin 1) = false := rfl

theorem unaryPos_path (d : ℕ) (v : Vertex unaryPos d) :
    vertexPath unaryPos d v = List.replicate d unaryPosStep := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [vertexPath_succ, ih]
    have hs : vertexStep unaryPos d v = unaryPosStep := rfl
    rw [hs, List.replicate_succ']

private def onePosGenerator : Fin 1 ≃ Σ _i : Fin 1, PortIndex unaryPos 5 where
  toFun := fun _ => ⟨0, ⟨(0 : Fin 1), (0 : Fin 1)⟩⟩
  invFun := fun _ => 0
  left_inv := fun x => (Fin.eq_zero x).symm
  right_inv := by
    rintro ⟨i, v, k⟩
    have hi := Fin.eq_zero i; have hv := Fin.eq_zero v; have hk := Fin.eq_zero k
    subst i; subst v; subst k; rfl

/-- Ordered association on the positive-sign unary tree. -/
def unaryPosOrdered : OrderedAssociation unaryPos where
  base_infinite := unaryPos_nonterminal
  trees := fun _ => unaryPos
  infinite := fun _ => unaryPos_nonterminal
  prefix_coherent := fun _ _ _ _ => rfl
  top := fun _ _ _ => rfl
  count := fun _ => 1
  rootOrder := fun _ => Equiv.refl _
  packageTree := fun _ _ => unaryPos
  package_infinite := fun _ _ => unaryPos_nonterminal
  generatorCount := fun _ => 1
  generatorOrder := fun _ => onePosGenerator
  terminalOrder := fun _ => Equiv.refl _
  childOrder := fun _ _ => Equiv.refl _
  local_paths := by
    intro e d _
    simp only [unaryPos_path]; ext p; simp only [mem_range, mem_iUnion, mem_image]
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨0, List.replicate d unaryPosStep, ⟨(0 : Fin 1), unaryPos_path d (0 : Fin 1)⟩, ?_⟩
      exact (List.replicate_add (startDepth e) d unaryPosStep).symm.trans (unaryPos_path _ v).symm
    · rintro ⟨_, _, ⟨v, rfl⟩, rfl⟩
      refine ⟨(0 : Fin 1), ?_⟩
      exact (unaryPos_path _ (0 : Fin 1)).trans ((List.replicate_add (startDepth e) d unaryPosStep).trans
        (congrArg (fun p => List.replicate (startDepth e) unaryPosStep ++ p) (unaryPos_path d v).symm))
  terminal_path := by
    intro e j; simp only [unaryPos_path]
    change List.replicate (6 * (e.length + 1)) unaryPosStep =
      List.replicate (6 * e.length) unaryPosStep ++ List.replicate 6 unaryPosStep
    rw [← List.replicate_add]; congr 1
  child_path := by
    intro e b i; simp only [unaryPos_path]; congr 1; simp [startDepth, blockDepth]

end PositiveUnary

section BranchingMixedTree

private def binaryChildren (d : ℕ) : Fin (2 ^ (d + 1)) ≃ (_ : Fin (2 ^ d)) × Fin 2 where
  toFun x :=
    ⟨⟨x.val / 2, by have hlt : x.val < 2 ^ d * 2 := Nat.pow_succ 2 d ▸ x.isLt; omega⟩,
     ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩⟩
  invFun p :=
    ⟨2 * p.1.val + p.2.val, by
      have h1 := p.1.isLt; have h2 := p.2.isLt; rw [Nat.pow_succ]; omega⟩
  left_inv x := Fin.ext (by dsimp only; omega)
  right_inv := by
    rintro ⟨⟨v, hv⟩, ⟨k, hk⟩⟩
    refine Sigma.ext (Fin.ext (by dsimp only; omega)) (heq_of_eq (Fin.ext (by dsimp only; omega)))

/-- Branching binary plumbing tree carrying BOTH kink signs (`false` at port 0,
`true` at port 1) at every vertex of every depth. -/
def binaryMixed : LevelTree where
  width d := 2 ^ d
  width_zero := rfl
  kinkCount _ _ := 2
  sign _ _ k := decide (k.val = 1)
  children := binaryChildren

theorem binaryMixed_nonterminal : CoreCassonTarget.NoTerminalVertices binaryMixed :=
  fun _ _ => Nat.zero_lt_succ 1

theorem binaryMixed_branches_and_both_signs :
    binaryMixed.width 1 = 2 ∧
    binaryMixed.sign 0 (0 : Fin 1) (0 : Fin 2) = false ∧
    binaryMixed.sign 0 (0 : Fin 1) (1 : Fin 2) = true :=
  ⟨rfl, rfl, rfl⟩

private def binarySplit (a b : ℕ) : Fin (2 ^ (a + b)) ≃ Fin (2 ^ a) × Fin (2 ^ b) where
  toFun x :=
    have hb : 0 < 2 ^ b := Nat.pos_of_ne_zero (by positivity)
    ⟨⟨x.val / 2 ^ b, by
        have hx : x.val < 2 ^ a * 2 ^ b := Nat.pow_add 2 a b ▸ x.isLt
        exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩,
     ⟨x.val % 2 ^ b, Nat.mod_lt _ hb⟩⟩
  invFun p :=
    ⟨p.1.val * 2 ^ b + p.2.val, by
      have h1 := p.1.isLt; have h2 := p.2.isLt
      have hle : (p.1.val + 1) * 2 ^ b ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul_right _ h1
      rw [Nat.pow_add]; nlinarith⟩
  left_inv x := Fin.ext (by dsimp only; rw [Nat.mul_comm]; exact Nat.div_add_mod x.val (2 ^ b))
  right_inv := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have hb : 0 < 2 ^ b := Nat.pos_of_ne_zero (by positivity)
    apply Prod.ext <;> apply Fin.ext <;> dsimp only
    · rw [Nat.mul_comm i, Nat.mul_add_div hb, Nat.div_eq_of_lt hj, Nat.add_zero]
    · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]

private theorem binaryMixed_path_cast {n m : ℕ} (h : n = m) (i : Fin (2 ^ n)) :
    vertexPath binaryMixed n i =
      vertexPath binaryMixed m (Equiv.cast (congrArg (fun k => Fin (2 ^ k)) h) i) := by
  subst h; rfl

theorem binaryMixed_path_split (a b : ℕ) (i : Vertex binaryMixed a) (j : Vertex binaryMixed b) :
    vertexPath binaryMixed (a + b) ((binarySplit a b).symm (i, j)) =
      vertexPath binaryMixed a i ++ vertexPath binaryMixed b j := by
  induction b with
  | zero =>
    have hj : j = (0 : Fin 1) := Fin.eq_zero j; subst hj
    have heq : (binarySplit a 0).symm (i, (0 : Fin 1)) = i := by
      apply Fin.ext; change i.val * 1 + 0 = i.val; omega
    rw [heq]; simp [vertexPath]
  | succ b ih =>
    let x : Vertex binaryMixed (a + (b + 1)) := (binarySplit a (b + 1)).symm (i, j)
    let j0 : Vertex binaryMixed b := ⟨j.val / 2, by
      have hjlt : j.val < 2 ^ b * 2 := Nat.pow_succ 2 b ▸ j.isLt
      change j.val / 2 < 2 ^ b; omega⟩
    let k0 : Fin 2 := ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩
    have hchild_x : binaryMixed.children (a + b) x = ⟨(binarySplit a b).symm (i, j0), k0⟩ := by
      have hmul : i.val * 2 ^ (b + 1) = 2 * (i.val * 2 ^ b) := by rw [Nat.pow_succ]; ring
      have hxval : x.val = 2 * (i.val * 2 ^ b + j.val / 2) + j.val % 2 := by
        change i.val * 2 ^ (b + 1) + j.val = _; rw [hmul]; omega
      refine Sigma.ext (Fin.ext ?_) (heq_of_eq (Fin.ext ?_))
      · change x.val / 2 = i.val * 2 ^ b + j.val / 2; omega
      · change x.val % 2 = j.val % 2; omega
    have hchild_j : binaryMixed.children b j = ⟨j0, k0⟩ := rfl
    have hpar_x : parent binaryMixed (a + b) x = (binarySplit a b).symm (i, j0) :=
      congrArg Sigma.fst hchild_x
    have hpar_j : parent binaryMixed b j = j0 := rfl
    have hstep : vertexStep binaryMixed (a + b) x = vertexStep binaryMixed b j := by
      change Step.mk 2 (binaryMixed.children (a + b) x).2
          (decide ((binaryMixed.children (a + b) x).2.val = 1)) =
        Step.mk 2 (binaryMixed.children b j).2
          (decide ((binaryMixed.children b j).2.val = 1))
      rw [hchild_x, hchild_j]
    change vertexPath binaryMixed ((a + b) + 1) x = _
    rw [vertexPath_succ, vertexPath_succ, hpar_x, hpar_j, hstep, ih j0, List.append_assoc]

private def binaryGeneratorOrder (e : Word) :
    Fin (2 ^ (blockDepth e)) ≃ Σ _i : Fin (2 ^ (startDepth e)), PortIndex binaryMixed 5 :=
  (Equiv.cast (congrArg (fun k => Fin (2 ^ k)) (by simp [blockDepth, startDepth]; omega))).trans
    ((binarySplit (startDepth e) 6).trans
      ((Equiv.prodCongr (Equiv.refl _) (binaryChildren 5)).trans
        (Equiv.sigmaEquivProd _ _).symm))

/-- Self-similar ordered association on the branching mixed-sign tree `binaryMixed`. -/
def binaryMixedOrdered : OrderedAssociation binaryMixed where
  base_infinite := binaryMixed_nonterminal
  trees := fun _ => binaryMixed
  infinite := fun _ => binaryMixed_nonterminal
  prefix_coherent := fun _ _ _ _ => rfl
  top := fun _ _ _ => rfl
  count e := 2 ^ (startDepth e)
  rootOrder _ := Equiv.refl _
  packageTree _ _ := binaryMixed
  package_infinite _ _ := binaryMixed_nonterminal
  generatorCount e := 2 ^ (blockDepth e)
  generatorOrder := binaryGeneratorOrder
  terminalOrder _ := Equiv.refl _
  childOrder e b := Equiv.cast (congrArg (fun k => Fin (2 ^ k)) (by simp [startDepth, blockDepth]))
  local_paths := by
    intro e d _; ext p; simp only [mem_range, mem_iUnion, mem_image]
    constructor
    · rintro ⟨x, rfl⟩
      let ab := binarySplit (startDepth e) d x
      refine ⟨ab.1, vertexPath binaryMixed d ab.2, ⟨ab.2, rfl⟩, ?_⟩
      change vertexPath binaryMixed (startDepth e) ab.1 ++ vertexPath binaryMixed d ab.2 = _
      rw [← binaryMixed_path_split (startDepth e) d ab.1 ab.2]
      exact congrArg (vertexPath binaryMixed _) ((binarySplit (startDepth e) d).symm_apply_apply x)
    · rintro ⟨i, _, ⟨j, rfl⟩, rfl⟩
      exact ⟨(binarySplit (startDepth e) d).symm (i, j), binaryMixed_path_split (startDepth e) d i j⟩
  terminal_path := by
    intro e j
    have hlen : blockDepth e = startDepth e + 6 := by simp [blockDepth, startDepth]; omega
    let x : Fin (2 ^ (startDepth e + 6)) := Equiv.cast (congrArg (fun k => Fin (2 ^ k)) hlen) j
    let ab := binarySplit (startDepth e) 6 x
    have hab : (binarySplit (startDepth e) 6).symm ab = x :=
      (binarySplit (startDepth e) 6).symm_apply_apply x
    have hinv : (binaryMixed.children 5).symm (binaryChildren 5 ab.2) = ab.2 :=
      (binaryChildren 5).symm_apply_apply ab.2
    have hpath := binaryMixed_path_split (startDepth e) 6 ab.1 ab.2
    rw [hab] at hpath
    have hcast := binaryMixed_path_cast hlen j
    change vertexPath binaryMixed (blockDepth e) j =
      vertexPath binaryMixed (startDepth e) ab.1 ++
        vertexPath binaryMixed 6 ((binaryMixed.children 5).symm (binaryChildren 5 ab.2))
    rw [hcast, hpath, hinv]
  child_path := by
    intro e b i
    have hlen : startDepth (e ++ [b]) = blockDepth e := by simp [startDepth, blockDepth]
    exact binaryMixed_path_cast hlen i

end BranchingMixedTree

section UniformInputNonVacuity

/-- Bundle asserting non-vacuity of ALL standalone R4.5 leaf input types on a nonterminal tree `T`. -/
def R45LeafInputsNonVacuous (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) : Prop :=
  let F := canonicalRepairedFramedTower T
  let D := definingData T hT
  R10F.DefinesActual D ∧ Nonempty (RepairedFramedTower (Stage T 5) T) ∧
  Nonempty (ClosedFrameLeafR45 F) ∧ Nonempty (GeometricTower T 5) ∧
  Thm51Rows34.R2.BlockPin (sourceHost T hT) ∧ Nonempty (CollarAlignmentR45 T hT) ∧
  Nonempty (OrderedAssociation T) ∧ Nonempty (ActualBetaDesignR4.BetaPresentationR4 D) ∧
  Nonempty (ThreadingContract.OpenCollar T F.base.cut) ∧ Nonempty (RetainedGeometryR4 D)

theorem r45_leaf_inputs_nonvacuous_on (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (O : OrderedAssociation T) : R45LeafInputsNonVacuous T hT := by
  have hR : 0 < outerRadius (rootKinks T) := outerRadius_pos _
  refine ⟨rfl, ⟨canonicalRepairedFramedTower T⟩,
    ⟨R10F.Corrected.Model.closedFrameOnCorrectedStage T _ (half_pos hR) (half_lt_self hR)⟩,
    ⟨sourceHost T hT⟩, sourceHostPin T hT, ⟨CollarAlignmentR45.id T hT⟩, ⟨O⟩,
    (R10F.actualRetainedSeed T hT).2.2, ?_, ⟨explicitRetainedGeometryR4 T hT⟩⟩
  let a : CoreCassonTarget.OpenAttachingRegion T :=
    (⟨(outerRadius (rootKinks T) : ℂ), by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hR.le]⟩,
     ⟨0, mem_ball_self (by norm_num [GlobalSelfPlumbing.normalRadius])⟩)
  exact ⟨(canonicalRepairedFramedTower T).base.rootInCollar a⟩

/-- T1 non-vacuity on canonical unary (`sign = false`, `DefinesActual`). -/
theorem unary_r45_inputs_nonvacuous :
    R45LeafInputsNonVacuous unary R4NonVacuity.unary_nonterminal :=
  r45_leaf_inputs_nonvacuous_on unary R4NonVacuity.unary_nonterminal unaryOrdered

/-- T1 non-vacuity on opposite-sign unary (`sign = true`, `DefinesActual`). -/
theorem unaryPos_r45_inputs_nonvacuous :
    R45LeafInputsNonVacuous unaryPos unaryPos_nonterminal :=
  r45_leaf_inputs_nonvacuous_on unaryPos unaryPos_nonterminal unaryPosOrdered

/-- T1 non-vacuity on branching mixed-sign binary tree (`width d = 2^d`, both signs). -/
theorem binaryMixed_r45_inputs_nonvacuous :
    R45LeafInputsNonVacuous binaryMixed binaryMixed_nonterminal :=
  r45_leaf_inputs_nonvacuous_on binaryMixed binaryMixed_nonterminal binaryMixedOrdered

end UniformInputNonVacuity

end Poincare4D.R10F.R45
