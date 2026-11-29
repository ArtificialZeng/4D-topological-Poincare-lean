import R10FJointR45

/-!
# Independent Attack of R4.5: Triviality of Leaf `O` (`Poincare4D.R10X`)

Proves `o_trivial_every_nonterminal : ∀ T, NoTerminalVertices T → Nonempty (OrderedAssociation T)`
via a purely combinatorial constant-tree `constantOrderedAssociation` (using `Nat.rec` /
`Nat.casesOn`, zero `_unsafe_rec`). Once R4.5 removed the dead binders `S, B, Fork, _Frontier`,
leaf `O` carries zero geometric content beyond `NoTerminalVertices S₅₁.source.tree`.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.style.haveILetI false

namespace Poincare4D.R10X

open Set Function
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CoreCassonTarget (NoTerminalVertices)
open JointAssociation (OrderedAssociation startDepth)

def treeAncestor (T : LevelTree) (d : ℕ) : ∀ k : ℕ, Vertex T (d + k) → Vertex T d :=
  Nat.rec (motive := fun k => Vertex T (d + k) → Vertex T d)
    id (fun k ih w => ih (T.children (d + k) w).1)

abbrev SubVertex (T : LevelTree) (d : ℕ) (v : Vertex T d) (k : ℕ) :=
  { w : Vertex T (d + k) // treeAncestor T d k w = v }

def subWidth (T : LevelTree) (d : ℕ) (v : Vertex T d) (k : ℕ) : ℕ :=
  Nat.casesOn (motive := fun _ => ℕ) k 1 (fun k' =>
    letI := Classical.decPred (fun w : Vertex T (d + (k' + 1)) => treeAncestor T d (k' + 1) w = v)
    Fintype.card (SubVertex T d v (k' + 1)))

def subEquiv (T : LevelTree) (d : ℕ) (v : Vertex T d) (k : ℕ) :
    Fin (subWidth T d v k) ≃ SubVertex T d v k :=
  Nat.casesOn (motive := fun k => Fin (subWidth T d v k) ≃ SubVertex T d v k) k
    { toFun := fun _ => ⟨v, rfl⟩
      invFun := fun _ => (0 : Fin 1)
      left_inv := fun i => (Fin.eq_zero i).symm
      right_inv := fun ⟨_w, hw⟩ => Subtype.ext hw.symm }
    (fun k' =>
      letI := Classical.decPred (fun w : Vertex T (d + (k' + 1)) => treeAncestor T d (k' + 1) w = v)
      (Fintype.equivFin (SubVertex T d v (k' + 1))).symm)

def subChildren (T : LevelTree) (d : ℕ) (v : Vertex T d) (k : ℕ) :
    Fin (subWidth T d v (k + 1)) ≃
      Σ u : Fin (subWidth T d v k), Fin (T.kinkCount (d + k) (subEquiv T d v k u).val) :=
  (subEquiv T d v (k + 1)).trans
    (({ toFun := fun w =>
          let p := T.children (d + k) w.val
          ⟨⟨p.1, w.property⟩, p.2⟩
        invFun := fun p =>
          ⟨(T.children (d + k)).symm ⟨p.1.val, p.2⟩, by
            change treeAncestor T d k (T.children (d + k) ((T.children (d + k)).symm ⟨p.1.val, p.2⟩)).1 = v
            rw [(T.children (d + k)).apply_symm_apply]
            exact p.1.property⟩
        left_inv := fun w => Subtype.ext ((T.children (d + k)).symm_apply_apply w.val)
        right_inv := fun ⟨⟨u, _hu⟩, port⟩ => by
          have h := (T.children (d + k)).apply_symm_apply ⟨u, port⟩
          refine Sigma.ext (Subtype.ext (congrArg Sigma.fst h)) ?_
          have h2 : HEq (T.children (d + k) ((T.children (d + k)).symm ⟨u, port⟩)).2 port := by rw [h]
          exact h2 } : SubVertex T d v (k + 1) ≃
        Σ u : SubVertex T d v k, Fin (T.kinkCount (d + k) u.val)).trans
      { toFun := fun ⟨q, port⟩ =>
          ⟨(subEquiv T d v k).symm q,
           cast (congrArg (fun x : SubVertex T d v k => Fin (T.kinkCount (d + k) x.val))
             ((subEquiv T d v k).apply_symm_apply q).symm) port⟩
        invFun := fun ⟨u, port⟩ => ⟨subEquiv T d v k u, port⟩
        left_inv := fun ⟨q, _port⟩ => Sigma.ext ((subEquiv T d v k).apply_symm_apply q) (cast_heq _ _)
        right_inv := fun ⟨u, _port⟩ => Sigma.ext ((subEquiv T d v k).symm_apply_apply u) (cast_heq _ _) })

def subtree (T : LevelTree) (d : ℕ) (v : Vertex T d) : LevelTree where
  width k := subWidth T d v k
  width_zero := rfl
  kinkCount k u := T.kinkCount (d + k) (subEquiv T d v k u).val
  sign k u := T.sign (d + k) (subEquiv T d v k u).val
  children k := subChildren T d v k

theorem subtree_nonterminal (T : LevelTree) (hT : NoTerminalVertices T) (d : ℕ) (v : Vertex T d) :
    NoTerminalVertices (subtree T d v) :=
  fun k u => hT (d + k) (subEquiv T d v k u).val

private theorem step_mk_congr {n₁ n₂ : ℕ} (hn : n₁ = n₂) {k₁ : Fin n₁} {k₂ : Fin n₂}
    (hk : HEq k₁ k₂) {b₁ b₂ : Bool} (hb : b₁ = b₂) :
    IdealDesign.Step.mk n₁ k₁ b₁ = IdealDesign.Step.mk n₂ k₂ b₂ := by
  subst hn; subst hk; subst hb; rfl

private theorem sign_congr (T : LevelTree) (m : ℕ) {v₁ v₂ : Vertex T m} (hv : v₁ = v₂)
    {k₁ : Fin (T.kinkCount m v₁)} {k₂ : Fin (T.kinkCount m v₂)} (hk : HEq k₁ k₂) :
    T.sign m v₁ k₁ = T.sign m v₂ k₂ := by
  subst hv; subst hk; rfl

theorem subtree_vertexPath (T : LevelTree) (d : ℕ) (v : Vertex T d) (k : ℕ)
    (u : Vertex (subtree T d v) k) :
    IdealAdapter.vertexPath T (d + k) (subEquiv T d v k u).val =
      IdealAdapter.vertexPath T d v ++ IdealAdapter.vertexPath (subtree T d v) k u := by
  induction k with
  | zero =>
    have hu : (subEquiv T d v 0 u).val = v := rfl
    rw [hu]; simp [IdealAdapter.vertexPath]
  | succ k ih =>
    let w := (subEquiv T d v (k + 1) u).val
    let p := T.children (d + k) w
    let q : SubVertex T d v k := ⟨p.1, (subEquiv T d v (k + 1) u).property⟩
    let u0 : Vertex (subtree T d v) k := (subEquiv T d v k).symm q
    have hpar_sub : IdealAdapter.parent (subtree T d v) k u = u0 := rfl
    have hq_eq : subEquiv T d v k u0 = q := (subEquiv T d v k).apply_symm_apply q
    have hpar_val : (subEquiv T d v k u0).val = p.1 := congrArg Subtype.val hq_eq
    have hch_snd : HEq ((subtree T d v).children k u).2 p.2 := by
      dsimp only [subtree, subChildren, Equiv.trans_apply]; exact cast_heq _ _
    have hstep : IdealAdapter.vertexStep (subtree T d v) k u = IdealAdapter.vertexStep T (d + k) w := by
      unfold IdealAdapter.vertexStep
      exact step_mk_congr (congrArg (T.kinkCount (d + k)) hpar_val) hch_snd
        (sign_congr T (d + k) hpar_val hch_snd)
    change IdealAdapter.vertexPath T ((d + k) + 1) w = _
    rw [IdealAdapter.vertexPath_succ, IdealAdapter.vertexPath_succ, hpar_sub, hstep]
    change IdealAdapter.vertexPath T (d + k) p.1 ++ _ = _
    rw [← hpar_val, ih u0, List.append_assoc]

private theorem vertexPath_cast (T : LevelTree) {n m : ℕ} (h : n = m) (i : Vertex T n) :
    IdealAdapter.vertexPath T n i =
      IdealAdapter.vertexPath T m (Equiv.cast (congrArg (fun k => Vertex T k) h) i) := by
  subst h; rfl

/-- Purely combinatorial constant-tree `OrderedAssociation T` on ANY nonterminal tree `T`. -/
def constantOrderedAssociation (T : LevelTree) (hT : NoTerminalVertices T) :
    OrderedAssociation T where
  base_infinite := hT
  trees := fun _ => T
  infinite := fun _ => hT
  prefix_coherent := fun _ _ _ _ => rfl
  top := fun _ _ _ => rfl
  count := fun e => T.width (startDepth e)
  rootOrder := fun _ => Equiv.refl _
  packageTree := fun e i => subtree T (startDepth e) i
  package_infinite := fun e i => subtree_nonterminal T hT (startDepth e) i
  generatorCount := fun e => T.width (ActualAlphaDesign.blockDepth e)
  generatorOrder := fun e =>
    have hlen : ActualAlphaDesign.blockDepth e = startDepth e + 6 := by
      simp [ActualAlphaDesign.blockDepth, startDepth]; omega
    (Equiv.cast (congrArg (fun k => Vertex T k) hlen)).trans
      (({ toFun := fun w => ⟨treeAncestor T (startDepth e) 6 w, ⟨w, rfl⟩⟩
          invFun := fun p => p.2.val
          left_inv := fun _ => rfl
          right_inv := fun ⟨_i, ⟨_w, hw⟩⟩ => by subst hw; rfl } :
          Vertex T (startDepth e + 6) ≃
            Σ i : Vertex T (startDepth e), SubVertex T (startDepth e) i 6).trans
        (Equiv.sigmaCongrRight fun i =>
          (subEquiv T (startDepth e) i 6).symm.trans ((subtree T (startDepth e) i).children 5)))
  terminalOrder := fun _ => Equiv.refl _
  childOrder := fun e _b =>
    Equiv.cast (congrArg (fun k => Vertex T k) (by simp [startDepth, ActualAlphaDesign.blockDepth]))
  local_paths := by
    intro e d _
    ext p; simp only [mem_range, mem_iUnion, mem_image]
    constructor
    · rintro ⟨w, rfl⟩
      let i := treeAncestor T (startDepth e) d w
      let u := (subEquiv T (startDepth e) i d).symm ⟨w, rfl⟩
      refine ⟨i, IdealAdapter.vertexPath (subtree T (startDepth e) i) d u, ⟨u, rfl⟩, ?_⟩
      have hw : (subEquiv T (startDepth e) i d u).val = w :=
        congrArg Subtype.val ((subEquiv T (startDepth e) i d).apply_symm_apply ⟨w, rfl⟩)
      exact (subtree_vertexPath T (startDepth e) i d u).symm.trans
        (congrArg (IdealAdapter.vertexPath T (startDepth e + d)) hw)
    · rintro ⟨i, _, ⟨u, rfl⟩, rfl⟩
      exact ⟨(subEquiv T (startDepth e) i d u).val, subtree_vertexPath T (startDepth e) i d u⟩
  terminal_path := by
    intro e j
    have hlen : ActualAlphaDesign.blockDepth e = startDepth e + 6 := by
      simp [ActualAlphaDesign.blockDepth, startDepth]; omega
    let w : Vertex T (startDepth e + 6) := Equiv.cast (congrArg (fun k => Vertex T k) hlen) j
    let i := treeAncestor T (startDepth e) 6 w
    let u := (subEquiv T (startDepth e) i 6).symm ⟨w, rfl⟩
    have hw : (subEquiv T (startDepth e) i 6 u).val = w :=
      congrArg Subtype.val ((subEquiv T (startDepth e) i 6).apply_symm_apply ⟨w, rfl⟩)
    have hinv : ((subtree T (startDepth e) i).children 5).symm
        ((subtree T (startDepth e) i).children 5 u) = u :=
      ((subtree T (startDepth e) i).children 5).symm_apply_apply u
    change IdealAdapter.vertexPath T (ActualAlphaDesign.blockDepth e) j =
      IdealAdapter.vertexPath T (startDepth e) i ++
        IdealAdapter.vertexPath (subtree T (startDepth e) i) 6
          (((subtree T (startDepth e) i).children 5).symm ((subtree T (startDepth e) i).children 5 u))
    rw [hinv, ← subtree_vertexPath T (startDepth e) i 6 u, hw]
    exact vertexPath_cast T hlen j
  child_path := fun e b i =>
    vertexPath_cast T (by simp [startDepth, ActualAlphaDesign.blockDepth]) i

/-- TRIVIALITY OF LEAF `O`: `OrderedAssociation T` is unconditionally inhabited for EVERY
nonterminal tree `T` with zero geometric input. -/
theorem o_trivial_every_nonterminal (T : LevelTree) (hT : NoTerminalVertices T) :
    Nonempty (OrderedAssociation T) :=
  ⟨constantOrderedAssociation T hT⟩

end Poincare4D.R10X
