import R3CInhabit

noncomputable section
set_option autoImplicit false
open scoped ContinuousMap
namespace Poincare4D.Row34R3.B5
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex)

private def singletonChildren (n : ℕ) : Fin n ≃ (Σ _ : Fin n, Fin 1) where
  toFun v := ⟨v,0⟩
  invFun := Sigma.fst
  left_inv _ := rfl
  right_inv := by
    rintro ⟨v,k⟩
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    rfl

private def width (Q : LevelTree) (n : Vertex Q 2 → ℕ) : ℕ → ℕ
  | 0 => Q.width 0
  | 1 => Q.width 1
  | 2 => Q.width 2
  | _+3 => Fintype.card (Σ v, Fin (n v))

private def count (Q : LevelTree) (n : Vertex Q 2 → ℕ) :
    (d : ℕ) → Fin (width Q n d) → ℕ
  | 0, v => Q.kinkCount 0 v
  | 1, v => Q.kinkCount 1 v
  | 2, v => n v
  | _+3, _ => 1

private def signs (Q : LevelTree) (n : Vertex Q 2 → ℕ) (s : ∀ v, Fin (n v) → Bool) :
    (d : ℕ) → (v : Fin (width Q n d)) → Fin (count Q n d v) → Bool
  | 0, v => Q.sign 0 v
  | 1, v => Q.sign 1 v
  | 2, v => s v
  | _+3, _ => fun _ => false

/-- Preserve the first two attachment bijections and install the prescribed
third-stage signs. The unused tail consists of unary successors of the new ports. -/
def crossingTree (Q : LevelTree) (n : Vertex Q 2 → ℕ) (s : ∀ v, Fin (n v) → Bool) :
    LevelTree where
  width := width Q n
  width_zero := Q.width_zero
  kinkCount := count Q n
  sign := signs Q n s
  children
    | 0 => Q.children 0
    | 1 => Q.children 1
    | 2 => (Fintype.equivFin _).symm
    | _+3 => singletonChildren _

theorem crossingTree_children0 (Q : LevelTree) (n : Vertex Q 2 → ℕ) (s : ∀ v, Fin (n v) → Bool) :
    (crossingTree Q n s).children 0 = Q.children 0 := rfl

theorem crossingTree_children1 (Q : LevelTree) (n : Vertex Q 2 → ℕ) (s : ∀ v, Fin (n v) → Bool) :
    (crossingTree Q n s).children 1 = Q.children 1 := rfl

theorem crossingTree_sign2 (Q : LevelTree) (n : Vertex Q 2 → ℕ) (s : ∀ v, Fin (n v) → Bool)
    (v : Vertex Q 2) : (crossingTree Q n s).sign 2 v = s v := rfl

open PlacementContractR3 Thm51Rows34

theorem crossingTree_low {Q : LevelTree} {n : Vertex Q 2 → ℕ} {s : ∀ v, Fin (n v) → Bool}
    (hQ : LowNonterminal Q 2) (hn : ∀ v, 0 < n v) : LowNonterminal (crossingTree Q n s) 2 := by
  intro d hd v
  interval_cases d
  · exact hQ 0 (by decide) v
  · exact hQ 1 (by decide) v
  · exact hn v

def movedCount {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E) (v : Vertex Q 2) :
    ℕ := (M.crossings (Q.children 1 v)).count

def movedSigns {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E) (v : Vertex Q 2)
    (i : Fin (movedCount M v)) : Bool :=
  let a := Q.children 1 v
  decide (Thm51Rows34.R2.intersectionSign (M.immersion a) (M.immersion a)
    ((M.crossings a).first i) ((M.crossings a).second i) = -1)

abbrev movedCrossingTree {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E) :=
  crossingTree Q (movedCount M) (movedSigns M)

theorem movedCrossingTree_count {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E)
    (a : PortIndex Q 1) :
    (movedCrossingTree M).kinkCount 2 ((Q.children 1).symm a) = (M.crossings a).count := by
  change (M.crossings (Q.children 1 ((Q.children 1).symm a))).count = _
  rw [Equiv.apply_symm_apply]

theorem crossingTree_pinned {Q : LevelTree} {n : Vertex Q 2 → ℕ} {s : ∀ v, Fin (n v) → Bool}
    (hQ : LowNonterminal Q 2) (hn : ∀ v, 0 < n v) :
    Nonempty {G : GeometricTower (crossingTree Q n s) 2 // BlockPin G} :=
  pinnedTower_nonempty _ _ (crossingTree_low hQ hn)

/-- A signed two-kink third stage changes the third block of the canonical unary host. -/
theorem crossingTree_twoKink_model :
    Nonempty {G : GeometricTower (crossingTree SmoothStageLead.unaryTree (fun _ => 2)
      (fun _ i => decide (i.val = 0))) 2 // BlockPin G} :=
  crossingTree_pinned (unary_low 2) (fun _ => by decide)

end Poincare4D.Row34R3.B5
