import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! C2 part 1 (H3c algebra): elementary handle-pass operations on `Fin n → ℤ`
(unit slides `e_i ↦ e_i ± e_j`, sign flips `e_i ↦ -e_i`, swaps `swap i j`),
their inverses, list evaluation, lifting along `Fin.succ`, and repeated slides. -/
noncomputable section
set_option autoImplicit false
open scoped BigOperators

namespace Poincare4D.H3X.C2

/-- Elementary handle-pass operations on `Fin n`. -/
inductive ElemOp (n : ℕ) where
  | unitSlide (i j : Fin n) (hij : i ≠ j) (add : Bool)
  | signFlip (i : Fin n)
  | swap (i j : Fin n)
  deriving DecidableEq

def sgn (add : Bool) : ℤ := if add then 1 else -1

/-- Linear automorphism induced by one elementary operation (acting on row coordinates). -/
def ElemOp.toEquiv {n : ℕ} : ElemOp n → ((Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ))
  | .unitSlide i j hij add =>
    { toFun := fun v l => if l = j then v j + sgn add * v i else v l
      invFun := fun v l => if l = j then v j - sgn add * v i else v l
      map_add' := fun u v => by funext l; by_cases h : l = j <;> simp [h]; ring
      map_smul' := fun c v => by funext l; by_cases h : l = j <;> simp [h]; ring
      left_inv := fun v => by funext l; by_cases h : l = j <;> simp [h, hij]
      right_inv := fun v => by funext l; by_cases h : l = j <;> simp [h, hij] }
  | .signFlip i =>
    { toFun := fun v l => if l = i then -v i else v l
      invFun := fun v l => if l = i then -v i else v l
      map_add' := fun u v => by funext l; by_cases h : l = i <;> simp [h]; ring
      map_smul' := fun c v => by funext l; by_cases h : l = i <;> simp [h]
      left_inv := fun v => by funext l; by_cases h : l = i <;> simp [h]
      right_inv := fun v => by funext l; by_cases h : l = i <;> simp [h] }
  | .swap i j => LinearEquiv.funCongrLeft ℤ ℤ (Equiv.swap i j)

def ElemOp.inv {n : ℕ} : ElemOp n → ElemOp n
  | .unitSlide i j hij add => .unitSlide i j hij (!add)
  | .signFlip i => .signFlip i
  | .swap i j => .swap i j

theorem ElemOp.toEquiv_inv {n : ℕ} (op : ElemOp n) : op.inv.toEquiv = op.toEquiv.symm := by
  cases op with
  | unitSlide i j hij add =>
    ext v l; by_cases h : l = j
    · subst h; cases add <;> simp [ElemOp.inv, ElemOp.toEquiv, sgn, sub_eq_add_neg]
    · simp [ElemOp.inv, ElemOp.toEquiv, h]
  | signFlip i => ext v l; simp [ElemOp.inv, ElemOp.toEquiv]
  | swap i j => ext v l; simp [ElemOp.inv, ElemOp.toEquiv, LinearEquiv.funCongrLeft]

def evalOps {n : ℕ} (ops : List (ElemOp n)) : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
  ops.foldr (fun op acc => op.toEquiv.trans acc) (LinearEquiv.refl ℤ _)

@[simp] theorem evalOps_nil {n : ℕ} : evalOps ([] : List (ElemOp n)) = LinearEquiv.refl ℤ _ := rfl

@[simp] theorem evalOps_cons {n : ℕ} (op : ElemOp n) (rest : List (ElemOp n)) :
    evalOps (op :: rest) = op.toEquiv.trans (evalOps rest) := rfl

theorem evalOps_append {n : ℕ} (l₁ l₂ : List (ElemOp n)) :
    evalOps (l₁ ++ l₂) = (evalOps l₁).trans (evalOps l₂) := by
  induction l₁ with
  | nil => rfl
  | cons op rest ih => simp only [List.cons_append, evalOps_cons, ih]; rfl

def invOps {n : ℕ} (ops : List (ElemOp n)) : List (ElemOp n) := (ops.map ElemOp.inv).reverse

theorem evalOps_invOps {n : ℕ} (ops : List (ElemOp n)) :
    evalOps (invOps ops) = (evalOps ops).symm := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    simp only [invOps, List.map_cons, List.reverse_cons, evalOps_append, evalOps_cons, evalOps_nil]
    change (evalOps (invOps rest)).trans (op.inv.toEquiv.trans (LinearEquiv.refl ℤ _)) = _
    rw [ih, ElemOp.toEquiv_inv]; rfl

theorem unitSlide_single {n : ℕ} (i j : Fin n) (hij : i ≠ j) (add : Bool) (r : Fin n) :
    (ElemOp.unitSlide i j hij add).toEquiv (Pi.single r (1 : ℤ)) =
      if r = i then Pi.single i 1 + sgn add • Pi.single j 1 else Pi.single r 1 := by
  funext l
  by_cases hri : r = i
  · subst hri
    by_cases hlj : l = j
    · subst hlj; simp [ElemOp.toEquiv, hij.symm]
    · by_cases hli : l = r <;> simp [ElemOp.toEquiv, hlj, hli, hij]
  · by_cases hlj : l = j
    · subst hlj; simp [ElemOp.toEquiv, hri, Ne.symm hri]
    · simp [ElemOp.toEquiv, hri, hlj]

theorem signFlip_single {n : ℕ} (i r : Fin n) :
    (ElemOp.signFlip i).toEquiv (Pi.single r (1 : ℤ)) =
      if r = i then -(Pi.single i 1) else Pi.single r 1 := by
  funext l
  by_cases hri : r = i
  · subst hri; by_cases hli : l = r <;> simp [ElemOp.toEquiv, hli]
  · by_cases hli : l = i
    · subst hli; simp [ElemOp.toEquiv, hri, Ne.symm hri]
    · simp [ElemOp.toEquiv, hri, hli]

theorem swap_single {n : ℕ} (i j r : Fin n) :
    (ElemOp.swap i j).toEquiv (Pi.single r (1 : ℤ)) = Pi.single (Equiv.swap i j r) 1 := by
  funext l
  change (Pi.single r (1 : ℤ) : Fin n → ℤ) (Equiv.swap i j l) =
    (Pi.single (Equiv.swap i j r) (1 : ℤ) : Fin n → ℤ) l
  simp only [Pi.single_apply, Equiv.swap_apply_eq_iff]

theorem apply_eq_sum_single {n : ℕ} (e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) (v : Fin n → ℤ) (c : Fin n) :
    e v c = ∑ r : Fin n, v r * e (Pi.single r 1) c := by
  have hv : v = ∑ r : Fin n, v r • Pi.single r (1 : ℤ) := by
    funext l; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul]; rfl

def ElemOp.liftSucc {n : ℕ} : ElemOp n → ElemOp (n+1)
  | .unitSlide i j hij add => .unitSlide i.succ j.succ (fun h => hij (Fin.succ_inj.mp h)) add
  | .signFlip i => .signFlip i.succ
  | .swap i j => .swap i.succ j.succ

def zCons {n : ℕ} (a : ℤ) (v : Fin n → ℤ) : Fin (n+1) → ℤ :=
  Fin.cons (α := fun _ => ℤ) a v

theorem liftSucc_toEquiv_cons {n : ℕ} (op : ElemOp n) (a : ℤ) (v : Fin n → ℤ) :
    op.liftSucc.toEquiv (zCons a v) = zCons a (op.toEquiv v) := by
  cases op with
  | unitSlide i j hij add =>
    funext l; refine Fin.cases ?_ ?_ l
    · simp [ElemOp.liftSucc, ElemOp.toEquiv, zCons, (Fin.succ_ne_zero j).symm]
    · intro k; by_cases h : k = j <;> simp [ElemOp.liftSucc, ElemOp.toEquiv, zCons, h]
  | signFlip i =>
    funext l; refine Fin.cases ?_ ?_ l
    · simp [ElemOp.liftSucc, ElemOp.toEquiv, zCons, (Fin.succ_ne_zero i).symm]
    · intro k; by_cases h : k = i <;> simp [ElemOp.liftSucc, ElemOp.toEquiv, zCons, h]
  | swap i j =>
    funext l; refine Fin.cases ?_ ?_ l
    · change zCons a v (Equiv.swap i.succ j.succ 0) = a
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]; rfl
    · intro k
      change zCons a v (Equiv.swap i.succ j.succ k.succ) = v (Equiv.swap i j k)
      by_cases h1 : k = i
      · subst h1; simp [zCons]
      · by_cases h2 : k = j
        · subst h2; simp [zCons]
        · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_inj.ne.mpr h1) (Fin.succ_inj.ne.mpr h2),
              Equiv.swap_apply_of_ne_of_ne h1 h2]; rfl

theorem evalOps_liftSucc_cons {n : ℕ} (ops : List (ElemOp n)) (a : ℤ) (v : Fin n → ℤ) :
    evalOps (ops.map ElemOp.liftSucc) (zCons a v) = zCons a (evalOps ops v) := by
  induction ops generalizing v with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.map_cons, evalOps_cons, LinearEquiv.trans_apply]
    rw [liftSucc_toEquiv_cons, ih]

def repeatSlide {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℤ) : List (ElemOp n) :=
  List.replicate c.natAbs (ElemOp.unitSlide i j hij (decide (0 ≤ c)))

theorem evalOps_repeatSlide {n : ℕ} (i j : Fin n) (hij : i ≠ j) (c : ℤ) (r : Fin n) :
    evalOps (repeatSlide i j hij c) (Pi.single r (1 : ℤ)) =
      if r = i then Pi.single i 1 + c • Pi.single j 1 else Pi.single r 1 := by
  unfold repeatSlide
  suffices hrep : ∀ (m : ℕ) (add : Bool) (r : Fin n),
      evalOps (List.replicate m (ElemOp.unitSlide i j hij add)) (Pi.single r (1 : ℤ)) =
        if r = i then Pi.single i 1 + ((m : ℤ) * sgn add) • Pi.single j 1 else Pi.single r 1 by
    rw [hrep]
    by_cases hri : r = i
    · simp only [hri, ↓reduceIte]
      congr 2
      by_cases hc : 0 ≤ c
      · simp [hc, sgn, Int.natAbs_of_nonneg hc]
      · have hle : c ≤ 0 := le_of_not_ge hc
        simp only [hc, decide_false, sgn, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one]
        exact Int.ofNat_natAbs_of_nonpos hle |> fun h => by omega
    · simp [hri]
  intro m add
  induction m with
  | zero => intro r; by_cases hri : r = i <;> simp [evalOps_nil, hri]
  | succ m ih =>
    intro r
    simp only [List.replicate_succ, evalOps_cons, LinearEquiv.trans_apply]
    rw [unitSlide_single]
    by_cases hri : r = i
    · subst hri
      simp only [↓reduceIte, map_add, map_smul, ih r, ih j, hij.symm]
      rw [add_assoc, ← add_smul]
      congr 2; push_cast; ring
    · simp [hri, ih r]

end Poincare4D.H3X.C2
