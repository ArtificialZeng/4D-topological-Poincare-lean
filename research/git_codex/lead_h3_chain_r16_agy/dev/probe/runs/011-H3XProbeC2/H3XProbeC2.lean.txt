import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! C2 (H3c algebra): every `ℤ`-linear automorphism `(Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)`
is a finite composition of unit slides (`e_i ↦ e_i ± e_j`, `i ≠ j`), sign flips (`e_i ↦ -e_i`),
and transpositions (`swap i j`). Zero determinants, zero matrix library overhead. -/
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

def evalOps {n : ℕ} : List (ElemOp n) → ((Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ))
  | [] => LinearEquiv.refl ℤ _
  | op :: rest => op.toEquiv.trans (evalOps rest)

theorem evalOps_append {n : ℕ} (l₁ l₂ : List (ElemOp n)) :
    evalOps (l₁ ++ l₂) = (evalOps l₁).trans (evalOps l₂) := by
  induction l₁ with
  | nil => rfl
  | cons op rest ih => simp only [List.cons_append, evalOps, ih]; rfl

def invOps {n : ℕ} (ops : List (ElemOp n)) : List (ElemOp n) := (ops.map ElemOp.inv).reverse

theorem evalOps_invOps {n : ℕ} (ops : List (ElemOp n)) :
    evalOps (invOps ops) = (evalOps ops).symm := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    simp only [invOps, List.map_cons, List.reverse_cons, evalOps_append, evalOps]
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

def col0Norm {n : ℕ} (e : (Fin (n+1) → ℤ) ≃ₗ[ℤ] (Fin (n+1) → ℤ)) : ℕ :=
  ∑ r : Fin (n+1), (e (Pi.single r 1) 0).natAbs

private theorem abs_step_lt (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hle : a.natAbs ≤ b.natAbs) :
    ∃ add : Bool, (b + sgn add * a).natAbs < b.natAbs := by
  by_cases hsign : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0)
  · exact ⟨false, by simp only [sgn, Bool.false_eq_true, ↓reduceIte, neg_one_mul]; omega⟩
  · exact ⟨true, by simp only [sgn, ↓reduceIte, one_mul]; omega⟩

private theorem reduce_col0_aux {n : ℕ} :
    ∀ k : ℕ, ∀ e : (Fin (n+1) → ℤ) ≃ₗ[ℤ] (Fin (n+1) → ℤ), col0Norm e ≤ k →
      ∃ ops : List (ElemOp (n+1)),
        let e' := (evalOps ops).trans e
        e' (Pi.single 0 1) 0 = 1 ∧ ∀ r : Fin n, e' (Pi.single r.succ 1) 0 = 0 := by
  intro k
  induction k with
  | zero =>
    intro e hk
    have hsum : ∑ r : Fin (n+1), e.symm (Pi.single 0 1) r * e (Pi.single r 1) 0 = 1 := by
      have h1 := apply_eq_sum_single e (e.symm (Pi.single 0 1)) 0; simp at h1; exact h1.symm
    have hall : ∀ r : Fin (n+1), e (Pi.single r 1) 0 = 0 := fun r =>
      Int.natAbs_eq_zero.mp (Finset.sum_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk) r (Finset.mem_univ r))
    simp [hall] at hsum
  | succ k ih =>
    intro e hk
    by_cases htwo : ∃ r₁ r₂ : Fin (n+1), r₁ ≠ r₂ ∧
        e (Pi.single r₁ 1) 0 ≠ 0 ∧ e (Pi.single r₂ 1) 0 ≠ 0
    · obtain ⟨r₁, r₂, hne, h1, h2⟩ := htwo
      have hpair : ∃ i j : Fin (n+1), i ≠ j ∧ e (Pi.single i 1) 0 ≠ 0 ∧
          e (Pi.single j 1) 0 ≠ 0 ∧ (e (Pi.single j 1) 0).natAbs ≤ (e (Pi.single i 1) 0).natAbs := by
        by_cases hle : (e (Pi.single r₁ 1) 0).natAbs ≤ (e (Pi.single r₂ 1) 0).natAbs
        · exact ⟨r₂, r₁, hne.symm, h2, h1, hle⟩
        · exact ⟨r₁, r₂, hne, h1, h2, Nat.le_of_not_ge hle⟩
      obtain ⟨i, j, hij, hi, hj, hle⟩ := hpair
      obtain ⟨add, hlt⟩ := abs_step_lt (e (Pi.single j 1) 0) (e (Pi.single i 1) 0) hj hi hle
      let op := ElemOp.unitSlide i j hij add
      let e₁ := op.toEquiv.trans e
      have hnorm : col0Norm e₁ < col0Norm e := by
        unfold col0Norm
        apply Finset.sum_lt_sum
        · intro r _
          change (e (op.toEquiv (Pi.single r 1)) 0).natAbs ≤ (e (Pi.single r 1) 0).natAbs
          rw [unitSlide_single]; by_cases hri : r = i
          · subst hri; simp only [↓reduceIte, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            exact le_of_lt hlt
          · simp [hri]
        · refine ⟨i, Finset.mem_univ i, ?_⟩
          change (e (op.toEquiv (Pi.single i 1)) 0).natAbs < (e (Pi.single i 1) 0).natAbs
          rw [unitSlide_single]
          simpa only [↓reduceIte, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hlt
      obtain ⟨ops, h0, hsucc⟩ := ih e₁ (by omega)
      refine ⟨ops ++ [op], ?_, ?_⟩
      · change e (evalOps (ops ++ [op]) (Pi.single 0 1)) 0 = 1
        rw [evalOps_append]; exact h0
      · intro r; change e (evalOps (ops ++ [op]) (Pi.single r.succ 1)) 0 = 0
        rw [evalOps_append]; exact hsucc r
    · have htwo' : ∀ r₁ r₂ : Fin (n+1), r₁ ≠ r₂ → e (Pi.single r₁ 1) 0 ≠ 0 →
          e (Pi.single r₂ 1) 0 = 0 := by
        intro r₁ r₂ hne h1; by_contra h2; exact htwo ⟨r₁, r₂, hne, h1, h2⟩
      have hsum : ∑ r : Fin (n+1), e.symm (Pi.single 0 1) r * e (Pi.single r 1) 0 = 1 := by
        have h1 := apply_eq_sum_single e (e.symm (Pi.single 0 1)) 0; simp at h1; exact h1.symm
      have hex : ∃ r₀ : Fin (n+1), e (Pi.single r₀ 1) 0 ≠ 0 := by
        by_contra hall
        have hall' : ∀ r : Fin (n+1), e (Pi.single r 1) 0 = 0 := fun r => by
          by_contra hr; exact hall ⟨r, hr⟩
        simp [hall'] at hsum
      obtain ⟨r₀, hr₀⟩ := hex
      have hother : ∀ r : Fin (n+1), r ≠ r₀ → e (Pi.single r 1) 0 = 0 :=
        fun r hr => htwo' r₀ r hr.symm hr₀
      have hsingle : e.symm (Pi.single 0 1) r₀ * e (Pi.single r₀ 1) 0 = 1 := by
        have hs : ∑ r : Fin (n+1), e.symm (Pi.single 0 1) r * e (Pi.single r 1) 0 =
            e.symm (Pi.single 0 1) r₀ * e (Pi.single r₀ 1) 0 :=
          Finset.sum_eq_single r₀ (fun r _ hr => by rw [hother r hr, mul_zero])
            (fun h => (h (Finset.mem_univ r₀)).elim)
        exact hs.symm.trans hsum
      have hunit : e (Pi.single r₀ 1) 0 = 1 ∨ e (Pi.single r₀ 1) 0 = -1 := by
        rcases Int.eq_one_or_neg_one_of_mul_eq_one' hsingle with ⟨_, h⟩ | ⟨_, h⟩
        · exact Or.inl h
        · exact Or.inr h
      let sw := ElemOp.swap 0 r₀
      have hswap_succ (r : Fin n) : e (sw.toEquiv (Pi.single r.succ 1)) 0 = 0 := by
        rw [swap_single]; apply hother; intro heq
        exact Fin.succ_ne_zero r ((Equiv.swap 0 r₀).injective (heq.trans (Equiv.swap_apply_left 0 r₀).symm))
      rcases hunit with hpos | hneg
      · exact ⟨[sw], by change e (sw.toEquiv (Pi.single 0 1)) 0 = 1; rw [swap_single]; simp [hpos],
          fun r => by change e (sw.toEquiv (Pi.single r.succ 1)) 0 = 0; exact hswap_succ r⟩
      · refine ⟨[ElemOp.signFlip 0, sw], ?_, ?_⟩
        · change e (sw.toEquiv ((ElemOp.signFlip 0).toEquiv (Pi.single 0 1))) 0 = 1
          rw [signFlip_single]; simp only [↓reduceIte, map_neg, Pi.neg_apply]
          rw [swap_single]; simp [hneg]
        · intro r
          change e (sw.toEquiv ((ElemOp.signFlip 0).toEquiv (Pi.single r.succ 1))) 0 = 0
          rw [signFlip_single]; simp only [Fin.succ_ne_zero, ↓reduceIte]; exact hswap_succ r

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
    simp only [List.map_cons, evalOps, LinearEquiv.trans_apply]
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
  | zero => intro r; by_cases hri : r = i <;> simp [evalOps, hri]
  | succ m ih =>
    intro r
    simp only [List.replicate_succ, evalOps, LinearEquiv.trans_apply]
    rw [unitSlide_single]
    by_cases hri : r = i
    · subst hri
      simp only [↓reduceIte, map_add, map_smul, ih r, ih j, hij.symm]
      rw [add_assoc, ← add_smul]
      congr 2; push_cast; ring
    · simp [hri, ih r]

private theorem clear_row0 {n : ℕ} (e : (Fin (n+1) → ℤ) ≃ₗ[ℤ] (Fin (n+1) → ℤ))
    (h00 : e (Pi.single 0 1) 0 = 1)
    (hsucc : ∀ k : Fin n, e (Pi.single k.succ 1) = Pi.single k.succ 1) :
    ∃ ops : List (ElemOp (n+1)), (evalOps ops).trans e = LinearEquiv.refl ℤ _ := by
  have hclear : ∀ (m : ℕ) (hm : m ≤ n),
      ∃ ops : List (ElemOp (n+1)),
        let e' := (evalOps ops).trans e
        e' (Pi.single 0 1) 0 = 1 ∧
        (∀ k : Fin n, e' (Pi.single k.succ 1) = Pi.single k.succ 1) ∧
        ∀ k : Fin n, k.val < m → e' (Pi.single 0 1) k.succ = 0 := by
    intro m; induction m with
    | zero => intro _; exact ⟨[], h00, hsucc, fun k hk => (Nat.not_lt_zero _ hk).elim⟩
    | succ m ih =>
      intro hm
      obtain ⟨ops, h0, hs, hlt⟩ := ih (Nat.le_of_succ_le hm)
      let e' := (evalOps ops).trans e
      let km : Fin n := ⟨m, hm⟩
      let c := -(e' (Pi.single 0 1) km.succ)
      let step := repeatSlide 0 km.succ (Fin.succ_ne_zero km).symm c
      refine ⟨step ++ ops, ?_, ?_, ?_⟩
      · change e (evalOps (step ++ ops) (Pi.single 0 1)) 0 = 1
        rw [evalOps_append]; change e' (evalOps step (Pi.single 0 1)) 0 = 1
        rw [evalOps_repeatSlide]
        simp only [↓reduceIte, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hkm0 : e' (Pi.single km.succ 1) 0 = 0 := by rw [hs km]; simp
        rw [hkm0, mul_zero, add_zero]; exact h0
      · intro k
        change e (evalOps (step ++ ops) (Pi.single k.succ 1)) = Pi.single k.succ 1
        rw [evalOps_append]; change e' (evalOps step (Pi.single k.succ 1)) = Pi.single k.succ 1
        rw [evalOps_repeatSlide]; simp only [Fin.succ_ne_zero k, ↓reduceIte]; exact hs k
      · intro k hk
        change e (evalOps (step ++ ops) (Pi.single 0 1)) k.succ = 0
        rw [evalOps_append]; change e' (evalOps step (Pi.single 0 1)) k.succ = 0
        rw [evalOps_repeatSlide]
        simp only [↓reduceIte, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hkm : e' (Pi.single km.succ 1) = Pi.single km.succ 1 := hs km
        rw [hkm]
        by_cases hkeq : k = km
        · subst hkeq; simp [c]
        · have hlt' : k.val < m := by have : k.val ≠ m := fun h => hkeq (Fin.ext h); omega
          have h0k : e' (Pi.single 0 1) k.succ = 0 := hlt k hlt'
          have hne : k.succ ≠ km.succ := fun h => hkeq (Fin.succ_inj.mp h)
          rw [h0k, Pi.single_eq_of_ne hne]; simp
  obtain ⟨ops, h0, hs, hall⟩ := hclear n (le_refl n)
  refine ⟨ops, ?_⟩
  ext v l
  rw [apply_eq_sum_single]
  have hsingle : ∀ r : Fin (n+1), ((evalOps ops).trans e) (Pi.single r 1) = Pi.single r 1 := by
    intro r; refine Fin.cases ?_ ?_ r
    · funext j; refine Fin.cases (by simpa using h0) (fun k => by simp [hall k k.isLt]) j
    · exact hs
  simp [hsingle, Pi.single_apply]

theorem reduce_to_id : ∀ {n : ℕ} (e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)),
    ∃ ops : List (ElemOp n), (evalOps ops).trans e = LinearEquiv.refl ℤ _
  | 0, _ => ⟨[], by ext v l; exact l.elim0⟩
  | n + 1, e => by
    obtain ⟨ops1, h00, hcol0⟩ := reduce_col0_aux (col0Norm e) e (le_refl _)
    let e1 := (evalOps ops1).trans e
    have hzero0 : ∀ u : Fin (n+1) → ℤ, e1 u 0 = 0 → u 0 = 0 := by
      intro u hu
      have h1 := apply_eq_sum_single e1 u 0
      rw [Fin.sum_univ_succ] at h1
      have htail : ∑ k : Fin n, u k.succ * e1 (Pi.single k.succ 1) 0 = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hcol0 k, mul_zero]
      rw [h00, mul_one, htail, add_zero] at h1
      exact h1.symm.trans hu
    let sub : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
      { toFun := fun v j => e1 (zCons 0 v) j.succ
        invFun := fun w j => e1.symm (zCons 0 w) j.succ
        map_add' := fun u v => by
          funext j
          have hc : zCons 0 (u + v) = zCons 0 u + zCons 0 v := by
            funext l; refine Fin.cases (by simp [zCons]) (fun k => by simp [zCons]) l
          rw [hc, map_add]; rfl
        map_smul' := fun c v => by
          funext j
          have hc : zCons 0 (c • v) = c • zCons 0 v := by
            funext l; refine Fin.cases (by simp [zCons]) (fun k => by simp [zCons]) l
          rw [hc, map_smul]; rfl
        left_inv := fun v => by
          have h0 : e1 (zCons 0 v) 0 = 0 := by
            rw [apply_eq_sum_single, Fin.sum_univ_succ]
            simp only [zCons, Fin.cons_zero, zero_mul, zero_add]
            exact Finset.sum_eq_zero fun k _ => by rw [hcol0 k, mul_zero]
          have hc : zCons 0 (fun j => e1 (zCons 0 v) j.succ) = e1 (zCons 0 v) := by
            funext l; refine Fin.cases h0.symm (fun _ => rfl) l
          funext j; change e1.symm (zCons 0 (fun j => e1 (zCons 0 v) j.succ)) j.succ = v j
          rw [hc, LinearEquiv.symm_apply_apply]; rfl
        right_inv := fun w => by
          have hu0 : e1.symm (zCons 0 w) 0 = 0 := hzero0 _ (by simp [zCons])
          have hc : zCons 0 (fun j => e1.symm (zCons 0 w) j.succ) = e1.symm (zCons 0 w) := by
            funext l; refine Fin.cases hu0.symm (fun _ => rfl) l
          funext j; change e1 (zCons 0 (fun j => e1.symm (zCons 0 w) j.succ)) j.succ = w j
          rw [hc, LinearEquiv.apply_symm_apply]; rfl }
    obtain ⟨ops2, hsub⟩ := reduce_to_id sub
    let e2 := (evalOps (ops2.map ElemOp.liftSucc)).trans e1
    have he2_00 : e2 (Pi.single 0 1) 0 = 1 := by
      have h0c : Pi.single (0 : Fin (n+1)) (1 : ℤ) = zCons 1 (0 : Fin n → ℤ) := by
        funext l; refine Fin.cases (by simp [zCons]) (fun k => by simp [zCons]) l
      change e1 (evalOps (ops2.map ElemOp.liftSucc) (Pi.single 0 1)) 0 = 1
      rw [h0c, evalOps_liftSucc_cons, map_zero, ← h0c]; exact h00
    have he2_succ : ∀ k : Fin n, e2 (Pi.single k.succ 1) = Pi.single k.succ 1 := by
      intro k
      have hkc : Pi.single k.succ (1 : ℤ) = zCons 0 (Pi.single k (1 : ℤ)) := by
        funext l; refine Fin.cases (by simp [zCons]) (fun j => by simp [zCons, Pi.single_apply]) l
      funext l
      change e1 (evalOps (ops2.map ElemOp.liftSucc) (Pi.single k.succ (1 : ℤ))) l =
        (Pi.single k.succ (1 : ℤ) : Fin (n+1) → ℤ) l
      rw [hkc, evalOps_liftSucc_cons]
      refine Fin.cases ?_ ?_ l
      · rw [apply_eq_sum_single, Fin.sum_univ_succ]
        simp only [zCons, Fin.cons_zero, zero_mul, zero_add]
        exact Finset.sum_eq_zero fun j _ => by rw [hcol0 j, mul_zero]
      · intro j
        have hsub_app := congrFun (congrArg (fun f => f (Pi.single k (1 : ℤ))) hsub) j
        simpa [sub, zCons, Pi.single_apply] using hsub_app
    obtain ⟨ops3, he3⟩ := clear_row0 e2 he2_00 he2_succ
    refine ⟨ops3 ++ ops2.map ElemOp.liftSucc ++ ops1, ?_⟩
    rw [evalOps_append, evalOps_append]
    exact he3

/-- C2 MAIN THEOREM: every `ℤ`-linear automorphism of `Fin n → ℤ` is a product of elementary
unit slides (`±1`), sign flips, and swaps. -/
theorem exists_elemOps_eq {n : ℕ} (e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) :
    ∃ ops : List (ElemOp n), evalOps ops = e := by
  obtain ⟨ops, h⟩ := reduce_to_id e
  refine ⟨invOps ops, ?_⟩
  rw [evalOps_invOps]
  ext v l
  exact (congrFun (congrArg (fun f => f ((evalOps ops).symm v)) h) l).symm |> fun h1 => by simpa using h1

/-- Non-vacuity test on `[[2, 1], [1, 1]] ∈ GL₂(ℤ)`. -/
def testGL2 : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun v := ![2 * v 0 + v 1, v 0 + v 1]
  invFun w := ![w 0 - w 1, -w 0 + 2 * w 1]
  map_add' u v := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by funext i; fin_cases i <;> simp <;> ring
  left_inv v := by funext i; fin_cases i <;> simp <;> ring
  right_inv w := by funext i; fin_cases i <;> simp <;> ring

theorem testGL2_generated : ∃ ops : List (ElemOp 2), evalOps ops = testGL2 :=
  exists_elemOps_eq testGL2

end Poincare4D.H3X.C2
