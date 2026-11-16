import C2AOps
import Mathlib.Data.Int.GCD
import Lean.Elab.Tactic.Omega

namespace Poincare4D.H2.C2Algebra
open Matrix

def rowAct {m : ℕ} (a : Fin m → ℤ) (L : List (ColOp m)) : Fin m → ℤ :=
  vecMul a (colOpsMatrix L)

@[simp] theorem rowAct_nil {m : ℕ} (a : Fin m → ℤ) : rowAct a [] = a := by
  simp [rowAct]

theorem rowAct_append {m : ℕ} (a : Fin m → ℤ) (L K : List (ColOp m)) :
    rowAct a (L ++ K) = rowAct (rowAct a L) K := by
  simp [rowAct, vecMul_vecMul]

theorem rowAct_slide {m : ℕ} (a : Fin m → ℤ) (i j : Fin m) (h : i ≠ j)
    (c : ℤ) (k : Fin m) :
    rowAct a [.slide i j h c] k = if k = j then a j + c * a i else a k := by
  simp only [rowAct, colOpsMatrix_cons, colOpsMatrix_nil, Matrix.mul_one]
  change ((show Matrix (Fin 1) (Fin m) ℤ from fun _ => a) * ColOp.toMatrix (.slide i j h c)) 0 k = _
  exact mul_slide _ i j h c 0 k

theorem rowAct_swap {m : ℕ} (a : Fin m → ℤ) (i j k : Fin m) :
    rowAct a [.swap i j] k = a (Equiv.swap i j k) := by
  simp only [rowAct, colOpsMatrix_cons, colOpsMatrix_nil, Matrix.mul_one]
  change ((show Matrix (Fin 1) (Fin m) ℤ from fun _ => a) * ColOp.toMatrix (.swap i j)) 0 k = _
  exact mul_swap _ i j 0 k

/-- Simultaneously clear any finite set of entries divisible by the fixed pivot. -/
theorem row_clear_divisible {m : ℕ} (a : Fin m → ℤ) (p : Fin m)
    (hd : ∀ j, a p ∣ a j) (S : Finset (Fin m)) (hp : p ∉ S) :
    ∃ L : List (ColOp m), ∀ j, rowAct a L j = if j ∈ S then 0 else a j := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | @insert j S hj ih =>
    have hps : p ∉ S := by intro h; exact hp (Finset.mem_insert_of_mem h)
    have hjp : p ≠ j := by intro h; subst j; exact hp (Finset.mem_insert_self _ _)
    obtain ⟨L, hL⟩ := ih hps
    let c := -(a j / a p)
    refine ⟨L ++ [.slide p j hjp c], ?_⟩
    intro k
    rw [rowAct_append, rowAct_slide, hL j, hL p]
    simp only [hj, hps, ↓reduceIte]
    by_cases hk : k = j
    · subst k
      simp only [Finset.mem_insert_self, ↓reduceIte]
      have he := Int.emod_add_ediv_mul (a j) (a p)
      rw [Int.emod_eq_zero_of_dvd (hd j)] at he
      dsimp [c]
      rw [neg_mul]
      omega
    · simp [hk, hL, Finset.mem_insert]

/-- Euclidean descent on the absolute value of a nonzero prescribed pivot. -/
theorem row_reduce_pivot {m : ℕ} (a : Fin m → ℤ) (p : Fin m) (hp : a p ≠ 0) :
    ∃ L : List (ColOp m), ∀ j, j ≠ p → rowAct a L j = 0 := by
  classical
  generalize hn : (a p).natAbs = N
  induction N using Nat.strong_induction_on generalizing a with
  | h N ih =>
    by_cases hd : ∀ j, a p ∣ a j
    · obtain ⟨L, hL⟩ := row_clear_divisible a p hd (Finset.univ.erase p) (by simp)
      exact ⟨L, fun j hj => by simpa [hj] using hL j⟩
    · push Not at hd
      obtain ⟨j, hj⟩ := hd
      have hjp : p ≠ j := by intro h; subst j; exact hj (dvd_refl _)
      let K : List (ColOp m) := [.slide p j hjp (-(a j / a p)), .swap p j]
      let b := rowAct a K
      have hb : b p = a j % a p := by
        change rowAct a ([.slide p j hjp (-(a j / a p))] ++ [.swap p j]) p = _
        rw [rowAct_append, rowAct_swap]
        simp only [Equiv.swap_apply_left, rowAct_slide, ↓reduceIte]
        have he := Int.emod_add_ediv_mul (a j) (a p)
        rw [neg_mul]
        omega
      have hb0 : b p ≠ 0 := by
        rw [hb]
        exact fun h => hj (Int.dvd_of_emod_eq_zero h)
      have hlt : (b p).natAbs < N := by
        rw [hb, ← hn]
        have he := Int.emod_lt (a j) hp
        have hnon := Int.emod_nonneg (a j) hp
        have hc := Int.natAbs_of_nonneg hnon
        omega
      obtain ⟨L, hL⟩ := ih _ hlt b hb0 rfl
      exact ⟨K ++ L, fun k hk => by rw [rowAct_append]; exact hL k hk⟩

/-- Concentration works at any prescribed coordinate, including initially zero pivots. -/
theorem row_concentrate {m : ℕ} (a : Fin m → ℤ) (p : Fin m) :
    ∃ L : List (ColOp m), ∀ j, j ≠ p → rowAct a L j = 0 := by
  classical
  by_cases h : ∀ j, a j = 0
  · exact ⟨[], fun j _ => by simpa using h j⟩
  · push Not at h
    obtain ⟨j, hj⟩ := h
    let K : List (ColOp m) := [.swap j p]
    have hp : rowAct a K p ≠ 0 := by simpa [K, rowAct_swap] using hj
    obtain ⟨L, hL⟩ := row_reduce_pivot (rowAct a K) p hp
    exact ⟨K ++ L, fun k hk => by rw [rowAct_append]; exact hL k hk⟩

/-- Column operations preserve whether a row is zero. -/
theorem rowAct_eq_zero_iff {m : ℕ} (a : Fin m → ℤ) (L : List (ColOp m)) :
    rowAct a L = 0 ↔ a = 0 := by
  constructor
  · intro h
    calc
      a = rowAct a (L ++ inverseOps L) := by simp [rowAct]
      _ = rowAct (rowAct a L) (inverseOps L) := rowAct_append _ _ _
      _ = 0 := by rw [h]; simp [rowAct]
  · intro h; subst a; simp [rowAct]

end Poincare4D.H2.C2Algebra
