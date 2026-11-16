import C2ALift
import Mathlib.LinearAlgebra.LinearIndependent.Basic

namespace Poincare4D.H2.C2Algebra
open Matrix

/-- A vector with zero prefix is a linear combination of the suffix columns. -/
theorem mulVec_eq_suffix_sum {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (r : ℕ) (w : Fin m → ℤ) (hw : ∀ j, j.val < r → w j = 0) :
    A.mulVec w = ∑ j : {j : Fin m // r ≤ j.val}, w j.val • (fun i => A i j.val) := by
  classical
  ext i
  change (∑ j, A i j * w j) = _
  calc
    _ = ∑ j ∈ Finset.univ.filter (fun j : Fin m => r ≤ j.val), A i j * w j := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hj
      have h : j.val < r := by simpa using hj
      simp [hw j h]
    _ = ∑ j : {j : Fin m // r ≤ j.val}, A i j.val * w j.val :=
      Finset.sum_subtype _ (by simp) _
    _ = _ := by simp [Finset.sum_apply, mul_comm]

/-- Linear independence of suffix columns, expressed with full coordinate vectors. -/
theorem suffix_independent_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ) (r : ℕ) :
    LinearIndependent ℤ (fun j : {j : Fin m // r ≤ j.val} => fun i => A i j.val) ↔
    ∀ w : Fin m → ℤ, (∀ j, j.val < r → w j = 0) → A.mulVec w = 0 → w = 0 := by
  classical
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h w hw hz
    have hc := h (fun j => w j.val) ((mulVec_eq_suffix_sum A r w hw).symm.trans hz)
    ext j
    by_cases hj : j.val < r
    · exact hw j hj
    · exact hc ⟨j, by omega⟩
  · intro h c hc
    let w : Fin m → ℤ := fun j => if hj : r ≤ j.val then c ⟨j, hj⟩ else 0
    have hw : ∀ j, j.val < r → w j = 0 := by
      intro j hj; simp [w, Nat.not_le.mpr hj]
    have hz : A.mulVec w = 0 := by
      rw [mulVec_eq_suffix_sum A r w hw]
      have hcoeff : ∀ j : {j : Fin m // r ≤ j.val}, w j.val = c j :=
        fun j => dif_pos j.property
      simpa only [hcoeff] using hc
    have he := h w hw hz
    intro j
    simpa [w, j.property] using congrFun he j.val

/-- A zero prefix contributes nothing to matrix-vector multiplication. -/
theorem mulVec_zero_of_prefix_support {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (r : ℕ) (hA : ∀ i j, j.val < r → A i j = 0)
    (w : Fin m → ℤ) (hw : ∀ j, r ≤ j.val → w j = 0) : A.mulVec w = 0 := by
  ext i
  change (∑ j, A i j * w j) = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j.val < r
  · simp [hA i j hj]
  · simp [hw j (by omega)]

/-- For a reduced matrix the kernel consists precisely of prefix-supported vectors. -/
theorem reduced_kernel_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (r : ℕ) (hA : ∀ i j, j.val < r → A i j = 0)
    (hI : LinearIndependent ℤ (fun j : {j : Fin m // r ≤ j.val} => fun i => A i j.val))
    (w : Fin m → ℤ) : A.mulVec w = 0 ↔ ∀ j, r ≤ j.val → w j = 0 := by
  classical
  constructor
  · intro hz
    let u : Fin m → ℤ := fun j => if r ≤ j.val then w j else 0
    have hu : ∀ j, j.val < r → u j = 0 := by
      intro j hj; simp [u, Nat.not_le.mpr hj]
    have hAu : A.mulVec u = A.mulVec w := by
      ext i
      change (∑ j, A i j * u j) = ∑ j, A i j * w j
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : r ≤ j.val
      · simp [u, hj]
      · simp [u, hj, hA i j (by omega)]
    have he := (suffix_independent_iff A r).mp hI u hu (hAu.trans hz)
    intro j hj
    simpa [u, hj] using congrFun he j
  · exact mulVec_zero_of_prefix_support A r hA w

end Poincare4D.H2.C2Algebra
