import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Int.DivMod
import Mathlib.Logic.Relation
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
namespace Poincare4D.H3X

open Matrix

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Products of slide matrices and orientation reversals, in the descending basis. -/
inductive SlideProduct : Matrix ι ι ℤ → Prop
  | one : SlideProduct 1
  | slide (t : TransvectionStruct ι ℤ) : SlideProduct t.toMatrix
  | signs (d : ι → ℤ) (h : ∀ i, IsUnit (d i)) : SlideProduct (diagonal d)
  | mul {A B : Matrix ι ι ℤ} : SlideProduct A → SlideProduct B → SlideProduct (A * B)


/-- A left or right elementary factor in a matrix factorization. -/
inductive SlideStep (M : Matrix ι ι ℤ) : Matrix ι ι ℤ → Prop
  | left (t : TransvectionStruct ι ℤ) : SlideStep M (t.toMatrix * M)
  | right (t : TransvectionStruct ι ℤ) : SlideStep M (M * t.toMatrix)

abbrev SlidePath (M N : Matrix ι ι ℤ) := Relation.ReflTransGen SlideStep M N

theorem SlidePath.left_step (M : Matrix ι ι ℤ) (i j : ι) (h : i ≠ j) (c : ℤ) :
    SlidePath M (transvection i j c * M) :=
  Relation.ReflTransGen.single (SlideStep.left ⟨i, j, h, c⟩)

theorem SlidePath.right_step (M : Matrix ι ι ℤ) (i j : ι) (h : i ≠ j) (c : ℤ) :
    SlidePath M (M * transvection i j c) :=
  Relation.ReflTransGen.single (SlideStep.right ⟨i, j, h, c⟩)

theorem SlidePath.det {M N : Matrix ι ι ℤ} (p : SlidePath M N) : N.det = M.det := by
  induction p with
  | refl => rfl
  | tail _ h ih =>
    cases h with
    | left t => rw [det_mul, t.det, one_mul, ih]
    | right t => rw [det_mul, t.det, mul_one, ih]

theorem SlidePath.pullback {M N : Matrix ι ι ℤ} (p : SlidePath M N)
    (h : SlideProduct N) : SlideProduct M := by
  induction p with
  | refl => exact h
  | @tail K L _ step ih =>
    apply ih
    cases step with
    | left t =>
      have hh := SlideProduct.mul (SlideProduct.slide t.inv) h
      rwa [← Matrix.mul_assoc, t.inv_mul, one_mul] at hh
    | right t =>
      have hh := SlideProduct.mul h (SlideProduct.slide t.inv)
      rwa [Matrix.mul_assoc, t.mul_inv, mul_one] at hh

private theorem move_pivot (M : Matrix ι ι ℤ) {i k : ι} (hik : i ≠ k) (j : ι) :
    ∃ N, SlidePath M N ∧ N i j = M k j := by
  let A : Matrix ι ι ℤ := transvection i k (1 : ℤ) * M
  let B : Matrix ι ι ℤ := transvection k i (-1 : ℤ) * A
  let N : Matrix ι ι ℤ := transvection i k (1 : ℤ) * B
  refine ⟨N, (SlidePath.left_step M i k hik 1).trans
    ((SlidePath.left_step A k i hik.symm (-1)).trans (SlidePath.left_step B i k hik 1)), ?_⟩
  change (transvection i k (1 : ℤ) * B) i j = _
  rw [transvection_mul_apply_same]
  change (transvection k i (-1 : ℤ) * A) i j + 1 * (transvection k i (-1 : ℤ) * A) k j = _
  rw [transvection_mul_apply_of_ne _ _ _ _ hik, transvection_mul_apply_same]
  change (transvection i k (1 : ℤ) * M) i j +
    1 * ((transvection i k (1 : ℤ) * M) k j + (-1) * (transvection i k (1 : ℤ) * M) i j) = _
  rw [transvection_mul_apply_of_ne _ _ _ _ hik.symm]
  ring

private theorem exists_pivot (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) (i j : ι) :
    ∃ N, SlidePath M N ∧ N i j ≠ 0 := by
  by_cases h : M i j = 0
  · obtain ⟨k, hk⟩ : ∃ k, M k j ≠ 0 := by
      by_contra! hh
      exact hM (det_eq_zero_of_column_eq_zero j hh)
    have hik : i ≠ k := fun hi => hk (hi ▸ h)
    obtain ⟨N, p, he⟩ := move_pivot M hik j
    exact ⟨N, p, he ▸ hk⟩
  · exact ⟨M, .refl, h⟩

private theorem first_column_divisible (M : Matrix ι ι ℤ) (hM : M.det ≠ 0)
    (i j : ι) :
    ∃ N, SlidePath M N ∧ N i j ≠ 0 ∧ ∀ k, N i j ∣ N k j := by
  classical
  obtain ⟨A, pA, hA⟩ := exists_pivot M hM i j
  let good : ℕ → Prop := fun n => ∃ N, SlidePath M N ∧ N i j ≠ 0 ∧ (N i j).natAbs = n
  have hg : ∃ n, good n := ⟨(A i j).natAbs, A, pA, hA, rfl⟩
  obtain ⟨N, pN, hN, hmin⟩ := Nat.find_spec hg
  refine ⟨N, pN, hN, fun k => ?_⟩
  by_cases hk : k = i
  · subst k
    exact dvd_refl _
  by_contra hnd
  have hr : N k j % N i j ≠ 0 := fun hz => hnd (Int.dvd_of_emod_eq_zero hz)
  let L := transvection k i (-(N k j / N i j)) * N
  have hL : L k j = N k j % N i j := by
    change (transvection k i (-(N k j / N i j)) * N) k j = _
    rw [transvection_mul_apply_same]
    have he := Int.mul_ediv_add_emod (N k j) (N i j)
    linear_combination -he
  obtain ⟨D, pD, hD⟩ := move_pivot L (Ne.symm hk) j
  have he : D i j = N k j % N i j := hD.trans hL
  have hsmall : (D i j).natAbs < (N i j).natAbs := by
    rw [he]
    have h₀ := Int.emod_nonneg (N k j) hN
    have h₁ := Int.emod_lt (N k j) hN
    exact_mod_cast (show ((N k j % N i j).natAbs : ℤ) < (N i j).natAbs by
      rw [Int.natAbs_of_nonneg h₀]
      exact h₁)
  have hgD : good (D i j).natAbs :=
    ⟨D, pN.trans ((SlidePath.left_step N k i hk _).trans pD), he ▸ hr, rfl⟩
  exact (Nat.not_lt_of_ge (Nat.find_min' hg hgD)) (hmin ▸ hsmall)

theorem clear_column (M : Matrix ι ι ℤ) (hM : M.det ≠ 0) (i j : ι) :
    ∃ N, SlidePath M N ∧ N i j ≠ 0 ∧ ∀ k, k ≠ i → N k j = 0 := by
  classical
  obtain ⟨A, pA, hA, hdiv⟩ := first_column_divisible M hM i j
  have reduce : ∀ s : Finset ι, (∀ k ∈ s, k ≠ i) →
      ∃ N, SlidePath A N ∧ N i j = A i j ∧
        (∀ k ∈ s, N k j = 0) ∧ (∀ k, k ∉ s → N k j = A k j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨A, .refl, rfl, by simp, fun _ _ => rfl⟩
    | @insert k s hk ih =>
      intro h
      have hki := h k (Finset.mem_insert_self k s)
      obtain ⟨N, pN, hp, hz, he⟩ := ih fun l hl => h l (Finset.mem_insert_of_mem hl)
      obtain ⟨m, hm⟩ := hdiv k
      let D := transvection k i (-m) * N
      have hne (l : ι) (hl : l ≠ k) : D l j = N l j :=
        transvection_mul_apply_of_ne _ _ _ _ hl _ _
      refine ⟨D, pN.trans (SlidePath.left_step N k i hki (-m)), (hne i hki.symm).trans hp, ?_, ?_⟩
      · intro l hl
        rcases Finset.mem_insert.mp hl with e | hl
        · subst l
          change (transvection k i (-m) * N) k j = 0
          rw [transvection_mul_apply_same, he k hk, hp, hm]
          ring
        · exact (hne l (fun e => hk (e ▸ hl))).trans (hz l hl)
      · intro l hl
        exact (hne l (fun e => hl (e ▸ Finset.mem_insert_self k s))).trans
          (he l fun hls => hl (Finset.mem_insert_of_mem hls))
  obtain ⟨N, pN, hei, hz, _⟩ := reduce (Finset.univ.erase i)
    (fun k hk => (Finset.mem_erase.mp hk).1)
  exact ⟨N, pA.trans pN, hei ▸ hA,
    fun k hk => hz k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)⟩

#print axioms clear_column
end Poincare4D.H3X
