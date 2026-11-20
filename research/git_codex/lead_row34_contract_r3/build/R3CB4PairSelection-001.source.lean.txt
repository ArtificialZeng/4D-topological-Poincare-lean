import R3CRow3

noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators
namespace Poincare4D.Row34R3

/-- A matched pair of distinct sheets with a common group label and opposite signs. -/
def HasCancellingPair {ι G : Type*} (label : ι → G) (sign : ι → ℤ) : Prop :=
  ∃ i j, i ≠ j ∧ label i = label j ∧ sign i = 1 ∧ sign j = -1

private theorem coefficient {ι G : Type*} [Fintype ι] [DecidableEq G]
    (label : ι → G) (sign : ι → ℤ) (g : G) :
    (∑ i : ι, MonoidAlgebra.single (label i) (sign i) : MonoidAlgebra ℤ G).coeff g =
      ∑ i : ι, if label i = g then sign i else 0 := by
  classical
  simp [Finsupp.single_apply]

private theorem nonminimal_signed_sum_pair {ι G : Type*} [Fintype ι] [DecidableEq G]
    (label : ι → G) (sign : ι → ℤ) (hsgn : ∀ i, sign i = 1 ∨ sign i = -1)
    (g₀ : G) (k : ℕ) (h : (∑ i : ι, MonoidAlgebra.single (label i) (sign i) : MonoidAlgebra ℤ G) =
      MonoidAlgebra.single g₀ (k : ℤ)) (hn : k < Fintype.card ι) :
    HasCancellingPair label sign := by
  classical
  have hc (g : G) :
      (∑ i : ι, if label i = g then sign i else 0) = if g₀ = g then (k : ℤ) else 0 := by
    rw [← coefficient, h]
    simp [Finsupp.single_apply]
  by_contra hpair
  have hpos (i : ι) : sign i = 1 := by
    rcases hsgn i with hs | hs
    · exact hs
    · have hnonpos : ∀ j : ι, (if label j = label i then sign j else 0) ≤ 0 := by
        intro j
        by_cases he : label j = label i
        · rw [ite_eq_left he]
          rcases hsgn j with hj | hj
          · exact False.elim (hpair ⟨j, i, by
              intro eq; subst j; omega, he, hj, hs⟩)
          · omega
        · simp [he]
      have hneg : (∑ j : ι, if label j = label i then sign j else 0) < 0 := by
        have hsle := Finset.sum_le_sum_of_subset_of_nonpos
          (Finset.singleton_subset_iff.mpr (Finset.mem_univ i))
          (fun j _ _ => hnonpos j)
        simpa [Finset.sum_singleton, hs] using lt_of_le_of_lt hsle (by
          simp [hs] : (∑ j ∈ ({i} : Finset ι), if label j = label i then sign j else 0) < 0)
      rw [hc] at hneg
      split at hneg <;> omega
  have hlabel (i : ι) : label i = g₀ := by
    by_contra hne
    have hnonneg : ∀ j : ι, 0 ≤ (if label j = label i then sign j else 0) := by
      intro j
      simp only [hpos]
      split <;> omega
    have hsle := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.singleton_subset_iff.mpr (Finset.mem_univ i))
      (fun j _ _ => hnonneg j)
    have hone : (1 : ℤ) ≤ ∑ j : ι, if label j = label i then sign j else 0 := by
      have he : (∑ j ∈ ({i} : Finset ι), if label j = label i then sign j else 0) = 1 := by
        rw [Finset.sum_singleton, ite_eq_left rfl, hpos]
      rw [← he]
      exact hsle
    rw [hc, ite_eq_right (Ne.symm hne)] at hone
    omega
  have hcount := hc g₀
  simp [hlabel, hpos] at hcount
  omega

/-- If the number of sheet intersections exceeds its Kronecker coefficient,
there is a pair with common label and opposite transverse signs. -/
theorem algebraic_excess_has_pair {ι G : Type*} [Fintype ι] [Group G]
    (label : ι → G) (sign : ι → ℤ) (hsgn : ∀ i, sign i = 1 ∨ sign i = -1)
    (k : ℕ) (h : (∑ i : ι, MonoidAlgebra.single (label i) (sign i) : MonoidAlgebra ℤ G) =
      MonoidAlgebra.single 1 (k : ℤ)) (hn : k < Fintype.card ι) :
    HasCancellingPair label sign := by
  classical
  exact nonminimal_signed_sum_pair label sign hsgn 1 k h hn

end Poincare4D.Row34R3
