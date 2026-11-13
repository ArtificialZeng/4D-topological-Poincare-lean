import H3TargetR3
noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open Function BigOperators
namespace RevH3R3Model
-- One two-cell and one three-cell per X chunk, no B cells.
-- Both parity directions use this symmetric incidence matrix.
def inc (r c : ℕ) : ℤ :=
  if r = 0 then (if c = 1 then 1 else 0)
  else if r = 1 then (if c = 0 ∨ c = 1 then 1 else 0)
  else if c = r then 1 else 0

def d (b : ℕ →₀ ℤ) : ℕ →₀ ℤ :=
  b + Finsupp.single 0 (b 1 - b 0) + Finsupp.single 1 (b 0)
def inv (c : ℕ →₀ ℤ) : ℕ →₀ ℤ :=
  c + Finsupp.single 0 (c 1 - 2 * c 0) + Finsupp.single 1 (c 0 - c 1)
theorem dinv (c : ℕ →₀ ℤ) : d (inv c) = c := by
  ext j
  by_cases h0 : j = 0
  · subst j; simp [d, inv] <;> ring
  by_cases h1 : j = 1
  · subst j; simp [d, inv] <;> ring
  simp [d, inv, Finsupp.single_apply, h0, h1, Ne.symm h0, Ne.symm h1]
theorem invd (b : ℕ →₀ ℤ) : inv (d b) = b := by
  ext j
  by_cases h0 : j = 0
  · subst j; simp [d, inv] <;> ring
  by_cases h1 : j = 1
  · subst j; simp [d, inv] <;> ring
  simp [d, inv, Finsupp.single_apply, h0, h1, Ne.symm h0, Ne.symm h1]
theorem acyclic : Bijective d := ⟨LeftInverse.injective invd, RightInverse.surjective dinv⟩

theorem incidence (b : ℕ →₀ ℤ) (c : ℕ) :
    d b c = b.sum (fun r z => z * inc r c) := by
  by_cases h0 : c = 0
  · subst c
    have hi : ∀ r, inc r 0 = if r = 1 then 1 else 0 := by
      intro r; by_cases hr0 : r = 0 <;> by_cases hr1 : r = 1 <;> simp_all [inc, eq_comm]
    simp [d, hi, Finsupp.sum, mul_ite, Finset.sum_ite_eq', Finsupp.mem_support_iff] <;> split_ifs <;> simp_all <;> ring
  by_cases h1 : c = 1
  · subst c
    have hi : ∀ r, inc r 1 = (if r = 0 then 1 else 0) + (if r = 1 then 1 else 0) := by
      intro r; by_cases hr0 : r = 0 <;> by_cases hr1 : r = 1 <;> simp_all [inc, eq_comm]
    simp [d, hi, mul_add, Finsupp.sum, mul_ite, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finsupp.mem_support_iff] <;> split_ifs <;> simp_all <;> ring
  have hi : ∀ r, inc r c = if r = c then 1 else 0 := by
    intro r; by_cases hr0 : r = 0 <;> by_cases hr1 : r = 1 <;> simp_all [inc, eq_comm]
  simp [d, Finsupp.single_apply, h0, h1, Ne.symm h0, Ne.symm h1, hi,
    Finsupp.sum, mul_ite, Finset.sum_ite_eq', Finsupp.mem_support_iff] <;> split_ifs <;> simp_all <;> ring

-- Tail-zero is the whole automorphism. Every positive tail is the identity.
theorem on_tail (n : ℕ) (hn : 0 < n) (b : ℕ →₀ ℤ)
    (hb : ∀ j ∈ b.support, n ≤ j) (j : ℕ) (hj : n ≤ j) : d b j = b j := by
  have hz : b 0 = 0 := by
    by_contra h
    have := hb 0 (Finsupp.mem_support_iff.mpr h)
    omega
  have hj0 : j ≠ 0 := by omega
  simp [d, hz, Finsupp.single_apply, hj0, Ne.symm hj0]

theorem tail_surj (n : ℕ) (c : ℕ →₀ ℤ) (hc : ∀ j ∈ c.support, n ≤ j) :
    ∃ b : ℕ →₀ ℤ, (∀ j ∈ b.support, n ≤ j) ∧ ∀ j, n ≤ j → d b j = c j := by
  by_cases hn : n = 0
  · subst n; exact ⟨inv c, fun _ _ => Nat.zero_le _, fun j _ => congrArg (fun f : ℕ →₀ ℤ => f j) (dinv c)⟩
  exact ⟨c, hc, fun j hj => on_tail n (by omega) c hc j hj⟩
theorem tail_ker (n : ℕ) (b : ℕ →₀ ℤ) (hb : ∀ j ∈ b.support, n ≤ j) :
    (∀ j, n ≤ j → d b j = 0) ↔ b = 0 := by
  constructor
  · intro hz
    by_cases hn : n = 0
    · subst n
      apply acyclic.injective
      ext j
      simpa [d] using hz j (Nat.zero_le _)
    ext j
    by_cases hj : n ≤ j
    · simpa [on_tail n (by omega) b hb j hj] using hz j hj
    · by_contra h
      have := hb j (Finsupp.mem_support_iff.mpr (by simpa using h))
      contradiction
  · rintro rfl j _; simp [d]

theorem block0_singular : ¬ Bijective (fun z : ℤ => z * inc 0 0) := by
  intro h
  have := h.injective (a₁ := 0) (a₂ := 1) (by simp [inc])
  norm_num at this
theorem symmetric (r c : ℕ) : inc r c = inc c r := by
  by_cases hr0 : r = 0 <;> by_cases hr1 : r = 1 <;>
    by_cases hc0 : c = 0 <;> by_cases hc1 : c = 1 <;> simp_all [inc, eq_comm]
theorem col_finite (c : ℕ) : {r | inc r c ≠ 0}.Finite := by
  apply Set.Finite.subset (s := ({0, 1, c} : Set ℕ)) (by simp)
  intro r hr
  simp only [Set.mem_ofPred_eq] at hr
  by_cases h0 : r = 0
  · simp [h0]
  by_cases h1 : r = 1
  · simp [h1]
  have : c = r := by
    by_contra h
    simp [inc, h0, h1, h] at hr
  simp [this]
theorem row_finite (r : ℕ) : {c | inc r c ≠ 0}.Finite := by
  simpa only [symmetric r] using col_finite r

theorem diagonal (n : ℕ) : inc n n = if n = 0 then 0 else 1 := by
  by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;> simp_all [inc]
end RevH3R3Model

#print axioms RevH3R3Model.acyclic
#print axioms RevH3R3Model.tail_surj
#print axioms RevH3R3Model.tail_ker
#print axioms RevH3R3Model.block0_singular
#print axioms RevH3R3Model.incidence
#print axioms RevH3R3Model.symmetric
#print axioms RevH3R3Model.col_finite
#print axioms RevH3R3Model.row_finite
