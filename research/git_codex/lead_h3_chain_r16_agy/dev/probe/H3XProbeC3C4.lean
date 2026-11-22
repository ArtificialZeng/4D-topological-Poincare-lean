import H3AssemblyR4

/-! Probe for C3 swap bookkeeping (`Relative23.reindexThree`, `PresentationExportR21.reindexThree`)
and C4 pure algebra (`exists_positive_hit_of_sum_one`, `sum_excess_eq_zero`, `even_card_of_sum_zero`,
`coefficient_comparison_of_entrywise`). -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators

namespace Poincare4D.H3X.ProbeC3C4
open Poincare4D.H2R5 (BlueprintCore BlueprintR21 PresentationExportR21 reindexedIncidenceR5)
open Poincare4D.H3
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers

/-! ## C4 Pure Algebra (100% non-vacuous) -/

/-- If a finite family of `±1` signs sums to `1`, at least one hit is positive (`+1`).
Discharges `PostPassConfiguration.standard` and `standard_positive` purely algebraically. -/
theorem exists_positive_hit_of_sum_one {α : Type*} [Fintype α] (sign : α → ℤ)
    (hunit : ∀ p, sign p = 1 ∨ sign p = -1) (hsum : ∑ p : α, sign p = 1) :
    ∃ p : α, sign p = 1 := by
  by_contra hall
  have hneg : ∀ p : α, sign p = -1 := fun p => by
    rcases hunit p with h1 | h2
    · exact (hall ⟨p, h1⟩).elim
    · exact h2
  have hle : ∑ p : α, sign p = - (Fintype.card α : ℤ) := by
    simp [hneg]
  omega

/-- If a finite family of `±1` signs sums to `0`, the cardinality is even (twice the `+1` count). -/
theorem card_eq_two_mul_pos_of_sum_zero {α : Type*} [Fintype α] [DecidableEq α] (sign : α → ℤ)
    (hunit : ∀ p, sign p = 1 ∨ sign p = -1) (hsum : ∑ p : α, sign p = 0) :
    Fintype.card α = 2 * (Finset.univ.filter fun p => sign p = 1).card := by
  let P := Finset.univ.filter fun p : α => sign p = 1
  let M := Finset.univ.filter fun p : α => sign p ≠ 1
  have hdisj : Disjoint P M := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : P ∪ M = Finset.univ := Finset.filter_union_filter_not_eq _ _
  have hcard : Fintype.card α = P.card + M.card := by
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj]
  have hsumP : ∑ p ∈ P, sign p = (P.card : ℤ) := by
    have : ∀ p ∈ P, sign p = 1 := fun p hp => (Finset.mem_filter.mp hp).2
    rw [Finset.sum_congr rfl this]; simp
  have hsumM : ∑ p ∈ M, sign p = - (M.card : ℤ) := by
    have : ∀ p ∈ M, sign p = -1 := fun p hp => by
      rcases hunit p with h1 | h2
      · exact ((Finset.mem_filter.mp hp).2 h1).elim
      · exact h2
    rw [Finset.sum_congr rfl this]; simp
  have htot : (P.card : ℤ) - (M.card : ℤ) = 0 := by
    have h1 : ∑ p ∈ P, sign p + ∑ p ∈ M, sign p = 0 := by
      rw [← Finset.sum_union hdisj, hunion]; exact hsum
    rw [hsumP, hsumM] at h1
    omega
  omega

theorem even_card_of_sum_zero {α : Type*} [Fintype α] [DecidableEq α] (sign : α → ℤ)
    (hunit : ∀ p, sign p = 1 ∨ sign p = -1) (hsum : ∑ p : α, sign p = 0) :
    Even (Fintype.card α) :=
  ⟨(Finset.univ.filter fun p => sign p = 1).card, by
    have := card_eq_two_mul_pos_of_sum_zero sign hunit hsum; omega⟩

/-- Concrete non-vacuity check on 3 hits `(+1, +1, -1)`. -/
theorem test_exists_pos_three :
    ∃ p : Fin 3, (![(1 : ℤ), 1, -1] p) = 1 :=
  exists_positive_hit_of_sum_one (![(1 : ℤ), 1, -1])
    (fun p => by fin_cases p <;> simp) (by decide)

theorem test_even_two_excess :
    Even (Fintype.card (Fin 2)) :=
  even_card_of_sum_zero (![(1 : ℤ), -1])
    (fun p => by fin_cases p <;> simp) (by decide)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

/-! ## C4 Entrywise comparison & Excess parity on `PostPassConfiguration` -/

theorem coefficient_comparison_of_entrywise {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} {Bc : BlueprintCore E} {T : RawMiddle Bc}
    (N : PassNormalization T) (i : ℕ)
    (fin : ∀ k a, Fintype (SheetIntersection N i k a))
    (sign : ∀ k a, SheetIntersection N i k a → ℤ)
    (hentry : ∀ k a,
      letI := fin k a
      (T.unverifiedCoefficients i).intersectionMap (N.basis i (Pi.single k 1)) a =
        ∑ p : SheetIntersection N i k a, sign k a p)
    (v : Fin (Bc.raw.Xhandles i).three → ℤ) (a : AIndex T i) :
    letI := fun k a => fin k a
    (T.unverifiedCoefficients i).intersectionMap (N.basis i v) a =
      ∑ k, v k * ∑ p : SheetIntersection N i k a, sign k a p := by
  have hv : v = ∑ k : Fin (Bc.raw.Xhandles i).three, v k • Pi.single k (1 : ℤ) := by
    funext l; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, hentry k a]

theorem postPass_entry_eq_delta {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} {Bc : BlueprintCore E} {T : RawMiddle Bc}
    {N : PassNormalization T} (C : PostPassConfiguration N) (i : ℕ)
    (k : Fin (Bc.raw.Xhandles i).three) (a : AIndex T i) :
    letI := C.finite i k a
    letI := Classical.dec (N.matching i k = a)
    ∑ p : SheetIntersection N i k a, C.sign i k a p =
      if N.matching i k = a then 1 else 0 := by
  classical
  letI := fun k a => C.finite i k a
  have h1 := C.coefficient_comparison i (Pi.single k 1) a
  have h2 := N.delta i (Pi.single k 1) a
  have hsum : ∑ l : Fin (Bc.raw.Xhandles i).three,
      (Pi.single k (1 : ℤ) : Fin _ → ℤ) l * ∑ p : SheetIntersection N i l a, C.sign i l a p =
      ∑ p : SheetIntersection N i k a, C.sign i k a p := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hl; simp [Pi.single_eq_of_ne hl]
    · intro h; exact (h (Finset.mem_univ k)).elim
  rw [hsum] at h1
  rw [← h1, h2]
  by_cases h : N.matching i k = a
  · subst h; simp
  · have hne : (N.matching i).symm a ≠ k := fun he => h (by rw [← he, Equiv.apply_symm_apply])
    simp [h, Pi.single_eq_of_ne hne]

theorem postPass_excess_sum_zero_matched {R : OriginalRealization U}
    {E : Section10SkeletonR2.ImprovedEndsR2 R} {Bc : BlueprintCore E} {T : RawMiddle Bc}
    {N : PassNormalization T} (C : PostPassConfiguration N) (i : ℕ)
    (k : Fin (Bc.raw.Xhandles i).three) :
    letI := C.finite i k (N.matching i k)
    letI := Classical.decEq (SheetIntersection N i k (N.matching i k))
    ∑ p ∈ Finset.univ.erase (C.standard i k), C.sign i k (N.matching i k) p = 0 := by
  classical
  letI := C.finite i k (N.matching i k)
  have htot := postPass_entry_eq_delta C i k (N.matching i k)
  rw [if_pos rfl] at htot
  have hsplit := Finset.add_sum_erase Finset.univ (C.sign i k (N.matching i k))
    (Finset.mem_univ (C.standard i k))
  rw [C.standard_positive i k, htot] at hsplit
  omega

/-! ## C3 Swap Bookkeeping on `Relative23` and `PresentationExportR21` (100% PROVED) -/

/-- Reindex the three-handles of a `Relative23` by any permutation `σ : Equiv.Perm (Fin Q.three)`. -/
def reindexRelative23 {Z : RelTriad U} (Q : Relative23 Z)
    (σ : Equiv.Perm (Fin Q.three)) : Relative23 Z where
  two := Q.two
  three := Q.three
  middle := Q.middle
  middle_in := Q.middle_in
  middle_compact := Q.middle_compact
  smooth := Q.smooth
  ascending := Q.ascending
  descending k := Q.descending (σ k)
  ascending_emb := Q.ascending_emb
  descending_emb k := Q.descending_emb (σ k)
  ascending_tube := Q.ascending_tube
  descending_tube k := Q.descending_tube (σ k)
  ascending_tube_emb := Q.ascending_tube_emb
  descending_tube_emb k := Q.descending_tube_emb (σ k)
  ascending_core := Q.ascending_core
  descending_core k := Q.descending_core (σ k)
  boundary := Q.boundary.comp (LinearEquiv.funCongrLeft ℤ ℤ σ.symm).toLinearMap

/-- Reindex a `PresentationExportR21` by any three-handle permutation `σ` (ZERO geometry!). -/
def reindexExportR21 {Z : RelTriad U} {Q : Relative23 Z} (E : PresentationExportR21 Q)
    (σ : Equiv.Perm (Fin Q.three)) : PresentationExportR21 (reindexRelative23 Q σ) where
  canonical := E.canonical
  smooth := E.smooth
  equivalence := E.equivalence
  d := σ.trans E.d
  a := E.a
  middle_eq := E.middle_eq
  ascending_eq := E.ascending_eq
  descending_eq k s := E.descending_eq (σ k) s
  ascending_tube_eq := E.ascending_tube_eq
  descending_tube_eq k s z := E.descending_tube_eq (σ k) s z
  incidence_eq := by
    apply LinearMap.ext; intro v; funext j
    change Q.boundary (fun k => v (σ.symm k)) j =
      reindexedIncidenceR5 E.canonical (σ.trans E.d) E.a v j
    rw [E.incidence_eq]
    rfl

end Poincare4D.H3X.ProbeC3C4
