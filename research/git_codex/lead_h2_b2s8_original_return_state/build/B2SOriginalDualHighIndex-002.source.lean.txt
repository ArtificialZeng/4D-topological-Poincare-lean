import B2SOriginalReturnState
import B2S5LiteralAssembly

noncomputable section
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {Z : RelTriad U} {D : BoundaryData Z}

private theorem changes_compose {A B C : MorseState D}
    (hAB : Changes A B) (hBC : Changes B C) : Changes A C := by
  obtain ⟨K,hK,hfK,hVK⟩ := hAB
  obtain ⟨L,hL,hfL,hVL⟩ := hBC
  refine ⟨K ∪ L, ⟨hK.1.union hL.1,union_subset hK.2 hL.2⟩, ?_, ?_⟩
  · intro x hx
    exact (hfL (fun h => hx (Or.inr h))).trans (hfK (fun h => hx (Or.inl h)))
  · intro x hx
    exact (hVL x (fun h => hx (Or.inr h))).trans (hVK x (fun h => hx (Or.inl h)))

private theorem index_le_five_of_crit (S : MorseState D) {x : W U} (hx : x ∈ Crit S) :
    Index S x ≤ 5 := by
  have hi := ActualMorseIndexReversal.morseIndex_neg_add_finrank (S.nondegenerate x hx.1 hx.2)
  have hi5 : morseIndex nativeModel (fun y => -S.f y) x + Index S x = 5 := by
    simpa [nativeModel, Euclidean4, Module.finrank_prod] using hi
  omega

private theorem countIndex_reordered {A B : MorseState D}
    (hc : Crit B = Crit A) (hi : ∀ x ∈ Crit B, Index B x = Index A x) (k : ℕ) :
    countIndex B k = countIndex A k := by
  unfold countIndex
  congr 1
  ext x
  constructor
  · intro hx
    refine ⟨hc ▸ hx.1, ?_⟩
    change Index A x = k
    exact (hi x hx.1).symm.trans hx.2
  · intro hx
    have h := hc.symm ▸ hx.1
    exact ⟨h,(hi x h).trans hx.2⟩

private theorem countIndex_zero_iff_noIndex (S : MorseState D) (k : ℕ) :
    countIndex S k = 0 ↔ ∀ x ∈ Crit S, Index S x ≠ k := by
  unfold countIndex
  rw [Set.ncard_eq_zero (S.critical.subset inter_subset_left)]
  constructor
  · intro h x hx hi
    have hx' : x ∈ Crit S ∩ {y | Index S y = k} := ⟨hx,hi⟩
    rw [h] at hx'
    exact hx'
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact h x hx.1 hx.2

theorem allowed_reversedMorseState_le_three (S : MorseState D) (hS : Allowed S {k | 2 ≤ k}) :
    Allowed (reversedMorseState S) {k | k ≤ 3} := by
  intro x hx
  have hx' : x ∈ Crit S := crit_reversedMorseState S ▸ hx
  have hlo : 2 ≤ Index S x := hS x hx'
  change Index (reversedMorseState S) x ≤ 3
  rw [index_reversedMorseState S x hx']
  omega

/-- Order the reflected input, remove minima, order again, and trade index one.
The two original counts at reflected indices four and five are preserved. -/
theorem original_dual_low_sequence
    (h2 : B2S2 (reversedBoundaryData D)) (h3 : B2S3 (reversedBoundaryData D))
    (h6 : B2S6 (reversedBoundaryData D)) (h7 : B2S7 (reversedBoundaryData D))
    (hπ : Pi1Data Z) (S : MorseState D) (hS : Allowed S {k | 2 ≤ k}) :
    ∃ T : MorseState (reversedBoundaryData D),
      Changes (reversedMorseState S) T ∧ Allowed T {2,3} ∧
      countIndex T 4 = countIndex (reversedMorseState S) 4 ∧
      countIndex T 5 = countIndex (reversedMorseState S) 5 := by
  let A := reversedMorseState S
  have hA : Allowed A {k | k ≤ 3} := allowed_reversedMorseState_le_three S hS
  have hπ' : Pi1Data (reversedTriad Z) := pi1Data_reversedTriad hπ
  obtain ⟨B,hAB,hBord,hBcrit,hBidx⟩ := h2 A
  obtain ⟨C,hBC,hClo,hCcounts⟩ := h3 h7 hπ' B hBord
  obtain ⟨E,hCE,hEord,hEcrit,hEidx⟩ := h2 C
  have hElo : Allowed E {k | 1 ≤ k} := by
    intro x hx
    change 1 ≤ Index E x
    rw [hEidx x hx]
    exact hClo x (hEcrit ▸ hx)
  obtain ⟨T,hET,hTlo,_,hTcounts⟩ :=
    b2s6_apply (reversedBoundaryData D) h6 h7 hπ' E hEord hElo
  have hcounts (k : ℕ) (hk : k = 4 ∨ k = 5) : countIndex T k = countIndex A k := by
    calc
      countIndex T k = countIndex E k := hTcounts k (by omega) (by omega) (by omega)
      _ = countIndex C k := countIndex_reordered hEcrit hEidx k
      _ = countIndex B k := hCcounts k (by omega)
      _ = countIndex A k := countIndex_reordered hBcrit hBidx k
  have hzA (k : ℕ) (hk : k = 4 ∨ k = 5) : countIndex A k = 0 := by
    apply (countIndex_zero_iff_noIndex A k).mpr
    intro x hx hi
    have hle : Index A x ≤ 3 := hA x hx
    omega
  have hz4 : countIndex T 4 = 0 := (hcounts 4 (Or.inl rfl)).trans (hzA 4 (Or.inl rfl))
  have hz5 : countIndex T 5 = 0 := (hcounts 5 (Or.inr rfl)).trans (hzA 5 (Or.inr rfl))
  have hT23 : Allowed T {2,3} := by
    intro x hx
    have hlo : 2 ≤ Index T x := hTlo x hx
    have hhi := index_le_five_of_crit T hx
    have hn4 := (countIndex_zero_iff_noIndex T 4).mp hz4 x hx
    have hn5 := (countIndex_zero_iff_noIndex T 5).mp hz5 x hx
    simp only [mem_insert_iff,mem_singleton_iff]
    omega
  exact ⟨T,changes_compose (changes_compose (changes_compose hAB hBC) hCE) hET,
    hT23,hcounts 4 (Or.inl rfl),hcounts 5 (Or.inr rfl)⟩

/-- Run the conditional dual pipeline and return to the original collar. -/
theorem original_dual_high_index
    (h2 : B2S2 (reversedBoundaryData D)) (h3 : B2S3 (reversedBoundaryData D))
    (h6 : B2S6 (reversedBoundaryData D)) (h7 : B2S7 (reversedBoundaryData D))
    (hπ : Pi1Data Z) (S : MorseState D) (hS : Allowed S {k | 2 ≤ k}) :
    ∃ T : MorseState D, Changes S T ∧ Allowed T {2,3} := by
  obtain ⟨T,hST,hT,_,_⟩ := original_dual_low_sequence h2 h3 h6 h7 hπ S hS
  refine ⟨unreversedMorseState T, (changes_unreversedMorseState_iff S T).mp hST, ?_⟩
  intro x hx
  have hx' : x ∈ Crit T := crit_unreversedMorseState T ▸ hx
  have hi := hT x hx'
  simp only [mem_insert_iff,mem_singleton_iff] at hi ⊢
  rw [index_unreversedMorseState T x hx']
  omega

/-- A universal producer can instantiate all four frozen low-index inputs at the
actual reversed collar, which supplies the frozen elimination conclusion. -/
theorem b2s8Eliminate_of_universal_low_suppliers
    (h2 : ∀ (Q : RelTriad U) (B : BoundaryData Q), B2S2 B)
    (h3 : ∀ (Q : RelTriad U) (B : BoundaryData Q), B2S3 B)
    (h6 : ∀ (Q : RelTriad U) (B : BoundaryData Q), B2S6 B)
    (h7 : ∀ (Q : RelTriad U) (B : BoundaryData Q), B2S7 B) : B2S8Eliminate D := by
  intro _ _ _ _ _ _ hπ S hS
  let B := reversedBoundaryData D
  exact original_dual_high_index (h2 _ B) (h3 _ B) (h6 _ B) (h7 _ B) hπ S hS

end Poincare4D.B2S
