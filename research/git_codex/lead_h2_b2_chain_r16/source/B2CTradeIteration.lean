import B2S5LiteralAssembly
import B2SReduce

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {Z : RelTriad U} {D : BoundaryData Z}

/-- One ordered trade consumes one index 1, adds one index 3, and preserves
the other relevant critical counts. A successor is again ready for trading. -/
def B2COrderedOneTrade (D : BoundaryData Z) : Prop :=
  B2S7 D → Pi1Data Z →
  ∀ S : MorseState D, Ordered S → Allowed S {k | 1 ≤ k} → 0 < countIndex S 1 →
    ∃ T : MorseState D, Changes S T ∧ Ordered T ∧ Allowed T {k | 1 ≤ k} ∧
      countIndex T 1 + 1 = countIndex S 1 ∧ countIndex T 3 = countIndex S 3 + 1 ∧
      (∀ k, k ≠ 0 → k ≠ 1 → k ≠ 3 → countIndex T k = countIndex S k)

theorem b2c_changes_trans {A B C : MorseState D}
    (hAB : Changes A B) (hBC : Changes B C) : Changes A C := by
  obtain ⟨K, hK, hfK, hVK⟩ := hAB
  obtain ⟨L, hL, hfL, hVL⟩ := hBC
  refine ⟨K ∪ L, ⟨hK.1.union hL.1, union_subset hK.2 hL.2⟩, ?_, ?_⟩
  · intro x hx
    exact (hfL (fun h => hx (Or.inr h))).trans (hfK (fun h => hx (Or.inl h)))
  · intro x hx
    exact (hVL x (fun h => hx (Or.inr h))).trans (hVK x (fun h => hx (Or.inl h)))

theorem b2c_changes_refl (S : MorseState D) : Changes S S :=
  ⟨∅, ⟨isCompact_empty, empty_subset _⟩, fun _ _ => rfl, fun _ _ => rfl⟩

theorem b2c_countIndex_zero_iff (S : MorseState D) (k : ℕ) :
    countIndex S k = 0 ↔ ∀ x ∈ Crit S, Index S x ≠ k := by
  unfold countIndex
  rw [Set.ncard_eq_zero (S.critical.subset inter_subset_left)]
  constructor
  · intro h x hx hi
    have hx' : x ∈ Crit S ∩ {y | Index S y = k} := ⟨hx, hi⟩
    rw [h] at hx'
    exact hx'
  · intro h
    exact eq_empty_iff_forall_notMem.mpr (fun x hx => h x hx.1 hx.2)

theorem b2c_countIndex_reordered {A B : MorseState D}
    (hc : Crit B = Crit A) (hi : ∀ x ∈ Crit B, Index B x = Index A x) (k : ℕ) :
    countIndex B k = countIndex A k := by
  unfold countIndex
  congr 1
  ext x
  constructor
  · intro hx
    refine ⟨hc ▸ hx.1, ?_⟩
    exact (hi x hx.1).symm.trans hx.2
  · intro hx
    have hx' := hc.symm ▸ hx.1
    exact ⟨hx', (hi x hx').trans hx.2⟩

/-- Induct on the exact index-1 count and compose on the original marked data. -/
theorem b2s6_of_ordered_one_trade (D : BoundaryData Z)
    (step : B2COrderedOneTrade D) : B2S6 D := by
  intro _ _ h7 hπ S hS hA
  generalize hn : countIndex S 1 = n
  induction n generalizing S with
  | zero =>
      refine ⟨S, b2c_changes_refl S, ?_, by simp, fun _ _ _ _ => rfl⟩
      intro x hx
      have hlo : 1 ≤ Index S x := hA x hx
      have hne := (b2c_countIndex_zero_iff S 1).mp hn x hx
      change 2 ≤ Index S x
      omega
  | succ n ih =>
      obtain ⟨T, hST, hT, hTA, h1, h3, hk⟩ := step h7 hπ S hS hA (by omega)
      obtain ⟨R, hTR, hR, hR3, hRk⟩ := ih T hT hTA (by omega)
      exact ⟨R, b2c_changes_trans hST hTR, hR, by omega,
        fun k h0 h1 h3 => (hRk k h0 h1 h3).trans (hk k h0 h1 h3)⟩

end Poincare4D.B2S
