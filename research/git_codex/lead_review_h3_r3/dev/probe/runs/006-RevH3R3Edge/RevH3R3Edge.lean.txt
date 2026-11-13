import H3SanityR3
import OneChunkTarget
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H3.RevH3R3
open Poincare4D.H2R5 (BlueprintCore BlueprintR21)
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
open FiniteBranchingPlumbingTower Consumers
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
section Edge
variable {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E}
-- The frozen tail-zero axiom and global surjectivity force B_0 to have no three-handles.
theorem no_B0_three (Γ : CellularExportR3 Bc) (k : Fin (Bc.raw.Bhandles 0).three) : False := by
  classical
  let σ := hB3 Bc 0 k
  have hσ : σ.is3 0 := by simp [σ, Handle.is3, hB3]
  have hnσ : ¬ σ.is3 1 := by simp [σ, Handle.is3, hB3]
  have hs : ∀ x ∈ (Finsupp.single σ (1 : ℤ)).support, x.is3 0 ∧ 0 ≤ x.1 := by
    intro x hx
    have : x = σ := by simpa using hx
    subst x
    exact ⟨hσ, Nat.zero_le _⟩
  have hk := (Γ.tail_ker 0 (Finsupp.single σ 1) hs).mpr (by
    intro x hx
    have : x = σ := by simpa using hx
    subst x
    exact ⟨k, rfl⟩)
  have hz : ∀ τ, τ.is3 1 → Γ.inc τ σ = 0 := by
    intro τ hτ
    have hτ0 : ¬ τ.is3 0 := by
      rcases τ with ⟨n, h⟩
      rcases h with h | h <;> simp_all [Handle.is3] <;> omega
    simpa using hk τ hτ0 (Nat.zero_le _)
  obtain ⟨b, hb, _⟩ := Γ.acyclic (Finsupp.single σ 1) (by
    intro x hx
    have : x = σ := by simpa using hx
    subst x
    exact hnσ)
  have he := hb.2 σ hnσ
  have hsum : (b.sum fun τ n => n * Γ.inc τ σ) = 0 := by
    apply Finset.sum_eq_zero
    intro τ hτ
    change b τ * Γ.inc τ σ = 0
    rw [hz τ (hb.1 τ hτ), mul_zero]
  rw [hsum] at he
  simpa using he
end Edge
end Poincare4D.H3.RevH3R3
#print axioms Poincare4D.H3.RevH3R3.no_B0_three
