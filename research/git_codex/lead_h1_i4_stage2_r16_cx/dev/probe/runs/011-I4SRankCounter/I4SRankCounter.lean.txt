import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic

set_option autoImplicit false

namespace Poincare4D.H1.Handle.I4S

abbrev SplitCyclic := ZMod 2 × ZMod 3

/-- The least number of arbitrary generators can be smaller than the number
needed when each generator is supported in a single summand. -/
theorem split_cyclic_requires_mixed_generator :
    (∃ a : SplitCyclic, Submodule.span ℤ ({a} : Set SplitCyclic) = ⊤) ∧
    ∀ b : SplitCyclic, b.1 = 0 ∨ b.2 = 0 →
      Submodule.span ℤ ({b} : Set SplitCyclic) ≠ ⊤ := by
  constructor
  · refine ⟨(1,1), top_unique ?_⟩
    rintro ⟨x,y⟩ _
    apply Submodule.mem_span_singleton.mpr
    fin_cases x <;> fin_cases y
    · exact ⟨0, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨5, by decide⟩
  · intro b hb h
    rcases hb with h₁ | h₂
    · have hm : ((1,0) : SplitCyclic) ∈ Submodule.span ℤ ({b} : Set SplitCyclic) := by
        rw [h]
        exact Submodule.mem_top
      obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hm
      have hk₁ := congrArg Prod.fst hk
      change k • b.1 = 1 at hk₁
      rw [h₁, smul_zero] at hk₁
      exact (by decide : (0 : ZMod 2) ≠ 1) hk₁
    · have hm : ((0,1) : SplitCyclic) ∈ Submodule.span ℤ ({b} : Set SplitCyclic) := by
        rw [h]
        exact Submodule.mem_top
      obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp hm
      have hk₂ := congrArg Prod.snd hk
      change k • b.2 = 1 at hk₂
      rw [h₂, smul_zero] at hk₂
      exact (by decide : (0 : ZMod 3) ≠ 1) hk₂

end Poincare4D.H1.Handle.I4S
