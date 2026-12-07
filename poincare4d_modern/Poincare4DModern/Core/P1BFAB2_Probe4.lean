import Poincare4DModern.Core.OAI_A8_SelfPlumbedGlue4D

open Set

example {α : Type} (s t : Set α) (h : s.Finite) (e : s ≃ t) : t.Finite := by
  show Finite ↑t
  rw [← e.finite_iff]
  show Finite ↑s
  exact h

example {α : Type} (s t : Set α) (h : s.Finite) (e : s ≃ t) : t.Finite := by
  show Finite ↑t
  have : Finite ↑s := h
  exact e.finite_iff.mpr this
