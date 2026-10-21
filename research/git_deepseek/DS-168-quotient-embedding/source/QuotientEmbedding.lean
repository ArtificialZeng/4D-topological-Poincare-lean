/-
Copyright (c) 2026 DeepSeek. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# Forced quotient descent and closed embedding

For a continuous map `e : A → B` that reflects a pair of equivalence relations
exactly, `sB (e x) (e y) ↔ sA x y`, the induced map of quotients
`Quotient sA → Quotient sB` is continuous.  It is injective with no injectivity
assumption on `e`.  When `A` is compact and the target quotient is Hausdorff,
this forced map is a closed embedding with range exactly the quotient image of
the range of `e`.

No nonemptiness, connectedness, or Hausdorffness of the source quotient is
assumed; in particular empty spaces are allowed.
-/
import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact

noncomputable section
set_option autoImplicit false

namespace Poincare4D.QuotientEmbedding

open Topology

universe u v

variable {A : Type u} {B : Type v}
variable [TopologicalSpace A] [TopologicalSpace B]
variable {sA : Setoid A} {sB : Setoid B}
variable (e : C(A, B)) (hiff : ∀ x y, sB.r (e x) (e y) ↔ sA.r x y)

/-- The forced map between the two quotient spaces.  Its underlying function is
literally `Quotient.lift (fun a => Quotient.mk sB (e a))`, with well-definedness
supplied by the reverse implication of `hiff`. -/
def descend : C(Quotient sA, Quotient sB) where
  toFun := Quotient.lift (fun a => Quotient.mk sB (e a))
    (fun a b h => Quotient.sound ((hiff a b).mpr h))
  continuous_toFun :=
    (continuous_quotient_mk'.comp e.continuous).quotient_lift
      (fun a b h => Quotient.sound ((hiff a b).mpr h))

/-- The forced quotient map is definitionally the expected map on classes. -/
@[simp]
theorem descend_mk (a : A) :
    descend e hiff (Quotient.mk sA a) =
      Quotient.mk sB (e a) :=
  rfl

/-- The forced quotient map is injective.  The proof uses only the exact
reflection `hiff`; the original map `e` itself need not be injective. -/
theorem injective_descend :
    Function.Injective (descend e hiff) := by
  intro x y h
  induction x using Quotient.inductionOn with
  | h a =>
    induction y using Quotient.inductionOn with
    | h b =>
      rw [descend_mk, descend_mk] at h
      exact Quotient.sound ((hiff a b).mp (Quotient.exact h))

/-- A compact source and Hausdorff target quotient force the continuous
injective quotient descent to be a closed embedding. -/
theorem isClosedEmbedding_descend [CompactSpace A] [T2Space (Quotient sB)] :
    IsClosedEmbedding (descend e hiff) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap
    (descend e hiff).continuous
    (injective_descend (sA := sA) (sB := sB) (e := e) hiff)
    (Continuous.isClosedMap
      (descend e hiff).continuous)

/-- The range of the forced quotient map is exactly the quotient image of the
range of the original map. -/
theorem range_descend :
    Set.range (descend e hiff) =
      (fun b => Quotient.mk sB b) '' Set.range e := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    induction x using Quotient.inductionOn with
    | h a =>
      exact ⟨e a, ⟨a, rfl⟩, (descend_mk (sA := sA) (sB := sB) e hiff a).symm⟩
  · rintro ⟨b, ⟨a, rfl⟩, rfl⟩
    exact ⟨Quotient.mk sA a, descend_mk (sA := sA) (sB := sB) e hiff a⟩

end Poincare4D.QuotientEmbedding
