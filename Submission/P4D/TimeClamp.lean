import Submission.P4D.Port436
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Sets.Opens

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped ContinuousMap

namespace LashofTimeClamp

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]

/-- A genuine continuous retraction of the time interval into a specified
closed subinterval contained in the local time domain. -/
def clamp (V : TopologicalSpace.Opens unitInterval) (a b : unitInterval)
    (hab : a ≤ b) (hV : Icc a b ⊆ V) : C(unitInterval,V) :=
  ⟨fun t => ⟨(projIcc a b hab t).val,hV (projIcc a b hab t).property⟩,
    (continuous_subtype_val.comp continuous_projIcc).subtype_mk _⟩

theorem clamp_eq (V : TopologicalSpace.Opens unitInterval) (a b : unitInterval)
    (hab : a ≤ b) (hV : Icc a b ⊆ V) (t : unitInterval) (ht : t ∈ Icc a b) :
    clamp V a b hab hV t = ⟨t,hV ht⟩ := by
  apply Subtype.ext
  change (projIcc a b hab t).val = t
  exact congrArg Subtype.val (projIcc_of_mem hab ht)

/-- Extend a local time family by clamping time, not by asserting that the
original local family was already defined on the full interval. -/
def extend (V : TopologicalSpace.Opens unitInterval) (a b : unitInterval)
    (hab : a ≤ b) (hV : Icc a b ⊆ V) (A : P × V → X ≃ₜ X)
    (p : P × unitInterval) : X ≃ₜ X := A (p.1,clamp V a b hab hV p.2)

theorem continuous_extend (V : TopologicalSpace.Opens unitInterval) (a b : unitInterval)
    (hab : a ≤ b) (hV : Icc a b ⊆ V) (A : P × V → X ≃ₜ X)
    (hA : Continuous (fun z : (P × V) × X => A z.1 z.2)) :
    Continuous (fun z : (P × unitInterval) × X => extend V a b hab hV A z.1 z.2) :=
  hA.comp ((continuous_fst.fst.prodMk
    ((clamp V a b hab hV).continuous.comp continuous_fst.snd)).prodMk continuous_snd)

theorem continuous_extend_symm (V : TopologicalSpace.Opens unitInterval) (a b : unitInterval)
    (hab : a ≤ b) (hV : Icc a b ⊆ V) (A : P × V → X ≃ₜ X)
    (hAi : Continuous (fun z : (P × V) × X => (A z.1).symm z.2)) :
    Continuous (fun z : (P × unitInterval) × X =>
      (extend V a b hab hV A z.1).symm z.2) :=
  hAi.comp ((continuous_fst.fst.prodMk
    ((clamp V a b hab hV).continuous.comp continuous_fst.snd)).prodMk continuous_snd)

omit [TopologicalSpace P] in
theorem extend_eq (V : TopologicalSpace.Opens unitInterval) (a b : unitInterval)
    (hab : a ≤ b) (hV : Icc a b ⊆ V) (A : P × V → X ≃ₜ X)
    (p : P) (t : unitInterval) (ht : t ∈ Icc a b) :
    extend V a b hab hV A (p,t) = A (p,⟨t,hV ht⟩) := by
  simp only [extend,clamp_eq V a b hab hV t ht]

omit [TopologicalSpace P] in
theorem extend_fixed (V : TopologicalSpace.Opens unitInterval) (a b : unitInterval)
    (hab : a ≤ b) (hV : Icc a b ⊆ V) (A : P × V → X ≃ₜ X)
    (K : Set X) (hfix : ∀ p x, x ∉ K → A p x = x) :
    ∀ p x, x ∉ K → extend V a b hab hV A p x = x := by
  intro p x hx
  exact hfix _ x hx

omit [TopologicalSpace P] in
theorem extend_parameter_identity (V : TopologicalSpace.Opens unitInterval)
    (a b : unitInterval) (hab : a ≤ b) (hV : Icc a b ⊆ V)
    (A : P × V → X ≃ₜ X) (p₀ : P)
    (hid : ∀ t, A (p₀,t) = Homeomorph.refl X) (t : unitInterval) :
    extend V a b hab hV A (p₀,t) = Homeomorph.refl X := hid _

end LashofTimeClamp
