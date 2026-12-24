import Submission.P4D.Port436
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Constructions

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Function

namespace ParameterHomeomorph

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]

theorem inverse_parameter (H : (P × X) ≃ₜ (P × X))
    (hp : ∀ z, (H z).1 = z.1) (z : P × X) : (H.symm z).1 = z.1 := by
  have h := hp (H.symm z)
  rw [H.apply_symm_apply] at h
  exact h.symm

/-- A parameter-preserving total homeomorphism induces genuine homeomorphisms
on its original fibers. Its own total inverse supplies their inverses. -/
def fiber (H : (P × X) ≃ₜ (P × X)) (hp : ∀ z, (H z).1 = z.1)
    (p : P) : X ≃ₜ X where
  toFun x := (H (p,x)).2
  invFun x := (H.symm (p,x)).2
  left_inv x := by
    have he : H (p,x) = (p,(H (p,x)).2) := Prod.ext (hp _) rfl
    have h := H.symm_apply_apply (p,x)
    rw [he] at h
    exact congrArg Prod.snd h
  right_inv x := by
    have he : H.symm (p,x) = (p,(H.symm (p,x)).2) :=
      Prod.ext (inverse_parameter H hp _) rfl
    have h := H.apply_symm_apply (p,x)
    rw [he] at h
    exact congrArg Prod.snd h
  continuous_toFun := (H.continuous.comp (continuous_const.prodMk continuous_id)).snd
  continuous_invFun := (H.symm.continuous.comp (continuous_const.prodMk continuous_id)).snd

theorem continuous_fiber (H : (P × X) ≃ₜ (P × X))
    (hp : ∀ z, (H z).1 = z.1) :
    Continuous (fun z : P × X => fiber H hp z.1 z.2) := H.continuous.snd

theorem continuous_fiber_symm (H : (P × X) ≃ₜ (P × X))
    (hp : ∀ z, (H z).1 = z.1) :
    Continuous (fun z : P × X => (fiber H hp z.1).symm z.2) := H.symm.continuous.snd

theorem fiber_eq_refl (H : (P × X) ≃ₜ (P × X))
    (hp : ∀ z, (H z).1 = z.1) (p : P)
    (hid : ∀ x, (H (p,x)).2 = x) : fiber H hp p = Homeomorph.refl X :=
  Homeomorph.ext hid

end ParameterHomeomorph
