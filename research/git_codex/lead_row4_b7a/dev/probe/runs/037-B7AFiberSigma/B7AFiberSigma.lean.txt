import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
universe u v w
namespace B7AReview

/-- Restrict a sigma equivalence to a predicate on the parent index. -/
def fiberSigmaEquiv
    {A : Type u}
    {B : Type v}
    {C : B → Type w}
    (e : A ≃ Sigma C)
    (P : B → Prop) :
    {a : A // P (e a).1} ≃
      (Σ b : {b : B // P b}, C b.val) where
  toFun a :=
    ⟨⟨(e a.val).1,a.property⟩,(e a.val).2⟩
  invFun p :=
    ⟨e.symm ⟨p.1.val,p.2⟩,by
      have h := e.apply_symm_apply ⟨p.1.val,p.2⟩
      change P (e (e.symm ⟨p.1.val,p.2⟩)).1
      rw [h]
      exact p.1.property⟩
  left_inv a := by
    apply Subtype.ext
    exact e.symm_apply_apply a.val
  right_inv p := by
    apply Sigma.ext
    · apply Subtype.ext
      exact congrArg Sigma.fst
        (e.apply_symm_apply ⟨p.1.val,p.2⟩)
    · have h := e.apply_symm_apply ⟨p.1.val,p.2⟩
      exact (Sigma.mk.inj h).2

@[simp] theorem fiberSigmaEquiv_parent
    {A : Type u}
    {B : Type v}
    {C : B → Type w}
    (e : A ≃ Sigma C)
    (P : B → Prop)
    (a : {a : A // P (e a).1}) :
    ((fiberSigmaEquiv e P a).1 : B) = (e a.val).1 := rfl

end B7AReview
