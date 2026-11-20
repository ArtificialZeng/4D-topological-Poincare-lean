import I5XRelativeH2
import I4CTriple
import I4CBridge

/-! The I4 chain triple, instantiated on the literal nested subtypes of I5. -/

noncomputable section
set_option autoImplicit false

open Set Function Topology TopologicalSpace CategoryTheory
open scoped ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open DifferentialGeometry.Topology

theorem relativeTripleVanishingTarget_holds : relativeTripleVanishingTarget := by
  intro Z _ A B C hAB hBC
  let a : Set C := {z | z.val ∈ A}
  let b : Set C := {z | z.val ∈ B}
  have hab : a ⊆ b := fun _ hz => hAB hz
  let e : B ≃ₜ b :=
    { toFun := fun v => ⟨⟨v.val, hBC v.property⟩, v.property⟩
      invFun := fun v => ⟨v.val.val, v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let s : Set B := {z | z.val ∈ A}
  let t := I4C.subOfSubset a b
  let es : s ≃ₜ t :=
    { toFun := fun v => ⟨e v.val, v.property⟩
      invFun := fun v => ⟨e.symm v.val, v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  let f : C(B, b) := ⟨e, e.continuous⟩
  have hf : MapsTo f s t := fun _ hz => hz
  have hsurj (i : ℕ) : Surjective (integralRelativeHomologyMap i f hf) :=
    (I4C.integralRelativeHomologyMap_bijective_of_homotopyEquiv f hf
      ⟨e.toHomotopyEquiv, rfl⟩ ⟨es.toHomotopyEquiv, rfl⟩ i).2
  have hsub (i : ℕ) (h : Subsingleton (relH i B A)) : Subsingleton (integralRelativeHomology i t) := by
    let := h
    exact (hsurj i).subsingleton
  constructor
  · intro hBA hCB
    let h₂ := hsub 2 hBA
    have he := (I4C.integralTripleShortComplex_shortExact a b hab).homology_exact₂ 2
    have hExact := (ShortComplex.moduleCat_exact_iff _).mp he
    refine ⟨fun x y => ?_⟩
    have hzero (g : relH 2 C A) : g = 0 := by
      have heq : HomologicalComplex.homologyMap (I4C.integralTripleChainG a b hab) 2 g = 0 := hCB.allEq _ _
      obtain ⟨v, hv⟩ := hExact g heq
      let F : integralRelativeHomology 2 t →ₗ[ℤ] relH 2 C A :=
        (HomologicalComplex.homologyMap (I4C.integralTripleChainF a b) 2).hom
      change F v = g at hv
      rw [h₂.allEq v 0, map_zero] at hv
      exact hv.symm
    exact (hzero x).trans (hzero y).symm
  · intro hCA hBA
    apply I4C.integralTriple_subsingleton_of_zero_and_subsingleton a b hab 1 _ (hsub 1 hBA)
    ext x
    rw [hCA.allEq x 0, map_zero]
    rfl

end Poincare4D.H1.Handle.I5X
