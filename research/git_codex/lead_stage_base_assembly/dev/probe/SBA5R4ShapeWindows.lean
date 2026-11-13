import SBA5R4Final
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set
namespace Poincare4D.SBA5.R4
open SmoothStageLead
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
variable {n : ℕ} {sign : Fin n → Bool}

theorem outsideRep_unique {y : Ambient} {x x' : SBase.Block sign}
    (h : SBase.OutsideRep sign y x) (h' : SBase.OutsideRep sign y x') : x = x' := by
  obtain ⟨o,ho,hx⟩ := h
  obtain ⟨o',ho',hx'⟩ := h'
  have he : o = o' := Prod.ext (Subtype.ext (congrArg Prod.fst (ho.trans ho'.symm)))
    (Subtype.ext (congrArg Prod.snd (ho.trans ho'.symm)))
  rw [hx,hx',he]

theorem localRep_unique (k : Fin n) {y : Ambient} {x x' : SBase.Block sign}
    (h : SBase.LocalRep sign k y x) (h' : SBase.LocalRep sign k y x') : x = x' := by
  obtain ⟨p,hp,hx⟩ := h
  obtain ⟨p',hp',hx'⟩ := h'
  have he : p = p' := (ThreeStageSmoothAtlas.homeo sign k).injective (Subtype.ext (hp.trans hp'.symm))
  rw [hx,hx',he]

theorem formula_nested_compat (V W : Set H4) (F : H4 → Ambient)
    (rep : Ambient → SBase.Block sign → Prop) (e f : SBase.Chart sign)
    (he : SBase.Formula sign V F rep e) (hf : SBase.Formula sign W F rep f)
    (hsub : W ⊆ V)
    (hunique : ∀ u ∈ W, ∀ x x', rep (F u) x → rep (F u) x' → x = x') : Compat e f := by
  apply Compat.symm
  apply R3.compat_of_inverse_extension e f
  · intro u hu
    rw [hf.1] at hu
    rw [he.1]
    exact hsub hu
  · intro u hu
    have hw : u ∈ W := hf.1 ▸ hu
    exact hunique u hw _ _ (hf.2.1 u hw) (he.2.1 u (hsub hw))

theorem formula_nested_source (V W : Set H4) (F : H4 → Ambient)
    (rep : Ambient → SBase.Block sign → Prop) (e f : SBase.Chart sign)
    (he : SBase.Formula sign V F rep e) (hf : SBase.Formula sign W F rep f)
    (hsub : W ⊆ V)
    (hunique : ∀ u ∈ W, ∀ x x', rep (F u) x → rep (F u) x' → x = x')
    (x : SBase.Block sign) (hx : x ∈ e.source) (hw : e x ∈ W) : x ∈ f.source := by
  have ht : e x ∈ f.target := hf.1.symm ▸ hw
  have hinv : f.symm (e x) = e.symm (e x) :=
    hunique _ hw _ _ (hf.2.1 _ hw) (he.2.1 _ (hsub hw))
  have hs := f.map_target ht
  rw [hinv,e.left_inv hx] at hs
  exact hs
end Poincare4D.SBA5.R4
