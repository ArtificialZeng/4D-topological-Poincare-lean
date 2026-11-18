import B7RestrictedPortCompare

/-! Persistence for a morphism of the checked group pushout squares. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000

open CategoryTheory

namespace Poincare4D.B7RestrictedPort

theorem pushout_compare_bijective
    {A L R X A₀ L₀ R₀ X₀ : GrpCat}
    {f : A ⟶ L} {g : A ⟶ R} {i : L ⟶ X} {j : R ⟶ X}
    {f₀ : A₀ ⟶ L₀} {g₀ : A₀ ⟶ R₀} {i₀ : L₀ ⟶ X₀} {j₀ : R₀ ⟶ X₀}
    (P : IsPushout f g i j) (P₀ : IsPushout f₀ g₀ i₀ j₀)
    (c : A ⟶ A₀) (l : L ⟶ L₀) (r : R ⟶ R₀) (x : X ⟶ X₀)
    (hf : f ≫ l = c ≫ f₀) (hg : g ≫ r = c ≫ g₀)
    (hi : i ≫ x = l ≫ i₀) (hj : j ≫ x = r ≫ j₀)
    (hc : Function.Surjective c.hom) (hl : Function.Bijective l.hom)
    (hr : Function.Bijective r.hom) : Function.Bijective x.hom := by
  let el := MulEquiv.ofBijective l.hom hl
  let er := MulEquiv.ofBijective r.hom hr
  let linv : L₀ ⟶ L := GrpCat.ofHom el.symm.toMonoidHom
  let rinv : R₀ ⟶ R := GrpCat.ofHom er.symm.toMonoidHom
  have ll : l ≫ linv = 𝟙 L := by
    apply GrpCat.ext
    exact el.symm_apply_apply
  have ll₀ : linv ≫ l = 𝟙 L₀ := by
    apply GrpCat.ext
    exact el.apply_symm_apply
  have rr : r ≫ rinv = 𝟙 R := by
    apply GrpCat.ext
    exact er.symm_apply_apply
  have rr₀ : rinv ≫ r = 𝟙 R₀ := by
    apply GrpCat.ext
    exact er.apply_symm_apply
  have hcompat : f₀ ≫ linv ≫ i = g₀ ≫ rinv ≫ j := by
    apply GrpCat.ext
    intro v
    obtain ⟨u, rfl⟩ := hc v
    have hpre : c ≫ f₀ ≫ linv ≫ i = c ≫ g₀ ≫ rinv ≫ j := by
      rw [← Category.assoc c f₀, ← Category.assoc c g₀, ← hf, ← hg,
        Category.assoc f, Category.assoc g, ← Category.assoc l, ← Category.assoc r,
        ll, rr, Category.id_comp, Category.id_comp]
      exact P.w
    exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom hpre) u
  let y : X₀ ⟶ X := P₀.desc (linv ≫ i) (rinv ≫ j) hcompat
  have hyi : i₀ ≫ y = linv ≫ i := P₀.inl_desc _ _ _
  have hyj : j₀ ≫ y = rinv ≫ j := P₀.inr_desc _ _ _
  have hxy : x ≫ y = 𝟙 X := by
    apply P.hom_ext
    · rw [← Category.assoc i, hi, Category.assoc l, hyi, ← Category.assoc l,
        ll, Category.id_comp, Category.comp_id]
    · rw [← Category.assoc j, hj, Category.assoc r, hyj, ← Category.assoc r,
        rr, Category.id_comp, Category.comp_id]
  have hyx : y ≫ x = 𝟙 X₀ := by
    apply P₀.hom_ext
    · rw [← Category.assoc i₀, hyi, Category.assoc linv, hi, ← Category.assoc linv,
        ll₀, Category.id_comp, Category.comp_id]
    · rw [← Category.assoc j₀, hyj, Category.assoc rinv, hj, ← Category.assoc rinv,
        rr₀, Category.id_comp, Category.comp_id]
  have hleft : Function.LeftInverse y.hom x.hom :=
    fun u => DFunLike.congr_fun (congrArg GrpCat.Hom.hom hxy) u
  have hright : Function.RightInverse y.hom x.hom :=
    fun u => DFunLike.congr_fun (congrArg GrpCat.Hom.hom hyx) u
  exact ⟨hleft.injective, hright.surjective⟩

end Poincare4D.B7RestrictedPort
