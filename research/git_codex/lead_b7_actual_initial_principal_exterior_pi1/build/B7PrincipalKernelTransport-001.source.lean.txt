import B7PrincipalFillingAlgebra

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000

open Set
namespace Poincare4D.B7InitialPrincipal

variable {A L R A' L' R' Z : Type}
  [Group A] [Group L] [Group R] [Group A'] [Group L'] [Group R'] [Group Z]

/-- Read the kernel formula through bijective changes of the three input groups. -/
theorem transport_left_kernel (f : A →* L) (g : A →* R) (i : L →* Z)
    (f' : A' →* L') (g' : A' →* R') (a : A' →* A) (l : L' →* L) (r : R' →* R)
    (sa : Function.Surjective a) (bl : Function.Bijective l) (ir : Function.Injective r)
    (hf : f.comp a = l.comp f') (hg : g.comp a = r.comp g')
    (hk : i.ker = Subgroup.normalClosure (f '' (g.ker : Set A))) :
    (i.comp l).ker = Subgroup.normalClosure (f' '' (g'.ker : Set A')) := by
  let e := MulEquiv.ofBijective l bl
  let K := f '' (g.ker : Set A)
  let S := f' '' (g'.ker : Set A')
  have he (x : L') : e x = l x := rfl
  have hf' (x : A') : f (a x) = l (f' x) := DFunLike.congr_fun hf x
  have hg' (x : A') : g (a x) = r (g' x) := DFunLike.congr_fun hg x
  have hset : e ⁻¹' K = S := by
    ext x
    change l x ∈ K ↔ x ∈ S
    constructor
    · rintro ⟨y,hy,hyx⟩
      obtain ⟨z,rfl⟩ := sa y
      have h : r (g' z) = 1 := (hg' z).symm.trans hy
      exact ⟨z,ir (h.trans (map_one r).symm),bl.injective ((hf' z).symm.trans hyx)⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨a z,(hg' z).trans ((congrArg r (show g' z = 1 from hz)).trans (map_one r)),hf' z⟩
  have hnorm : Subgroup.normalClosure (e ⁻¹' K) = (Subgroup.normalClosure K).comap e :=
    Subgroup.comap_normalClosure K e
  change i.ker.comap (e : L' →* L) = Subgroup.normalClosure S
  exact (congrArg (Subgroup.comap (e : L' →* L)) hk).trans
    (hnorm.symm.trans (congrArg Subgroup.normalClosure hset))

end Poincare4D.B7InitialPrincipal
