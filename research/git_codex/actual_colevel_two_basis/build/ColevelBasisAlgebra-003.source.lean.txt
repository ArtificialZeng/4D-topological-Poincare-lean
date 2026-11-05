import ColevelTwoBasisTarget

noncomputable section
set_option autoImplicit false
open Function
open scoped Classical
namespace Poincare4D.ActualColevelTwoBasis

section FiniteMixedFamily
variable {J : Type} [Fintype J] (p : J→Prop) (M : J→Type)
  [∀j,AddCommGroup (M j)]

/-- Genuine coordinate map, zero precisely on the off-degree cells. This is
only the finite algebra helper; the final caller must supply the REAL local
pair models and actual global cell-inclusion sum, not assume a basis. -/
def mixedCoordinateMap (v : ∀j,p j→M j) : ({j // p j}→₀ℤ) →+ (∀j,M j) where
  toFun x j := if h:p j then (x ⟨j,h⟩) • v j h else 0
  map_zero' := by
    funext j
    by_cases h:p j <;> simp [h]
  map_add' x y := by
    funext j
    by_cases h:p j <;> simp [h,add_zsmul]

theorem mixedCoordinateMap_bijective (v : ∀j,p j→M j)
    (hv : ∀j,∀h:p j,Bijective (fun n : ℤ => n • v j h))
    (hoff : ∀j,¬p j→Subsingleton (M j)) : Bijective (mixedCoordinateMap p M v) := by
  constructor
  · intro x y h
    apply Finsupp.ext
    intro j
    have hh:=congrFun h j.val
    change (if h:p j.val then x ⟨j.val,h⟩ • v j.val h else 0)=
      (if h:p j.val then y ⟨j.val,h⟩ • v j.val h else 0) at hh
    simp only [dite_eq_left j.property] at hh
    exact (hv j.val j.property).injective hh
  · intro y
    let f : {j // p j}→ℤ := fun j => (hv j.val j.property).surjective (y j.val) |>.choose
    let x : {j // p j}→₀ℤ := Finsupp.equivFunOnFinite.symm f
    refine ⟨x,?_⟩
    funext j
    by_cases h:p j
    · change (if h:p j then x ⟨j,h⟩ • v j h else 0)=y j
      rw [dite_eq_left h]
      have hx : x ⟨j,h⟩=f ⟨j,h⟩ :=
        congrFun (Finsupp.equivFunOnFinite.apply_symm_apply f) ⟨j,h⟩
      rw [hx]
      exact (hv j h).surjective (y j) |>.choose_spec
    · let _ := hoff j h
      exact Subsingleton.elim _ _

omit [Fintype J] in
theorem mixedCoordinateMap_single (v : ∀j,p j→M j) (i : {j // p j}) (n : ℤ) :
    mixedCoordinateMap p M v (Finsupp.single i n) i.val=n • v i.val i.property := by
  change (if h:p i.val then Finsupp.single i n ⟨i.val,h⟩ • v i.val h else 0)=_
  simp [i.property]

end FiniteMixedFamily

#print axioms mixedCoordinateMap_bijective
end Poincare4D.ActualColevelTwoBasis
