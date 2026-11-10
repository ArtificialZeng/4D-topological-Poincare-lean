import RestrictHomeoTarget

/-!
# Restriction of a homeomorphism to an invariant set (proof)

Proof of the frozen `restrictHomeoTarget`: the piecewise maps `F.piecewise h id` and `F.piecewise h.symm id` are
continuous because the two branches agree on the frontier of `F`, and they are inverse to each other because `h`
and `h.symm` preserve `F`.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.RestrictHomeo

open Set

/-- **Restriction of a homeomorphism to an invariant set.** -/
theorem restrictHomeo_holds : restrictHomeoTarget := by
  intro X _ h F hF hfr
  classical
  have hF' : ∀ x, h.symm x ∈ F ↔ x ∈ F := fun x => by
    rw [← hF (h.symm x), h.apply_symm_apply]
  have hfr' : ∀ x ∈ frontier F, h.symm x = x := fun x hx => by
    have h1 : h.symm (h x) = x := h.symm_apply_apply x
    rwa [hfr x hx] at h1
  refine ⟨{ toFun := F.piecewise h id
            invFun := F.piecewise h.symm id
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := Continuous.piecewise (fun x hx => hfr x hx) h.continuous continuous_id
            continuous_invFun := Continuous.piecewise (fun x hx => hfr' x hx) h.symm.continuous continuous_id },
    fun x hx => Set.piecewise_eq_of_mem _ _ _ hx, fun x hx => Set.piecewise_eq_of_notMem _ _ _ hx⟩
  · intro x
    by_cases hx : x ∈ F
    · have hhx : h x ∈ F := (hF x).2 hx
      show F.piecewise h.symm id (F.piecewise h id x) = x
      rw [Set.piecewise_eq_of_mem _ _ _ hx, Set.piecewise_eq_of_mem _ _ _ hhx, h.symm_apply_apply]
    · show F.piecewise h.symm id (F.piecewise h id x) = x
      rw [Set.piecewise_eq_of_notMem _ _ _ hx]
      show F.piecewise h.symm id x = x
      rw [Set.piecewise_eq_of_notMem _ _ _ hx]
      rfl
  · intro x
    by_cases hx : x ∈ F
    · have hhx : h.symm x ∈ F := (hF' x).2 hx
      show F.piecewise h id (F.piecewise h.symm id x) = x
      rw [Set.piecewise_eq_of_mem _ _ _ hx, Set.piecewise_eq_of_mem _ _ _ hhx, h.apply_symm_apply]
    · show F.piecewise h id (F.piecewise h.symm id x) = x
      rw [Set.piecewise_eq_of_notMem _ _ _ hx]
      show F.piecewise h id x = x
      rw [Set.piecewise_eq_of_notMem _ _ _ hx]
      rfl

end Poincare4D.RestrictHomeo
