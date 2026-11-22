import R11FReferenceBeltsR3

noncomputable section

namespace Poincare4D.R11F.R3.Reference

open Set Topology TopologicalSpace
open Section10Skeleton

private def drift : State ≃ₜ State where
  toFun p := (p.1,p.2.1,p.2.2.1+2,p.2.2.2)
  invFun p := (p.1,p.2.1,p.2.2.1-2,p.2.2.2)
  left_inv := fun p => Prod.ext rfl (Prod.ext rfl (Prod.ext (add_sub_cancel_right _ _) rfl))
  right_inv := fun p => Prod.ext rfl (Prod.ext rfl (Prod.ext (sub_add_cancel _ _) rfl))
  continuous_toFun := continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    (((continuous_fst.comp (continuous_snd.comp continuous_snd)).add continuous_const).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  continuous_invFun := continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
    (((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub continuous_const).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd))))

/-- Endpoint separation alone gives no finite altitude estimate. Here the
same two lower carriers clear, but the inverse source stays on trapped orbits. -/
theorem endpoint_clearance_without_arrival :
    ∃ e : State ≃ₜ State, Disjoint (e '' obstacles) (range rawPlus) ∧
      ∀ s : Sphere2, ∀ t : ℝ, modelMap t (e.symm (rawPlus s)) ∉ commonLevel := by
  refine ⟨drift,?_,?_⟩
  · apply Set.disjoint_left.mpr
    rintro y ⟨x,⟨q,hq⟩,hy⟩ ⟨s,hs⟩
    have hnorm : |q.val (2 : Fin 3)| ≤ 1 :=
      (show |q.val (2 : Fin 3)| ≤ ‖q.val‖ from PiLp.norm_apply_le q.val 2).trans
        (mem_sphere_zero_iff_norm.mp q.property).le
    have h := congrArg (fun p : State => p.2.2.1) ((congrArg drift hq).trans (hy.trans hs.symm))
    change q.val 2 + 2 = 0 at h
    linarith [(abs_le.mp hnorm).1]
  · intro s t h
    change (clock t half).val + (0-2+t*0^2*rate) = 1 at h
    have hu := clock_half_lt_one t
    linarith

end Poincare4D.R11F.R3.Reference
