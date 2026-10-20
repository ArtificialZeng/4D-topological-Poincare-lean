import VanKampenKernel

/-! Pushout cancellation using the existing actual kernel computation. -/
noncomputable section
set_option autoImplicit false
open CategoryTheory

namespace Poincare4D.OpenCoverPi1Replacement
universe u

/-- If the right incoming map in a group pushout is bijective, the left
outgoing map is bijective. Both conclusions follow from the already proved
surjectivity and complete normal-closure kernel computation. -/
theorem pushout_left_bijective_of_right_bijective
    {A G H P : GrpCat.{u}} (f : A ⟶ G) (g : A ⟶ H)
    (j : G ⟶ P) (k : H ⟶ P) (h : IsPushout f g j k)
    (hg : Function.Bijective g) : Function.Bijective j := by
  obtain ⟨hj, hker⟩ := ComplementMeridians.pushout_surjective_and_kernel
    f g j k h hg.surjective
  refine ⟨?_, hj⟩
  apply (MonoidHom.ker_eq_bot_iff j.hom).mp
  rw [hker]
  apply le_antisymm _ bot_le
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨a, ha, rfl⟩
  have ha1 : a = 1 := hg.injective (by
    simpa only [map_one] using MonoidHom.mem_ker.mp ha)
  exact (Subgroup.mem_bot).mpr (by rw [ha1, map_one])

end Poincare4D.OpenCoverPi1Replacement
