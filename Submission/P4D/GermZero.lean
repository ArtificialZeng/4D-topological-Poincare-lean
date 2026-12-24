import Submission.P4D.Port436
import Submission.P4D.ZeroAgree

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Function
open LashofFormalSpatialGerms
open PunctureSmoothing PunctureSmoothing.Microbundle

namespace DS027

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {P : Type*} [TopologicalSpace P]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]
  {X C K : Set M}

/-- The germ equality at time zero. -/
theorem Gdef_reparam_zero_germ {F : FormalRepresentative (E := E) P M Q X}
    (hCU : C ⊆ F.domain) (hKC : K ⊆ C)
    {Ht : unitInterval → M ≃ₜ M} (hcont : Continuous (fun z : unitInterval × M => Ht z.1 z.2))
    (h0 : Ht 0 = Homeomorph.refl M)
    (hC : ∀ t, Ht t '' C = C) (hfix : ∀ t x, x ∉ K → Ht t x = x) :
    germ ((Gdef hCU hKC hcont hC hfix).reparam (atZero (P := P)))
      = germ F := by
  rw [germ_eq_iff]
  exact UniformlyAgree.symm (Gdef_reparam_zero_agree hCU hKC hcont h0 hC hfix)

end DS027
