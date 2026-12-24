import Submission.P4D.Port436
import Submission.P4D.ZeroTime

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

/-- At time zero the total-space map is the identity on the parameter total. -/
theorem Lmap_atZero {F : FormalRepresentative (E := E) P M Q X}
    (hCU : C ⊆ F.domain) (hKC : K ⊆ C)
    {Ht : unitInterval → M ≃ₜ M} (hcont : Continuous (fun z : unitInterval × M => Ht z.1 z.2))
    (h0 : Ht 0 = Homeomorph.refl M)
    (hC : ∀ t, Ht t '' C = C) (hfix : ∀ t x, x ∉ K → Ht t x = x)
    (z : FamilyTotal (E := E) (P × unitInterval) M F.domain)
    (hz : z.val.1.1.2 = 0) :
    (Lmap hCU hKC hcont hC hfix) z
      = ⟨((z.val.1.1.1, (⟨z.val.1.2.val, z.val.1.2.property⟩ : F.domain)),
          (z.val.2.1, z.val.2.2)), z.property⟩ := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · -- first coordinate: (p, Ht 0 x) = (p, x)
    refine Prod.ext ?_ ?_
    · rfl
    · apply Subtype.ext
      show Ht z.val.1.1.2 z.val.1.2.val = z.val.1.2.val
      rw [hz]
      rw [h0]
      rfl
  · -- second coordinate: (Ht 0 x, Ht 0 y) = (m, y)
    refine Prod.ext ?_ ?_
    · show Ht z.val.1.1.2 z.val.1.2.val = z.val.2.1
      rw [hz]
      rw [h0]
      rw [Homeomorph.refl_apply]
      exact z.property
    · show Ht z.val.1.1.2 z.val.2.2 = z.val.2.2
      rw [hz]
      rw [h0]
      rfl

end DS027
