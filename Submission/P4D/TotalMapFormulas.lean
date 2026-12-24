import Submission.P4D.Port436
import Submission.P4D.TotalMap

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

/-- The section formula for the total-space map. -/
theorem Lmap_section {F : FormalRepresentative (E := E) P M Q X}
    (hCU : C ⊆ F.domain) (hKC : K ⊆ C)
    {Ht : unitInterval → M ≃ₜ M} (hcont : Continuous (fun z : unitInterval × M => Ht z.1 z.2))
    (hC : ∀ t, Ht t '' C = C) (hfix : ∀ t x, x ∉ K → Ht t x = x)
    (b : (P × unitInterval) × F.domain) :
    (Lmap hCU hKC hcont hC hfix) ((FamilyBundle (E := E) (P × unitInterval) M F.domain).sectionMap b)
      = (FamilyBundle (E := E) P M F.domain).sectionMap
        ((Jmap hCU hKC hcont hC hfix) b) := by
  apply Subtype.ext
  simp only [Lmap, Jmap, FamilyBundle, pullback_section]
  rfl

/-- The projection formula for the total-space map. -/
theorem Lmap_projection {F : FormalRepresentative (E := E) P M Q X}
    (hCU : C ⊆ F.domain) (hKC : K ⊆ C)
    {Ht : unitInterval → M ≃ₜ M} (hcont : Continuous (fun z : unitInterval × M => Ht z.1 z.2))
    (hC : ∀ t, Ht t '' C = C) (hfix : ∀ t x, x ∉ K → Ht t x = x)
    (z : FamilyTotal (E := E) (P × unitInterval) M F.domain) :
    (FamilyBundle (E := E) P M F.domain).projection ((Lmap hCU hKC hcont hC hfix) z)
      = (Jmap hCU hKC hcont hC hfix) ((FamilyBundle (E := E) (P × unitInterval) M F.domain).projection z) := by
  simp only [Lmap, Jmap, FamilyBundle, pullback_projection]
  rfl

end DS027
