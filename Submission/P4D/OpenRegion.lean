import Submission.P4D.Port436
import Submission.P4D.GermZero
import Submission.P4D.FormalReparam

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

/-- The time-forgetting parameter map. -/
def forgetTime : C(P × unitInterval, P) :=
  ⟨Prod.fst, continuous_fst⟩

/-- On the fixed open set the total-space map is the time-forgetting map. -/
theorem Lmap_eq_parameterTotal {F : FormalRepresentative (E := E) P M Q X}
    (hCU : C ⊆ F.domain) (hKC : K ⊆ C)
    {Ht : unitInterval → M ≃ₜ M} (hcont : Continuous (fun z : unitInterval × M => Ht z.1 z.2))
    (hC : ∀ t, Ht t '' C = C) (hfix : ∀ t x, x ∉ K → Ht t x = x)
    {O : TopologicalSpace.Opens M} (hfixO : ∀ t x, x ∈ O → Ht t x = x)
    (z : FamilyTotal (E := E) (P × unitInterval) M F.domain)
    (hxO : z.val.1.2.val ∈ O) (hyO : z.val.2.2 ∈ O) :
    (Lmap hCU hKC hcont hC hfix) z
      = parameterTotal (E := E) forgetTime F.domain z := by
  apply Subtype.ext
  have hLr : (Lmap hCU hKC hcont hC hfix) z
      = ⟨(((z.val.1.1.1, ⟨Ht z.val.1.1.2 z.val.1.2.val,
          domain_invariance hCU hKC hC hfix z.val.1.1.2 z.val.1.2.val z.val.1.2.property⟩),
        (Ht z.val.1.1.2 z.val.1.2.val, Ht z.val.1.1.2 z.val.2.2))), rfl⟩ := rfl
  have hRr : parameterTotal (E := E) forgetTime F.domain z
      = ⟨(((z.val.1.1.1, z.val.1.2), z.val.2)), z.property⟩ := rfl
  rw [hLr, hRr]
  refine Prod.ext ?_ ?_
  · refine Prod.ext rfl ?_
    exact Subtype.ext (hfixO _ _ hxO)
  · refine Prod.ext ?_ ?_
    · show Ht z.val.1.1.2 z.val.1.2.val = z.val.2.1
      rw [hfixO _ _ hxO]
      exact z.property
    · exact hfixO _ _ hyO

end DS027
