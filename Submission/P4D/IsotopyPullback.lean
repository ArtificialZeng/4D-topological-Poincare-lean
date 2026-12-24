import Submission.P4D.Port436
import Submission.P4D.TopCellIsotopy
import Submission.P4D.FormalSpatialGerms

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Function
open LashofFormalSpatialGerms

namespace DS027

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {P : Type*} [TopologicalSpace P]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]
  {X C K : Set M}

/-- The spatial domain of the original formal representative is invariant under the isotopy. -/
theorem domain_invariance {F : FormalRepresentative (E := E) P M Q X}
    (hCU : C ⊆ F.domain) (hKC : K ⊆ C)
    {Ht : unitInterval → M ≃ₜ M} (hC : ∀ t, Ht t '' C = C)
    (hfix : ∀ t x, x ∉ K → Ht t x = x) :
    ∀ (t : unitInterval) (x : M), x ∈ F.domain → Ht t x ∈ F.domain := by
  intro t x hx
  by_cases hxC : x ∈ C
  · have : Ht t x ∈ Ht t '' C := ⟨x, hxC, rfl⟩
    rw [hC t] at this
    exact hCU this
  · have hxK : x ∉ K := fun h => hxC (hKC h)
    rw [hfix t x hxK]
    exact hx

/-- The parameter-and-space map moving only the spatial point. -/
def Jmap {F : FormalRepresentative (E := E) P M Q X}
    (hCU : C ⊆ F.domain) (hKC : K ⊆ C)
    {Ht : unitInterval → M ≃ₜ M} (hcont : Continuous (fun z : unitInterval × M => Ht z.1 z.2))
    (hC : ∀ t, Ht t '' C = C) (hfix : ∀ t x, x ∉ K → Ht t x = x) :
    C((P × unitInterval) × F.domain, P × F.domain) :=
  ⟨fun z => (z.1.1, ⟨Ht z.1.2 z.2.val,
      domain_invariance hCU hKC hC hfix z.1.2 z.2.val z.2.property⟩),
    continuous_fst.comp continuous_fst |>.prodMk <|
      ((hcont.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _)⟩

end DS027
