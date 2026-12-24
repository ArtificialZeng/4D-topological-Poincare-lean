import Submission.P4D.Port436
import Submission.P4D.GBundle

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

/-- The actual formal representative over the isotopy parameter. -/
def Gdef {F : FormalRepresentative (E := E) P M Q X}
    (hCU : C ⊆ F.domain) (hKC : K ⊆ C)
    {Ht : unitInterval → M ≃ₜ M} (hcont : Continuous (fun z : unitInterval × M => Ht z.1 z.2))
    (hC : ∀ t, Ht t '' C = C) (hfix : ∀ t x, x ∉ K → Ht t x = x) :
    FormalRepresentative (E := E) (P × unitInterval) M Q X where
  domain := F.domain
  contains := F.contains
  base := F.base.comp (Jmap hCU hKC hcont hC hfix)
  map := Gbundle hCU hKC hcont hC hfix

/-- The domain, contains and base fields are the expected ones. -/
theorem Gdef_domain {F : FormalRepresentative (E := E) P M Q X}
    (hCU : C ⊆ F.domain) (hKC : K ⊆ C)
    {Ht : unitInterval → M ≃ₜ M} (hcont : Continuous (fun z : unitInterval × M => Ht z.1 z.2))
    (hC : ∀ t, Ht t '' C = C) (hfix : ∀ t x, x ∉ K → Ht t x = x) :
    (Gdef hCU hKC hcont hC hfix).domain = F.domain ∧
    (Gdef hCU hKC hcont hC hfix).contains = F.contains :=
  ⟨rfl, rfl⟩

/-- The exact inverse-image source. -/
theorem Gdef_source_eq {F : FormalRepresentative (E := E) P M Q X}
    (hCU : C ⊆ F.domain) (hKC : K ⊆ C)
    {Ht : unitInterval → M ≃ₜ M} (hcont : Continuous (fun z : unitInterval × M => Ht z.1 z.2))
    (hC : ∀ t, Ht t '' C = C) (hfix : ∀ t x, x ∉ K → Ht t x = x) :
    (Gdef hCU hKC hcont hC hfix).map.source
      = (Lmap hCU hKC hcont hC hfix) ⁻¹' F.map.source := rfl

/-- The pointwise map formula. -/
theorem Gdef_toFun_eq {F : FormalRepresentative (E := E) P M Q X}
    (hCU : C ⊆ F.domain) (hKC : K ⊆ C)
    {Ht : unitInterval → M ≃ₜ M} (hcont : Continuous (fun z : unitInterval × M => Ht z.1 z.2))
    (hC : ∀ t, Ht t '' C = C) (hfix : ∀ t x, x ∉ K → Ht t x = x)
    (z : FamilyTotal (E := E) (P × unitInterval) M F.domain) :
    (Gdef hCU hKC hcont hC hfix).map.toFun z = F.map.toFun ((Lmap hCU hKC hcont hC hfix) z) := rfl

end DS027
