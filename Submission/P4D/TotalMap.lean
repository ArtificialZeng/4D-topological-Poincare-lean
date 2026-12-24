import Submission.P4D.Port436
import Submission.P4D.IsotopyPullback

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Function
open LashofFormalSpatialGerms
open PunctureSmoothing

namespace DS027

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {P : Type*} [TopologicalSpace P]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]
  {X C K : Set M}

/-- The total-space map moving both physical tangent coordinates. -/
def Lmap {F : FormalRepresentative (E := E) P M Q X}
    (hCU : C ⊆ F.domain) (hKC : K ⊆ C)
    {Ht : unitInterval → M ≃ₜ M} (hcont : Continuous (fun z : unitInterval × M => Ht z.1 z.2))
    (hC : ∀ t, Ht t '' C = C) (hfix : ∀ t x, x ∉ K → Ht t x = x) :
    C(FamilyTotal (E := E) (P × unitInterval) M F.domain, FamilyTotal (E := E) P M F.domain) :=
  ⟨fun z => by
    refine ⟨((z.val.1.1.1, ⟨Ht z.val.1.1.2 z.val.1.2.val,
      domain_invariance hCU hKC hC hfix z.val.1.1.2 z.val.1.2.val z.val.1.2.property⟩),
      (Ht z.val.1.1.2 z.val.1.2.val, Ht z.val.1.1.2 z.val.2.2)), ?_⟩
    rfl,
   by
    -- continuity via explicit component functions
    have hz1 : Continuous (fun z : FamilyTotal (E := E) (P × unitInterval) M F.domain => z.val) :=
      continuous_subtype_val
    have hz11 : Continuous (fun z : FamilyTotal (E := E) (P × unitInterval) M F.domain =>
        z.val.1) := hz1.fst
    have hp : Continuous (fun z : FamilyTotal (E := E) (P × unitInterval) M F.domain =>
        z.val.1.1.1) := hz11.fst.fst
    have hz112 : Continuous (fun z : FamilyTotal (E := E) (P × unitInterval) M F.domain =>
        z.val.1.1.2) := hz11.fst.snd
    have hz12 : Continuous (fun z : FamilyTotal (E := E) (P × unitInterval) M F.domain =>
        z.val.1.2) := hz11.snd
    have hx : Continuous (fun z : FamilyTotal (E := E) (P × unitInterval) M F.domain =>
        z.val.1.2.val) := continuous_subtype_val.comp hz12
    have hy : Continuous (fun z : FamilyTotal (E := E) (P × unitInterval) M F.domain =>
        z.val.2.2) := hz1.snd.snd
    have hHx : Continuous (fun z : FamilyTotal (E := E) (P × unitInterval) M F.domain =>
        Ht z.val.1.1.2 z.val.1.2.val) := hcont.comp (hz112.prodMk hx)
    have hHy : Continuous (fun z : FamilyTotal (E := E) (P × unitInterval) M F.domain =>
        Ht z.val.1.1.2 z.val.2.2) := hcont.comp (hz112.prodMk hy)
    exact Continuous.subtype_mk ((hp.prodMk (hHx.subtype_mk _)).prodMk (hHx.prodMk hHy)) _⟩

end DS027
