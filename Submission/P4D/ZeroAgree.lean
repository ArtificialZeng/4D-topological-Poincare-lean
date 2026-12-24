import Submission.P4D.Port436
import Submission.P4D.ZeroTimeTotal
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

/-- The total-space map sends the `atZero` parameter total back to the point. -/
theorem Lmap_parameterTotal_atZero {F : FormalRepresentative (E := E) P M Q X}
    (hCU : C ⊆ F.domain) (hKC : K ⊆ C)
    {Ht : unitInterval → M ≃ₜ M} (hcont : Continuous (fun z : unitInterval × M => Ht z.1 z.2))
    (h0 : Ht 0 = Homeomorph.refl M)
    (hC : ∀ t, Ht t '' C = C) (hfix : ∀ t x, x ∉ K → Ht t x = x)
    (z : FamilyTotal (E := E) P M F.domain) :
    (Lmap hCU hKC hcont hC hfix)
      (parameterTotal (E := E) (atZero (P := P)) F.domain z) = z := by
  have hztime : (parameterTotal (E := E) (atZero (P := P)) F.domain z).val.1.1.2 = 0 := rfl
  have hL := Lmap_atZero hCU hKC hcont h0 hC hfix
    (parameterTotal (E := E) (atZero (P := P)) F.domain z) hztime
  rw [hL]
  apply Subtype.ext
  rfl

/-- The zero-time reparametrization agrees with F. -/
theorem Gdef_reparam_zero_agree {F : FormalRepresentative (E := E) P M Q X}
    (hCU : C ⊆ F.domain) (hKC : K ⊆ C)
    {Ht : unitInterval → M ≃ₜ M} (hcont : Continuous (fun z : unitInterval × M => Ht z.1 z.2))
    (h0 : Ht 0 = Homeomorph.refl M)
    (hC : ∀ t, Ht t '' C = C) (hfix : ∀ t x, x ∉ K → Ht t x = x) :
    UniformlyAgree F ((Gdef hCU hKC hcont hC hfix).reparam (atZero (P := P))) := by
  -- the reparametrised representative and F share the domain
  have hdom : ((Gdef hCU hKC hcont hC hfix).reparam (atZero (P := P))).domain = F.domain := rfl
  refine ⟨F.domain, F.contains, le_rfl, hdom.symm.le, F.map.source, F.map.open_source,
    F.map.section_mem_source, ?_⟩
  intro z hz
  have hztime : (parameterTotal (E := E) (atZero (P := P)) F.domain z).val.1.1.2 = 0 := rfl
  have hL := Lmap_atZero hCU hKC hcont h0 hC hfix
    (parameterTotal (E := E) (atZero (P := P)) F.domain z) hztime
  refine ⟨?_, ?_, ?_⟩
  · rw [show (totalInclusion (E := E) le_rfl z : FamilyTotal (E := E) P M F.domain) = z
      from totalInclusion_id (E := E) F.domain z]
    exact hz
  · -- membership in the reparametrised source
    show (parameterTotal (E := E) (atZero (P := P)) F.domain) (totalInclusion (E := E) hdom.symm.le z)
      ∈ (Gdef hCU hKC hcont hC hfix).map.source
    rw [show (totalInclusion (E := E) hdom.symm.le z :
        FamilyTotal (E := E) P M F.domain) = z
      from totalInclusion_id (E := E) F.domain z]
    show (Lmap hCU hKC hcont hC hfix)
      ((parameterTotal (E := E) (atZero (P := P)) F.domain) z) ∈ F.map.source
    rw [hL]
    exact hz
  · -- the values agree
    show F.map.toFun (totalInclusion (E := E) le_rfl z)
      = (Gdef hCU hKC hcont hC hfix).map.toFun
        ((parameterTotal (E := E) (atZero (P := P)) F.domain) (totalInclusion (E := E) hdom.symm.le z))
    rw [show (totalInclusion (E := E) le_rfl z : FamilyTotal (E := E) P M F.domain) = z
        from totalInclusion_id (E := E) F.domain z,
      show (totalInclusion (E := E) hdom.symm.le z :
        FamilyTotal (E := E) P M F.domain) = z
        from totalInclusion_id (E := E) F.domain z]
    show F.map.toFun z = F.map.toFun ((Lmap hCU hKC hcont hC hfix)
      ((parameterTotal (E := E) (atZero (P := P)) F.domain) z))
    rw [Lmap_parameterTotal_atZero hCU hKC hcont h0 hC hfix z]

end DS027
