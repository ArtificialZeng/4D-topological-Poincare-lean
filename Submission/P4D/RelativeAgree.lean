import Submission.P4D.Port436
import Submission.P4D.OpenRegion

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

/-- The relative family agreement on the fixed open set. -/
theorem Gdef_relative_agree {F : FormalRepresentative (E := E) P M Q X}
    (hCU : C ⊆ F.domain) (hKC : K ⊆ C)
    {Ht : unitInterval → M ≃ₜ M} (hcont : Continuous (fun z : unitInterval × M => Ht z.1 z.2))
    (hC : ∀ t, Ht t '' C = C) (hfix : ∀ t x, x ∉ K → Ht t x = x)
    {A : Set M} (hAX : A ⊆ X)
    {O : TopologicalSpace.Opens M} (hAO : A ⊆ O)
    (hfixO : ∀ t x, x ∈ O → Ht t x = x) :
    UniformlyAgree (restrictRepresentative hAX (Gdef hCU hKC hcont hC hfix))
      ((restrictRepresentative hAX F).reparam (forgetTime (P := P))) := by
  -- the witness: the single spatial open U ⊓ O and the open source
  have hAW : A ⊆ F.domain ⊓ O := fun x hx => ⟨hAX.trans F.contains hx, hAO hx⟩
  have hdomF : (restrictRepresentative hAX (Gdef hCU hKC hcont hC hfix)).domain = F.domain := rfl
  have hdomG : ((restrictRepresentative hAX F).reparam (forgetTime (P := P))).domain = F.domain := rfl
  let S : Set (FamilyTotal (E := E) (P × unitInterval) M (F.domain ⊓ O)) :=
    ((fun z : FamilyTotal (E := E) (P × unitInterval) M (F.domain ⊓ O) => z.val.1.2.val) ⁻¹' (O : Set M)) ∩
    ((fun z : FamilyTotal (E := E) (P × unitInterval) M (F.domain ⊓ O) => z.val.2.1) ⁻¹' (O : Set M)) ∩
    ((fun z : FamilyTotal (E := E) (P × unitInterval) M (F.domain ⊓ O) => z.val.2.2) ⁻¹' (O : Set M)) ∩
    ((totalInclusion (E := E) (P := P × unitInterval) (inf_le_left : F.domain ⊓ O ≤ F.domain)) ⁻¹'
        (Gdef hCU hKC hcont hC hfix).map.source)
  refine ⟨F.domain ⊓ O, hAW, ?_, ?_, S, ?_, ?_, ?_⟩
  · rw [hdomF]; exact inf_le_left
  · rw [hdomG]; exact inf_le_left
  · -- openness of S
    have hzx : Continuous (fun z : FamilyTotal (E := E) (P × unitInterval) M (F.domain ⊓ O) =>
        z.val.1.2.val) :=
      continuous_subtype_val.comp (continuous_snd.comp (continuous_fst.comp continuous_subtype_val))
    have hzm : Continuous (fun z : FamilyTotal (E := E) (P × unitInterval) M (F.domain ⊓ O) =>
        z.val.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
    have hzy : Continuous (fun z : FamilyTotal (E := E) (P × unitInterval) M (F.domain ⊓ O) =>
        z.val.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
    have hzc : Continuous (totalInclusion (E := E) (P := P × unitInterval) (inf_le_left : F.domain ⊓ O ≤ F.domain)) :=
      (totalInclusion (E := E) (P := P × unitInterval) (inf_le_left : F.domain ⊓ O ≤ F.domain)).continuous
    have h1 : IsOpen ((fun z : FamilyTotal (E := E) (P × unitInterval) M (F.domain ⊓ O) =>
        z.val.1.2.val) ⁻¹' (O : Set M)) := O.isOpen.preimage hzx
    have h2 : IsOpen ((fun z : FamilyTotal (E := E) (P × unitInterval) M (F.domain ⊓ O) =>
        z.val.2.1) ⁻¹' (O : Set M)) := O.isOpen.preimage hzm
    have h3 : IsOpen ((fun z : FamilyTotal (E := E) (P × unitInterval) M (F.domain ⊓ O) =>
        z.val.2.2) ⁻¹' (O : Set M)) := O.isOpen.preimage hzy
    have h4 : IsOpen ((totalInclusion (E := E) (P := P × unitInterval) (inf_le_left : F.domain ⊓ O ≤ F.domain)) ⁻¹'
        (Gdef hCU hKC hcont hC hfix).map.source) :=
      (Gdef hCU hKC hcont hC hfix).map.open_source.preimage hzc
    show IsOpen S
    exact ((h1.inter h2).inter h3).inter h4
  · -- the whole section lies in S
    intro b
    show (FamilyBundle (E := E) (P × unitInterval) M (F.domain ⊓ O)).sectionMap b ∈ S
    simp only [S, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact b.2.property.2
    · exact b.2.property.2
    · exact b.2.property.2
    · show totalInclusion (E := E) (P := P × unitInterval)
          (inf_le_left : F.domain ⊓ O ≤ F.domain)
          ((FamilyBundle (E := E) (P × unitInterval) M (F.domain ⊓ O)).sectionMap b) ∈
          (Gdef hCU hKC hcont hC hfix).map.source
      rw [totalInclusion_section]
      exact (Gdef hCU hKC hcont hC hfix).map.section_mem_source
        (baseInclusion (P := P × unitInterval) (inf_le_left : F.domain ⊓ O ≤ F.domain) b)
  · -- the three clauses on S
    intro z hz
    simp only [S, Set.mem_inter_iff, Set.mem_preimage] at hz
    obtain ⟨⟨⟨hzxO, hzmO⟩, hzyO⟩, hzsrc⟩ := hz
    have hzincl_x : (totalInclusion (E := E) (P := P × unitInterval) (inf_le_left : F.domain ⊓ O ≤ F.domain) z).val.1.2.val ∈ O := hzxO
    have hzincl_y : (totalInclusion (E := E) (P := P × unitInterval) (inf_le_left : F.domain ⊓ O ≤ F.domain) z).val.2.2 ∈ O := hzyO
    refine ⟨?_, ?_, ?_⟩
    · exact hzsrc
    · change (parameterTotal (E := E) (forgetTime (P := P)) F.domain)
        (totalInclusion (E := E) (P := P × unitInterval) (inf_le_left : F.domain ⊓ O ≤ F.domain) z) ∈ F.map.source
      rw [← Lmap_eq_parameterTotal hCU hKC hcont hC hfix hfixO
        (totalInclusion (E := E) (P := P × unitInterval) (inf_le_left : F.domain ⊓ O ≤ F.domain) z) hzincl_x hzincl_y]
      exact hzsrc
    · change F.map.toFun ((Lmap hCU hKC hcont hC hfix)
          (totalInclusion (E := E) (P := P × unitInterval) (inf_le_left : F.domain ⊓ O ≤ F.domain) z))
        = F.map.toFun ((parameterTotal (E := E) (forgetTime (P := P)) F.domain)
          (totalInclusion (E := E) (P := P × unitInterval) (inf_le_left : F.domain ⊓ O ≤ F.domain) z))
      rw [Lmap_eq_parameterTotal hCU hKC hcont hC hfix hfixO
        (totalInclusion (E := E) (P := P × unitInterval) (inf_le_left : F.domain ⊓ O ≤ F.domain) z) hzincl_x hzincl_y]

end DS027
