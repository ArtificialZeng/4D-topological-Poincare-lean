import Submission.P4D.Port436
import Submission.P4D.TotalMapFormulas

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

/-- The total-space map is injective on a fixed fibre of the pullback projection. -/
theorem Lmap_injective_on_fibre {F : FormalRepresentative (E := E) P M Q X}
    (hCU : C ⊆ F.domain) (hKC : K ⊆ C)
    {Ht : unitInterval → M ≃ₜ M} (hcont : Continuous (fun z : unitInterval × M => Ht z.1 z.2))
    (hC : ∀ t, Ht t '' C = C) (hfix : ∀ t x, x ∉ K → Ht t x = x)
    (b : (P × unitInterval) × F.domain)
    {z₁ z₂ : FamilyTotal (E := E) (P × unitInterval) M F.domain}
    (h₁ : (FamilyBundle (E := E) (P × unitInterval) M F.domain).projection z₁ = b)
    (h₂ : (FamilyBundle (E := E) (P × unitInterval) M F.domain).projection z₂ = b)
    (hL : (Lmap hCU hKC hcont hC hfix) z₁ = (Lmap hCU hKC hcont hC hfix) z₂) : z₁ = z₂ := by
  -- unpack the common projections
  have hb₁' : (FamilyBundle (E := E) (P × unitInterval) M F.domain).projection z₁ = b := h₁
  have hb₂' : (FamilyBundle (E := E) (P × unitInterval) M F.domain).projection z₂ = b := h₂
  have hp1 : z₁.val.1.1.1 = b.1.1 := congrArg (fun w : (P × unitInterval) × F.domain => w.1.1) hb₁'
  have hp2 : z₂.val.1.1.1 = b.1.1 := congrArg (fun w : (P × unitInterval) × F.domain => w.1.1) hb₂'
  have ht1 : z₁.val.1.1.2 = b.1.2 := congrArg (fun w : (P × unitInterval) × F.domain => w.1.2) hb₁'
  have ht2 : z₂.val.1.1.2 = b.1.2 := congrArg (fun w : (P × unitInterval) × F.domain => w.1.2) hb₂'
  have hx1 : z₁.val.1.2 = b.2 := congrArg (fun w : (P × unitInterval) × F.domain => w.2) hb₁'
  have hx2 : z₂.val.1.2 = b.2 := congrArg (fun w : (P × unitInterval) × F.domain => w.2) hb₂'
  -- the first projection coordinates agree in the image
  have hpair := congrArg Subtype.val hL
  have hfirst : (z₁.val.1.1.1, (⟨Ht z₁.val.1.1.2 z₁.val.1.2.val,
      domain_invariance hCU hKC hC hfix z₁.val.1.1.2 z₁.val.1.2.val z₁.val.1.2.property⟩ : F.domain))
      = (z₂.val.1.1.1, (⟨Ht z₂.val.1.1.2 z₂.val.1.2.val,
      domain_invariance hCU hKC hC hfix z₂.val.1.1.2 z₂.val.1.2.val z₂.val.1.2.property⟩ : F.domain)) :=
    congrArg Prod.fst hpair
  -- the second projection coordinates agree
  have hsecond : (Ht z₁.val.1.1.2 z₁.val.1.2.val, Ht z₁.val.1.1.2 z₁.val.2.2)
      = (Ht z₂.val.1.1.2 z₂.val.1.2.val, Ht z₂.val.1.1.2 z₂.val.2.2) :=
    congrArg Prod.snd hpair
  have hpt : z₁.val.1.1 = z₂.val.1.1 := by
    apply Prod.ext
    · exact hp1.trans hp2.symm
    · exact ht1.trans ht2.symm
  have hx : z₁.val.1.2 = z₂.val.1.2 := hx1.trans hx2.symm
  have hy : z₁.val.2.2 = z₂.val.2.2 := by
    have h := congrArg Prod.snd hsecond
    rw [hx, hpt] at h
    exact (Ht z₂.val.1.1.2).injective h
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · exact Prod.ext hpt hx
  · have hm : z₁.val.2.1 = z₂.val.2.1 := by
      have h1' : z₁.val.2.1 = z₁.val.1.2.val := z₁.property.symm
      have h2' : z₂.val.2.1 = z₂.val.1.2.val := z₂.property.symm
      rw [h1', h2', hx]
    exact Prod.ext hm hy


/-- The pulled-back bundle map, as a standalone structure with resolved parameters. -/
def Gbundle {F : FormalRepresentative (E := E) P M Q X}
    (hCU : C ⊆ F.domain) (hKC : K ⊆ C)
    {Ht : unitInterval → M ≃ₜ M} (hcont : Continuous (fun z : unitInterval × M => Ht z.1 z.2))
    (hC : ∀ t, Ht t '' C = C) (hfix : ∀ t x, x ∉ K → Ht t x = x) :
    BundleMapRepresentative
      (FamilyBundle (E := E) (P × unitInterval) M F.domain)
      (tangentMicrobundle (E := E) (M := Q))
      (F.base.comp (Jmap hCU hKC hcont hC hfix)) where
  source := (Lmap hCU hKC hcont hC hfix) ⁻¹' F.map.source
  open_source := F.map.open_source.preimage (Lmap hCU hKC hcont hC hfix).continuous
  section_mem_source := fun b => by
    show (Lmap hCU hKC hcont hC hfix) ((FamilyBundle (E := E) (P × unitInterval) M F.domain).sectionMap b)
      ∈ F.map.source
    rw [Lmap_section]
    exact F.map.section_mem_source ((Jmap hCU hKC hcont hC hfix) b)
  toFun := F.map.toFun ∘ (Lmap hCU hKC hcont hC hfix)
  continuousOn_toFun := by
    exact F.map.continuousOn_toFun.comp
      (Lmap hCU hKC hcont hC hfix).continuous.continuousOn (fun z hz => hz)
  map_section := fun b => by
    show F.map.toFun ((Lmap hCU hKC hcont hC hfix)
      ((FamilyBundle (E := E) (P × unitInterval) M F.domain).sectionMap b))
      = (tangentMicrobundle (E := E) (M := Q)).sectionMap
        ((F.base.comp (Jmap hCU hKC hcont hC hfix)) b)
    rw [Lmap_section]
    exact F.map.map_section ((Jmap hCU hKC hcont hC hfix) b)
  projection_eq := fun z hz => by
    show (tangentMicrobundle (E := E) (M := Q)).projection
      (F.map.toFun ((Lmap hCU hKC hcont hC hfix) z)) = (F.base.comp (Jmap hCU hKC hcont hC hfix))
        ((FamilyBundle (E := E) (P × unitInterval) M F.domain).projection z)
    rw [F.map.projection_eq _ hz, Lmap_projection]
    rfl
  fibre_injective := by
    intro b z₁ hz₁ z₂ hz₂ heq
    obtain ⟨hz₁src, hz₁fib⟩ := hz₁
    obtain ⟨hz₂src, hz₂fib⟩ := hz₂
    have hb₁ : (FamilyBundle (E := E) (P × unitInterval) M F.domain).projection z₁ = b := by
      simpa [Set.mem_preimage, Set.mem_singleton_iff] using hz₁fib
    have hb₂ : (FamilyBundle (E := E) (P × unitInterval) M F.domain).projection z₂ = b := by
      simpa [Set.mem_preimage, Set.mem_singleton_iff] using hz₂fib
    have hL : (Lmap hCU hKC hcont hC hfix) z₁ = (Lmap hCU hKC hcont hC hfix) z₂ := by
      have hxy := F.map.fibre_injective ((Jmap hCU hKC hcont hC hfix) b)
        ⟨hz₁src, by
          show (FamilyBundle (E := E) P M F.domain).projection
            ((Lmap hCU hKC hcont hC hfix) z₁) = (Jmap hCU hKC hcont hC hfix) b
          rw [Lmap_projection, hb₁]⟩
        ⟨hz₂src, by
          show (FamilyBundle (E := E) P M F.domain).projection
            ((Lmap hCU hKC hcont hC hfix) z₂) = (Jmap hCU hKC hcont hC hfix) b
          rw [Lmap_projection, hb₂]⟩ heq
      exact hxy
    exact Lmap_injective_on_fibre hCU hKC hcont hC hfix b hb₁ hb₂ hL

end DS027
