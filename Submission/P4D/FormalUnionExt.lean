import Submission.P4D.Port436
import Submission.P4D.FormalTotalOpen

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofFormalSpatialGerms LashofFormalTotalOpen

namespace LashofFormalSeparatedGerms
variable {E P M Q : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q] [ChartedSpace E M] [ChartedSpace E Q] {X Y : Set M}

/-- Uniform agreement near both carriers implies uniform agreement near their
actual union, including a genuine open neighborhood of the whole zero section. -/
theorem union_germ_ext (F G : FormalGerm (E := E) P M Q (X ∪ Y))
    (hX : restrict subset_union_left F = restrict subset_union_left G)
    (hY : restrict subset_union_right F = restrict subset_union_right G) : F = G := by
  obtain ⟨F,rfl⟩ := exists_representative F
  obtain ⟨G,rfl⟩ := exists_representative G
  obtain ⟨U,hXU,hUF,hUG,S,hS,hs,he⟩ := (germ_eq_iff _ _).mp hX
  obtain ⟨V,hYV,hVF,hVG,T,hT,ht,hv⟩ := (germ_eq_iff _ _).mp hY
  let W := U ⊔ V
  have hWF : W ≤ F.domain := sup_le hUF hVF
  have hWG : W ≤ G.domain := sup_le hUG hVG
  let jU := totalInclusion (E := E) (P := P) (show U ≤ W from le_sup_left)
  let jV := totalInclusion (E := E) (P := P) (show V ≤ W from le_sup_right)
  apply (germ_eq_iff F G).mpr
  refine ⟨W,union_subset (fun _ hx => Or.inl (hXU hx))
    (fun _ hx => Or.inr (hYV hx)),hWF,hWG,jU '' S ∪ jV '' T,
    ((totalInclusion_open le_sup_left).isOpenMap _ hS).union
      ((totalInclusion_open le_sup_right).isOpenMap _ hT),?_,?_⟩
  · intro b
    rcases b.2.property with hb | hb
    · apply Or.inl
      refine ⟨(FamilyBundle (E := E) P M U).sectionMap (b.1,⟨b.2.val,hb⟩),hs _,?_⟩
      exact totalInclusion_section le_sup_left _
    · apply Or.inr
      refine ⟨(FamilyBundle (E := E) P M V).sectionMap (b.1,⟨b.2.val,hb⟩),ht _,?_⟩
      exact totalInclusion_section le_sup_right _
  · intro z hz
    rcases hz with ⟨u,hu,rfl⟩ | ⟨v,hv',rfl⟩
    · have H := he u hu
      simp only [jU,totalInclusion_comp]
      convert H using 1 <;> rfl
    · have H := hv v hv'
      simp only [jV,totalInclusion_comp]
      convert H using 1 <;> rfl

end LashofFormalSeparatedGerms
#print axioms LashofFormalSeparatedGerms.union_germ_ext
