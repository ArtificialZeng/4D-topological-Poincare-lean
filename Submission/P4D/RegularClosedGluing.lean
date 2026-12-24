import Submission.P4D.Port436
import Submission.P4D.OverlapNeighborhoods
import Submission.P4D.SeparatedTraceGerms

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Topology
open scoped ContinuousMap
open LashofRegularGerms LashofLocalGermRestriction

namespace LashofRegularClosedGluing
variable {P M Q : Type*} [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q] {X Y : Set M}

/-- Original closed-overlap germ equality suffices; no equality on entire
chosen representative domains is assumed. -/
theorem exists_unique_union_germ [NormalSpace M]
    (hX : IsClosed X) (hY : IsClosed Y)
    (f : Germ P M Q X) (g : Germ P M Q Y)
    (hfg : restrict inter_subset_left f = restrict inter_subset_right g) :
    ∃! G : Germ P M Q (X ∪ Y),
      restrict subset_union_left G = f ∧ restrict subset_union_right G = g := by
  obtain ⟨fr,rfl⟩ := exists_representative f
  obtain ⟨gr,rfl⟩ := exists_representative g
  obtain ⟨W,hXYW,hWf,hWg,he⟩ := (germ_eq_iff _ _).mp hfg
  obtain ⟨U,V,hXU,hYV,hUf,hVg,hUV⟩ := LashofOverlapNeighborhoods.exists_pair
    hX hY W.isOpen hXYW fr.domain gr.domain fr.contains gr.contains
  let fu := LashofSpatialPasting.restrictOpen fr.family hUf
  let gv := LashofSpatialPasting.restrictOpen gr.family hVg
  have hjoin : ∀ (p : P) (x : M) (hxU : x ∈ U) (hxV : x ∈ V),
      fu.eval (p,⟨x,hxU⟩) = gv.eval (p,⟨x,hxV⟩) := by
    intro p x hxU hxV
    exact he p ⟨x,hUV ⟨hxU,hxV⟩⟩
  obtain ⟨H,hHU,hHV⟩ := LashofSpatialPasting.exists_glue_union U V fu gv hjoin
  have hcontains : X ∪ Y ⊆ U ⊔ V :=
    union_subset (fun _ hx => Or.inl (hXU hx)) (fun _ hy => Or.inr (hYV hy))
  let G := germ (ofFamily (U ⊔ V) hcontains H)
  have hGX : restrict subset_union_left G = germ fr := by
    apply (germ_eq_iff _ _).mpr
    exact ⟨U,hXU,le_sup_left,hUf,hHU⟩
  have hGY : restrict subset_union_right G = germ gr := by
    apply (germ_eq_iff _ _).mpr
    exact ⟨V,hYV,le_sup_right,hVg,hHV⟩
  refine ⟨G,⟨hGX,hGY⟩,?_⟩
  intro G' hG'
  exact LashofSeparatedTraceGerms.union_germ_ext G' G
    (hG'.1.trans hGX.symm) (hG'.2.trans hGY.symm)

end LashofRegularClosedGluing
#print axioms LashofRegularClosedGluing.exists_unique_union_germ
