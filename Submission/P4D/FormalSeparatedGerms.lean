import Submission.P4D.Port436
import Submission.P4D.FormalDisjointRepresentatives
import Submission.P4D.FormalUnionExt

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofFormalSpatialGerms LashofFormalRebase

namespace LashofFormalSeparatedGerms
variable {E P M Q : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q] [ChartedSpace E M] [ChartedSpace E Q] {X Y : Set M}

/-- The actual formal-germ sheaf property for disjoint closed spatial carriers.
The whole parameter and whole ambient zero-section neighborhood are retained. -/
theorem exists_unique_union_germ [NormalSpace M]
    (hX : IsClosed X) (hY : IsClosed Y) (hXY : Disjoint X Y)
    (f : FormalGerm (E := E) P M Q X) (g : FormalGerm (E := E) P M Q Y) :
    ∃! G : FormalGerm (E := E) P M Q (X ∪ Y),
      restrict subset_union_left G = f ∧ restrict subset_union_right G = g := by
  obtain ⟨fr,rfl⟩ := exists_representative f
  obtain ⟨gr,rfl⟩ := exists_representative g
  obtain ⟨U,V,hU,hV,hXU,hYV,hUV⟩ := normal_separation hX hY hXY
  let N : TopologicalSpace.Opens M := ⟨U ∩ fr.domain,hU.inter fr.domain.isOpen⟩
  let W : TopologicalSpace.Opens M := ⟨V ∩ gr.domain,hV.inter gr.domain.isOpen⟩
  have hXN : X ⊆ N := fun _ hx => ⟨hXU hx,fr.contains hx⟩
  have hYW : Y ⊆ W := fun _ hy => ⟨hYV hy,gr.contains hy⟩
  have hNf : N ≤ fr.domain := fun _ hx => hx.2
  have hWg : W ≤ gr.domain := fun _ hx => hx.2
  have hNW : Disjoint (N : Set M) W := disjoint_left.mpr
    (fun _ hn hw => disjoint_left.mp hUV hn.1 hw.1)
  let fn := fr.base.comp (baseInclusion hNf)
  let gw := gr.base.comp (baseInclusion hWg)
  let F := rebaseRepresentative (tangentMicrobundle (E := E) (M := M))
    (tangentMicrobundle (E := E) (M := Q)) (spatialProjection P fr.domain)
    (spatialProjection P N) (baseInclusion hNf) (fun _ => rfl) fr.base fr.map
  let G := rebaseRepresentative (tangentMicrobundle (E := E) (M := M))
    (tangentMicrobundle (E := E) (M := Q)) (spatialProjection P gr.domain)
    (spatialProjection P W) (baseInclusion hWg) (fun _ => rfl) gr.base gr.map
  obtain ⟨b,H,hHN,hHW⟩ := LashofFormalDisjointRepresentatives.exists_glue_union N W hNW fn gw F G
  have hcontains : X ∪ Y ⊆ N ⊔ W :=
    union_subset (fun _ hx => Or.inl (hXN hx)) (fun _ hy => Or.inr (hYW hy))
  let R : FormalRepresentative (E := E) P M Q (X ∪ Y) := ⟨N ⊔ W,hcontains,b,H⟩
  have hRX : restrict subset_union_left (germ R) = germ fr := by
    apply (germ_eq_iff _ _).mpr
    refine ⟨N,hXN,le_sup_left,hNf,F.source,F.open_source,F.section_mem_source,?_⟩
    intro z hz
    exact ⟨(hHN z hz).1,hz,(hHN z hz).2⟩
  have hRY : restrict subset_union_right (germ R) = germ gr := by
    apply (germ_eq_iff _ _).mpr
    refine ⟨W,hYW,le_sup_right,hWg,G.source,G.open_source,G.section_mem_source,?_⟩
    intro z hz
    exact ⟨(hHW z hz).1,hz,(hHW z hz).2⟩
  refine ⟨germ R,⟨hRX,hRY⟩,?_⟩
  intro R' hR'
  exact union_germ_ext R' (germ R) (hR'.1.trans hRX.symm) (hR'.2.trans hRY.symm)

end LashofFormalSeparatedGerms
#print axioms LashofFormalSeparatedGerms.exists_unique_union_germ
