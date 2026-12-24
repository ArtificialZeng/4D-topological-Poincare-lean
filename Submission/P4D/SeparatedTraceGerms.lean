import Submission.P4D.Port436
import Submission.P4D.RegularFamilyUnion
import Submission.P4D.LocalStandardFaceLifting
import Submission.P4D.RegularDiskBoundaryCompression
import Mathlib.Topology.Separation.Regular

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Topology
open scoped ContinuousMap
open LashofHandleContract (RegularFamily AgreeNear)
open LashofRegularGerms LashofLocalGermRestriction

namespace LashofSeparatedTraceGerms
variable {P M Q : Type*} [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q] {X Y : Set M}

/-- Original germs on a union are determined by the original two restrictions.
Both equalities are uniform in the entire parameter, on actual neighborhoods. -/
theorem union_germ_ext (F G : Germ P M Q (X ∪ Y))
    (hX : restrict subset_union_left F = restrict subset_union_left G)
    (hY : restrict subset_union_right F = restrict subset_union_right G) : F = G := by
  obtain ⟨F,rfl⟩ := exists_representative F
  obtain ⟨G,rfl⟩ := exists_representative G
  obtain ⟨U,hXU,hUF,hUG,hU⟩ := (germ_eq_iff _ _).mp hX
  obtain ⟨V,hYV,hVF,hVG,hV⟩ := (germ_eq_iff _ _).mp hY
  apply (germ_eq_iff F G).mpr
  refine ⟨U ⊔ V, ?_, ?_, ?_, ?_⟩
  · exact union_subset (fun _ hx => Or.inl (hXU hx)) (fun _ hy => Or.inr (hYV hy))
  · intro x hx
    exact hx.elim (fun hx => hUF hx) (fun hx => hVF hx)
  · intro x hx
    exact hx.elim (fun hx => hUG hx) (fun hx => hVG hx)
  · intro p x
    rcases x.property with hx | hx
    · exact hU p ⟨x.val,hx⟩
    · exact hV p ⟨x.val,hx⟩

/-- Actual regular families on disjoint closed spatial components glue on a
constructed common open neighborhood; no gluing datum is assumed. -/
theorem exists_unique_union_germ [NormalSpace M]
    (hX : IsClosed X) (hY : IsClosed Y) (hXY : Disjoint X Y)
    (f : Germ P M Q X) (g : Germ P M Q Y) :
    ∃! G : Germ P M Q (X ∪ Y),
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
  let fn := LashofSpatialPasting.restrictOpen fr.family hNf
  let gw := LashofSpatialPasting.restrictOpen gr.family hWg
  have hjoin : ∀ (p : P) (x : M) (hxN : x ∈ N) (hxW : x ∈ W),
      fn.eval (p,⟨x,hxN⟩) = gw.eval (p,⟨x,hxW⟩) := by
    intro p x hxN hxW
    exact (Set.disjoint_left.mp hUV hxN.1 hxW.1).elim
  obtain ⟨H,hHn,hHw⟩ := LashofSpatialPasting.exists_glue_union N W fn gw hjoin
  have hcontains : X ∪ Y ⊆ N ⊔ W :=
    union_subset (fun _ hx => Or.inl (hXN hx)) (fun _ hy => Or.inr (hYW hy))
  let G := germ (ofFamily (N ⊔ W) hcontains H)
  have hGX : restrict subset_union_left G = germ fr := by
    apply (germ_eq_iff _ _).mpr
    exact ⟨N,hXN,le_sup_left,hNf,hHn⟩
  have hGY : restrict subset_union_right G = germ gr := by
    apply (germ_eq_iff _ _).mpr
    exact ⟨W,hYW,le_sup_right,hWg,hHw⟩
  refine ⟨G,⟨hGX,hGY⟩,?_⟩
  intro G' hG'
  exact union_germ_ext G' G (hG'.1.trans hGX.symm) (hG'.2.trans hGY.symm)

/-- Both original component homotopies paste into one actual whole-trace
homotopy, with the original whole-trace endpoints retained. -/
theorem exists_union_homotopy [NormalSpace M]
    (hX : IsClosed X) (hY : IsClosed Y) (hXY : Disjoint X Y)
    (F0 F1 : Germ P M Q (X ∪ Y))
    (HX : Germ (P × unitInterval) M Q X) (HY : Germ (P × unitInterval) M Q Y)
    (hx0 : reparam HX (LashofRegularDiskBoundary.atTime 0) = restrict subset_union_left F0)
    (hx1 : reparam HX (LashofRegularDiskBoundary.atTime 1) = restrict subset_union_left F1)
    (hy0 : reparam HY (LashofRegularDiskBoundary.atTime 0) = restrict subset_union_right F0)
    (hy1 : reparam HY (LashofRegularDiskBoundary.atTime 1) = restrict subset_union_right F1) :
    ∃ H : Germ (P × unitInterval) M Q (X ∪ Y),
      restrict subset_union_left H = HX ∧ restrict subset_union_right H = HY ∧
      reparam H (LashofRegularDiskBoundary.atTime 0) = F0 ∧
      reparam H (LashofRegularDiskBoundary.atTime 1) = F1 := by
  obtain ⟨H,⟨hHX,hHY⟩,_⟩ := exists_unique_union_germ hX hY hXY HX HY
  refine ⟨H,hHX,hHY,?_,?_⟩
  · apply union_germ_ext
    · rw [LashofLocalStandardFaces.restrict_reparam,hHX,hx0]
    · rw [LashofLocalStandardFaces.restrict_reparam,hHY,hy0]
  · apply union_germ_ext
    · rw [LashofLocalStandardFaces.restrict_reparam,hHX,hx1]
    · rw [LashofLocalStandardFaces.restrict_reparam,hHY,hy1]

end LashofSeparatedTraceGerms
#print axioms LashofSeparatedTraceGerms.union_germ_ext
#print axioms LashofSeparatedTraceGerms.exists_unique_union_germ
#print axioms LashofSeparatedTraceGerms.exists_union_homotopy
