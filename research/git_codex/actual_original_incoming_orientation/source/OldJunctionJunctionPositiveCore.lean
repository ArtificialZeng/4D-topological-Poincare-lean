import PositiveCompatibilityCompositionCore
import OldCP3BasePositiveCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Function Topology
open scoped ContDiff
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (Ambient)

theorem oldJunctionJunctionPositiveCompatibilityTarget_holds : oldJunctionJunctionPositiveCompatibilityTarget := by
  intro T v w w' j j'
  obtain ⟨w,rfl⟩ := w
  obtain ⟨w',hw'⟩ := w'
  by_cases he : w=w' ∧ j=j'
  · obtain ⟨rfl,rfl⟩ := he
    apply positiveCompatOn_of_pointwise id
    intro q q' h
    exact ⟨contDiffAt_id,congrArg Subtype.val (injective_jChart T w j h).symm,by simp⟩
  let b := some (jLab T w j)
  have hLeft := (oldCP3BasePositiveCompatibilityTarget_holds T w).2.2.2.2
  have hRight := (oldCP3BasePositiveCompatibilityTarget_holds T w').2.2.2.2
  rw [hw'] at hRight
  have hEmb : IsOpenEmbedding (physicalBlockMap T 1 (T.children 1 w).1 b) :=
    isOpenEmbedding_gMap T (T.children 1 w).1 b
  have hO₁ := isOpen_physical_overlap (isOpen_jSrc _ _ j) (isOpenEmbedding_jChart T w j).continuous hEmb
  have hO₂ := isOpen_physical_overlap ((blockFamily (T.sign 1 (T.children 1 w).1)).isOpen_src b)
    hEmb.continuous (isOpenEmbedding_jChart T w' j')
  apply positiveCompatOn_trans_of_intermediate _ (physicalBlockMap T 1 (T.children 1 w).1 b) _
    hO₁ hO₂ (hLeft b j).2 (hRight b j').1
  intro q q' h
  have him : (q : Ambient).1.im<0 := by
    by_contra hn
    have hq := not_lt.mp hn
    by_cases hww : w'=w
    · subst hww
      have hjj : j≠j' := fun e => he ⟨rfl,e⟩
      have hqq := jj_child T w' j j' q q' h (Or.inl hq)
      exact jSW_disj T w' hjj q.2 (by rw [hqq];exact q'.2)
    · rw [jChart_child T w j q hq] at h
      exact jChart_ne_child T w' j' hw'.symm (fun e => hww e.symm) _ q' h
  obtain ⟨hs,hv⟩ := jChart_parent_block T w j q him
  exact ⟨⟨jParent T w j q,hs⟩,hv,hv.symm.trans h⟩

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.oldJunctionJunctionPositiveCompatibilityTarget_holds
