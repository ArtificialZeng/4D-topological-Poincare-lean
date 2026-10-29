import PositiveCompatibilityCompositionCore
import IncomingCP3BasePositiveCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Function Topology
open scoped ContDiff
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (Ambient)

theorem incomingJunctionJunctionPositiveCompatibilityTarget_holds : incomingJunctionJunctionPositiveCompatibilityTarget := by
  intro T v j j'
  by_cases hjj : j=j'
  · subst hjj
    apply positiveCompatOn_of_pointwise id
    intro q q' h
    exact ⟨contDiffAt_id,congrArg Subtype.val (Incoming.injective_jChart T v j h).symm,by simp⟩
  let b := some (Incoming.jLab T v j)
  have hBase := (incomingCP3BasePositiveCompatibilityTarget_holds T v).2.2.2.2
  have hEmb : IsOpenEmbedding (physicalBlockMap T 0 (T.children 0 v).1 b) :=
    Incoming.isOpenEmbedding_nMap0 T v (Sum.inl b)
  have hO₁ := isOpen_physical_overlap (isOpen_jSrc _ _ j)
    (Incoming.isOpenEmbedding_jChart T v j).continuous hEmb
  have hO₂ := isOpen_physical_overlap ((blockFamily (T.sign 0 (T.children 0 v).1)).isOpen_src b)
    hEmb.continuous (Incoming.isOpenEmbedding_jChart T v j')
  apply positiveCompatOn_trans_of_intermediate _ (physicalBlockMap T 0 (T.children 0 v).1 b) _
    hO₁ hO₂ (hBase b j).2 (hBase b j').1
  intro q q' h
  have him : (q : Ambient).1.im<0 := by
    by_contra hn
    have he := Incoming.jj_child T v j j' q q' h (Or.inl (not_lt.mp hn))
    exact Incoming.jSW_disj T v hjj q.2 (by rw [he];exact q'.2)
  obtain ⟨hs,hv⟩ := Incoming.jChart_parent_block T v j q him
  exact ⟨⟨Incoming.jParent T v j q,hs⟩,hv,hv.symm.trans h⟩

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.incomingJunctionJunctionPositiveCompatibilityTarget_holds
