import PhysicalFamilyAssemblyTools
import IncomingCP3BasePositiveCore
import IncomingRootCrossPositiveCore
import IncomingJunctionSeamPositiveCore
import IncomingJunctionCrossPositiveCore
import IncomingJunctionJunctionPositiveCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Function Topology
open scoped ContDiff
open ThreeStageSmoothAtlas
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)

section
variable (T : FiniteBranchingPlumbingTower.LevelTree) (v : FiniteBranchingPlumbingTower.Vertex T 1)

theorem positive_new_values (n n' : Incoming.NIdx T v) :
    positiveCompatOn (Incoming.nMap0 T v n) (Incoming.nMap0 T v n') := by
  have hB := incomingCP3BasePositiveCompatibilityTarget_holds T v
  rcases n with b | _ | c | j <;> rcases n' with b' | _ | c' | j'
  · exact positive_physical_block_maps T 0 (T.children 0 v).1 b b'
  · exact (hB.1 b).1
  · exact (incomingRootCrossPositiveCompatibilityTarget_holds T v (Incoming.lcData c') b).1
  · exact (hB.2.2.2.2 b j').1
  · exact (hB.1 b').2
  · exact positiveCompatOn_identity_of_injective (Incoming.seamChart T v) (Incoming.injective_seamChart T v)
  · apply positiveCompatOn_of_empty
    intro q q' h
    exact Incoming.seam_cross_empty (Incoming.lcData c') rfl q q' h
  · exact (incomingJunctionSeamPositiveCompatibilityTarget_holds T v j').2
  · exact (incomingRootCrossPositiveCompatibilityTarget_holds T v (Incoming.lcData c) b').2
  · apply positiveCompatOn_of_empty
    intro q q' h
    exact Incoming.seam_cross_empty (Incoming.lcData c) rfl q' q h.symm
  · apply positiveCompatOn_of_pointwise id
    intro q q' h
    exact ⟨contDiffAt_id,(Incoming.cross_cross_same (Incoming.lcData c) (Incoming.lcData c') q q' h).symm,by simp⟩
  · exact (incomingJunctionCrossPositiveCompatibilityTarget_holds T v (Incoming.lcData c) j').2
  · exact (hB.2.2.2.2 b' j).2
  · exact (incomingJunctionSeamPositiveCompatibilityTarget_holds T v j).1
  · exact (incomingJunctionCrossPositiveCompatibilityTarget_holds T v (Incoming.lcData c') j).1
  · exact incomingJunctionJunctionPositiveCompatibilityTarget_holds T v j j'

theorem positive_old_new_values (i : SIndex T v) (n : Incoming.NIdx T v) :
    positiveCompatOn (fun p => saVal T v (saMap T v i p)) (Incoming.nMap0 T v n) ∧
    positiveCompatOn (Incoming.nMap0 T v n) (fun p => saVal T v (saMap T v i p)) := by
  have hempty : (∀ p, Incoming.OldKind T v (saVal T v (saMap T v i p))) →
      positiveCompatOn (fun p => saVal T v (saMap T v i p)) (Incoming.nMap0 T v n) ∧
      positiveCompatOn (Incoming.nMap0 T v n) (fun p => saVal T v (saMap T v i p)) := by
    intro ho
    constructor
    · apply positiveCompatOn_of_empty
      intro p q h
      exact Incoming.old_new_ne T v (ho p) (h ▸ Incoming.nMap0_newKind T v n q)
    · apply positiveCompatOn_of_empty
      intro q p h
      exact Incoming.old_new_ne T v (ho p) (h ▸ Incoming.nMap0_newKind T v n q)
  rcases i with ((⟨b,hb⟩ | ⟨⟨u,hu⟩,b⟩ | ws) | ⟨w',c⟩) | ⟨wj,jj⟩
  · have hB := incomingCP3BasePositiveCompatibilityTarget_holds T v
    rcases n with b' | _ | c | j
    · constructor
      · apply positiveCompatOn_of_empty
        intro p q h
        exact Incoming.child_ne_parent T v rfl _ _ (blockMap _ b' q).2 h
      · apply positiveCompatOn_of_empty
        intro q p h
        exact Incoming.child_ne_parent T v rfl _ _ (blockMap _ b' q).2 h.symm
    · exact ⟨positiveCompatOn_mono (wSrc_sub T v b) subset_rfl (hB.2.1 b).1,
        positiveCompatOn_mono subset_rfl (wSrc_sub T v b) (hB.2.1 b).2⟩
    · have hp := hB.2.2.1 b (Incoming.lcData c)
      exact ⟨positiveCompatOn_mono (wSrc_sub T v b) subset_rfl hp.1,
        positiveCompatOn_mono subset_rfl (wSrc_sub T v b) hp.2⟩
    · have hp := hB.2.2.2.1 b j
      exact ⟨positiveCompatOn_mono (wSrc_sub T v b) subset_rfl hp.1,
        positiveCompatOn_mono subset_rfl (wSrc_sub T v b) hp.2⟩
  · exact hempty fun p => Or.inl ⟨u,hu,_,rfl⟩
  · exact hempty fun p => Incoming.oldKind_seam ws p
  · exact hempty fun p => Incoming.oldKind_crossD w'.2 _ p
  · exact hempty fun p => Incoming.oldKind_junction wj jj p
end
end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.positive_new_values
#print axioms Poincare4D.ActualOriginalIncomingOrientation.positive_old_new_values
