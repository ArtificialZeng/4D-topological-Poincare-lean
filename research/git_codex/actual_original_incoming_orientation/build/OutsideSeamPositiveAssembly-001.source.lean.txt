import PhysicalFamilyAssemblyTools
import OldCP3BasePositiveCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Function Topology
open scoped ContDiff
open ThreeStageSmoothAtlas
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)

theorem positive_os_values (T : FiniteBranchingPlumbingTower.LevelTree)
    (v : FiniteBranchingPlumbingTower.Vertex T 1) (i j : OSIndex T v) :
    positiveCompatOn (fun p => osVal T v (osMap T v i p)) (fun q => osVal T v (osMap T v j q)) := by
  rcases i with ⟨b,hb⟩ | ⟨w,b⟩ | w <;> rcases j with ⟨b',hb'⟩ | ⟨w',b'⟩ | w'
  · exact positiveCompatOn_mono (wSrc_sub T v b) (wSrc_sub T v b') (positive_physical_block_maps T 1 v b b')
  · apply positiveCompatOn_of_empty
    intro p q h
    exact child_ne_parent T w'.1 w'.2 _ _ (blockMap _ _ _).2 h.symm
  · have hP := (oldCP3BasePositiveCompatibilityTarget_holds T w'.1).1
    rw [w'.2] at hP
    exact positiveCompatOn_mono (wSrc_sub T v b) subset_rfl (hP b).1
  · apply positiveCompatOn_of_empty
    intro q p h
    exact child_ne_parent T w.1 w.2 _ _ (blockMap _ _ _).2 h
  · by_cases hww : w=w'
    · subst hww
      exact positive_physical_block_maps T 2 w.1 b b'
    · apply positiveCompatOn_of_empty
      intro p q h
      exact child_ne_child T (fun e => hww (Subtype.ext e)) _ _ h
  · by_cases hww : w=w'
    · subst hww
      exact ((oldCP3BasePositiveCompatibilityTarget_holds T w.1).2.1 b).1
    · apply positiveCompatOn_of_empty
      intro p q h
      exact hww (Subtype.ext (child_seam_same T (w.2.trans w'.2.symm) _ q h))
  · have hP := (oldCP3BasePositiveCompatibilityTarget_holds T w.1).1
    rw [w.2] at hP
    exact positiveCompatOn_mono subset_rfl (wSrc_sub T v b') (hP b').2
  · by_cases hww : w'=w
    · subst hww
      exact ((oldCP3BasePositiveCompatibilityTarget_holds T w'.1).2.1 b').2
    · apply positiveCompatOn_of_empty
      intro q p h
      exact hww (Subtype.ext (child_seam_same T (w'.2.trans w.2.symm) _ q h.symm))
  · by_cases hww : w=w'
    · subst hww
      exact positiveCompatOn_identity_of_injective (seamChart T w.1) (injective_seamChart T w.1)
    · apply positiveCompatOn_of_empty
      intro q q' h
      exact hww (Subtype.ext (seam_seam_same T (w.2.trans w'.2.symm) q q' h))

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.positive_os_values
