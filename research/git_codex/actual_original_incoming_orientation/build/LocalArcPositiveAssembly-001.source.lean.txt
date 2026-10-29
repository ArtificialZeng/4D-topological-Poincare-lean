import OutsideSeamPositiveAssembly
import OldRootCrossPositiveCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Function Topology
open scoped ContDiff
open ThreeStageSmoothAtlas

section
variable (T : FiniteBranchingPlumbingTower.LevelTree) (v : FiniteBranchingPlumbingTower.Vertex T 1)

theorem positive_os_cross_values (i : OSIndex T v) (k : Σ w : ChildOf T v, LCentre T w.1) :
    positiveCompatOn (fun p => osVal T v (osMap T v i p)) (crossChart (lcData k.2)) ∧
    positiveCompatOn (crossChart (lcData k.2)) (fun p => osVal T v (osMap T v i p)) := by
  obtain ⟨w,c⟩ := k
  rcases i with ⟨b,hb⟩ | ⟨w',b⟩ | ws
  · obtain ⟨w,rfl⟩ := w
    have hP := oldRootCrossPositiveCompatibilityTarget_holds T w (lcData c) b
    exact ⟨positiveCompatOn_mono (wSrc_sub T _ b) subset_rfl hP.1,
      positiveCompatOn_mono subset_rfl (wSrc_sub T _ b) hP.2⟩
  · by_cases hww : w'=w
    · subst hww
      exact (oldCP3BasePositiveCompatibilityTarget_holds T w'.1).2.2.1 b (lcData c)
    · constructor
      · apply positiveCompatOn_of_empty
        intro p q h
        exact childcp3_cross_ne (lcData c) (w'.2.trans w.2.symm) (fun e => hww (Subtype.ext e)) _ q h
      · apply positiveCompatOn_of_empty
        intro q p h
        exact childcp3_cross_ne (lcData c) (w'.2.trans w.2.symm) (fun e => hww (Subtype.ext e)) _ q h.symm
  · constructor
    · apply positiveCompatOn_of_empty
      intro p q h
      exact seam_cross_empty (lcData c) (ws.2.trans w.2.symm) p q h
    · apply positiveCompatOn_of_empty
      intro q p h
      exact seam_cross_empty (lcData c) (ws.2.trans w.2.symm) p q h.symm

theorem positive_las_values (i j : LIndex T v) :
    positiveCompatOn (fun p => lasVal T v (lasMap T v i p)) (fun q => lasVal T v (lasMap T v j q)) := by
  rcases i with i | ⟨w,c⟩ <;> rcases j with j | ⟨w',c'⟩
  · exact positive_os_values T v i j
  · exact (positive_os_cross_values T v i ⟨w',c'⟩).1
  · exact (positive_os_cross_values T v j ⟨w,c⟩).2
  · by_cases hww : w=w'
    · subst hww
      apply positiveCompatOn_of_pointwise id
      intro q q' h
      exact ⟨contDiffAt_id,(cross_cross_same (lcData c) (lcData c') q q' h).symm,by simp⟩
    · apply positiveCompatOn_of_empty
      intro q q' h
      exact cross_cross_ne (lcData c) (lcData c') (w.2.trans w'.2.symm) (fun e => hww (Subtype.ext e)) q q' h
end
end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.positive_las_values
