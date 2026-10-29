import LocalArcPositiveAssembly
import OldJunctionSeamPositiveCore
import OldJunctionCrossPositiveCore
import OldJunctionJunctionPositiveCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Function Topology
open scoped ContDiff
open ThreeStageSmoothAtlas

section
variable (T : FiniteBranchingPlumbingTower.LevelTree) (v : FiniteBranchingPlumbingTower.Vertex T 1)

theorem positive_las_junction_values (w : ChildOf T v) (j : Bool) (i : LIndex T v) :
    positiveCompatOn (fun p => lasVal T v (lasMap T v i p)) (jChart T w.1 j) ∧
    positiveCompatOn (jChart T w.1 j) (fun p => lasVal T v (lasMap T v i p)) := by
  obtain ⟨w,rfl⟩ := w
  rcases i with (⟨b,hb⟩ | ⟨⟨w',hw'⟩,b⟩ | ⟨ws,hws⟩) | ⟨⟨w',hw'⟩,c⟩
  · have hP := (oldCP3BasePositiveCompatibilityTarget_holds T w).2.2.2.2 b j
    exact ⟨positiveCompatOn_mono (wSrc_sub T _ b) subset_rfl hP.1,
      positiveCompatOn_mono subset_rfl (wSrc_sub T _ b) hP.2⟩
  · by_cases hww : w'=w
    · subst hww
      exact (oldCP3BasePositiveCompatibilityTarget_holds T w').2.2.2.1 b j
    · constructor
      · apply positiveCompatOn_of_empty
        intro p q h
        exact jChart_ne_child T w j hw' hww _ q h
      · apply positiveCompatOn_of_empty
        intro q p h
        exact jChart_ne_child T w j hw' hww _ q h.symm
  · by_cases hww : ws=w
    · subst hww
      have hP := oldJunctionSeamPositiveCompatibilityTarget_holds T ws j
      exact ⟨hP.2,hP.1⟩
    · constructor
      · apply positiveCompatOn_of_empty
        intro p q h
        exact seam_j_ne T w j hws hww p q h
      · apply positiveCompatOn_of_empty
        intro q p h
        exact seam_j_ne T w j hws hww p q h.symm
  · by_cases hww : w'=w
    · subst hww
      have hP := oldJunctionCrossPositiveCompatibilityTarget_holds T w' (lcData c) j
      exact ⟨hP.2,hP.1⟩
    · constructor
      · apply positiveCompatOn_of_empty
        intro p q h
        exact cross_j_ne T w j (lcData c) hw' hww p q h
      · apply positiveCompatOn_of_empty
        intro q p h
        exact cross_j_ne T w j (lcData c) hw' hww p q h.symm

theorem positive_sa_values (i k : SIndex T v) :
    positiveCompatOn (fun p => saVal T v (saMap T v i p)) (fun q => saVal T v (saMap T v k q)) := by
  rcases i with i | ⟨w,j⟩ <;> rcases k with i' | ⟨w',j'⟩
  · exact positive_las_values T v i i'
  · exact (positive_las_junction_values T v w' j' i).1
  · exact (positive_las_junction_values T v w j i').2
  · exact oldJunctionJunctionPositiveCompatibilityTarget_holds T v w w' j j'
end
end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.positive_sa_values
