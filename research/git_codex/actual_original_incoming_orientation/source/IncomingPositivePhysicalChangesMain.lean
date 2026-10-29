import SeamPositiveAssembly
import IncomingNewPositiveAssembly

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Function Topology
open ThreeStageSmoothAtlas

theorem positive_ie_values (T : FiniteBranchingPlumbingTower.LevelTree)
    (v : FiniteBranchingPlumbingTower.Vertex T 1) (a b : Incoming.FIndex T v) :
    positiveCompatOn (fun p => Incoming.fVal T v (Incoming.fMap T v a p))
      (fun q => Incoming.fVal T v (Incoming.fMap T v b q)) := by
  rcases a with i | n <;> rcases b with i' | n'
  · exact positive_sa_values T v i i'
  · exact positiveCompatOn_mono subset_rfl (Incoming.nRsrc_sub T v n'.1)
      (positive_old_new_values T v i n'.1).1
  · exact positiveCompatOn_mono (Incoming.nRsrc_sub T v n.1) subset_rfl
      (positive_old_new_values T v i' n.1).2
  · exact positiveCompatOn_mono (Incoming.nRsrc_sub T v n.1) (Incoming.nRsrc_sub T v n'.1)
      (positive_new_values T v n.1 n'.1)

/-- Full exact PHYSICAL producer. Root separately owns its native orientation application. -/
theorem incomingPositivePhysicalChangesTarget_holds : incomingPositivePhysicalChangesTarget := by
  intro T v a b
  change positiveCompatOn (Incoming.fMap T v a) (Incoming.fMap T v b)
  apply positiveCompatOn_of_actual_equations _ _
    (fun p => Incoming.fVal T v (Incoming.fMap T v a p))
    (fun q => Incoming.fVal T v (Incoming.fMap T v b q))
  · intro p q h
    exact congrArg (Incoming.fVal T v) h
  · exact positive_ie_values T v a b

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.incomingPositivePhysicalChangesTarget_holds
