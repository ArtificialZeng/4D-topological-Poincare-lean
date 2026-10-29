import OriginalIncomingOrientationTarget
import LocalFamilyNativeOrientationMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIncomingOrientationAssembly
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualLocalFamilyNativeOrientation

/-- An explicit intermediate reduction only. The final original target stays
exactly the old frozen ONLY T/hT/w target; actual physical data is supplied by
its separately proved whole-family producer, never added as original input. -/
def originalIncomingOrientationFromPhysicalTarget : Prop :=
  (∀ (T : LevelTree) (v : Vertex T 1),PositivePhysicalChanges (fMap T v)) →
    ActualOriginalIncomingOrientation.originalIncomingOrientationTarget

end Poincare4D.ActualOriginalIncomingOrientationAssembly
#print axioms Poincare4D.ActualOriginalIncomingOrientationAssembly.originalIncomingOrientationFromPhysicalTarget
#print axioms Poincare4D.ActualOriginalIncomingOrientation.originalIncomingOrientationTarget
