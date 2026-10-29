import OriginalIncomingOrientationAssemblyTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIncomingOrientationAssembly
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualLocalFamilyNativeOrientation

/-- The SAME original native atlas, using actual all-index physical signs.
This helper's input is explicit; only the subsequent original main eliminates
it by applying the real physical-family producer. -/
theorem originalIncomingOrientationFromPhysicalTarget_holds :
    originalIncomingOrientationFromPhysicalTarget := by
  intro hPhysical T _hT w
  let v := (T.children 1 w).1
  let := lChartedSpace (ieFamily T v)
  let := lIsManifold (ieFamily T v)
  exact localFamilyOrientationTarget_holds (ieSet T v) (FIndex T v)
    (fSrc T v) (fMap T v) (ieFamily T v) (hPhysical T v)

end Poincare4D.ActualOriginalIncomingOrientationAssembly
#print axioms Poincare4D.ActualOriginalIncomingOrientationAssembly.originalIncomingOrientationFromPhysicalTarget_holds
