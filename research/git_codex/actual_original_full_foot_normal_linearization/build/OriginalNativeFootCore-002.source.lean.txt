import OriginalNativeFootTarget
import ActualFootLinearizationMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeNormalLinearization
open Set Function Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars

theorem allOriginalNativeLinearizationsTarget_holds : allOriginalNativeLinearizationsTarget := by
  intro X _ _ _ _ cap g S C J D B i
  let A := branchBundle D i (B i)
  exact actualFootLinearizationTarget_holds X A.d A.S A.F A.P.plumbing.normalForm.chart
    A.P.neighborhood A.center A.P.plumbing.radius A.P.plumbing.normalForm.radius A.side
    A.selected.foot A.P.neighborhood_open

end Poincare4D.ActualNativeNormalLinearization
#print axioms Poincare4D.ActualNativeNormalLinearization.allOriginalNativeLinearizationsTarget_holds
