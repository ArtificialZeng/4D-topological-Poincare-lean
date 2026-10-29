import IncomingChildInverseCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Metric
open ThreeStageSmoothAtlas

/-- Both exact physical transition signs at every actual incoming child/crossing
intersection. The inverse is the SAME childInvJ(pi/2) used by compat_v_cross. -/
def incomingChildCrossSignsTarget : Prop :=
  ∀ (T : FiniteBranchingPlumbingTower.LevelTree) (v : FiniteBranchingPlumbingTower.Vertex T 1)
    (D : Incoming.HalfCollarData T v)
    (b : Option (FiniteKinkPorts.Label (T.kinkCount 1 v))) (p : blockSrc b)
    (q : crossSrc D.V (Incoming.crossEps D)),
    CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn T 1 v (blockMap (T.sign 1 v) b p).val =
      Incoming.crossChart D q →
    0 < LinearMap.det (fderiv ℝ
      (childInvJ (T.kinkCount 1 v) (FiniteCorrectedOuterMark.correction (T.sign 1 v)) (Incoming.seamDelta T v)
        (Real.pi/2)) p.val).toLinearMap ∧
    0 < LinearMap.det (fderiv ℝ
      (childCoord (T.kinkCount 1 v) (FiniteCorrectedOuterMark.correction (T.sign 1 v)) (Incoming.seamDelta T v)) q.val).toLinearMap

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.incomingChildCrossSignsTarget
