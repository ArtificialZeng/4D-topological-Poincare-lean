import IncomingChildDeterminantCore
import IncomingCompat

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Metric
open ThreeStageSmoothAtlas

/-- The actual windowed child inverse on its true coordinate source. -/
def childInverseWindowOrientationTarget : Prop :=
  ∀ (nC : ℕ) (m : ℤ) (δ c : ℝ),0 < δ →
    ∀ q : ℂ × ℂ,|2*Real.pi*q.1.re-c| < Real.pi/2 →
      q.1.im < FiniteKinkPorts.outerRadius nC →
      0 < LinearMap.det (fderiv ℝ (childInvJ nC m δ c) (childCoord nC m δ q)).toLinearMap

/-- Both PHYSICAL transition signs for EVERY actual incoming child/junction
intersection, using the same literal maps as Incoming.compat_child. -/
def incomingChildJunctionSignsTarget : Prop :=
  ∀ (T : FiniteBranchingPlumbingTower.LevelTree) (w : FiniteBranchingPlumbingTower.Vertex T 1) (j : Bool)
    (b : Option (FiniteKinkPorts.Label (T.kinkCount 1 w))) (p : blockSrc b) (q : Incoming.jSW T w j),
    CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn T 1 w (blockMap (T.sign 1 w) b p).val =
      Incoming.jChart T w j q →
    0 < LinearMap.det (fderiv ℝ
      (childInvJ (T.kinkCount 1 w) (FiniteCorrectedOuterMark.correction (T.sign 1 w)) (Incoming.seamDelta T w)
        (2*Real.pi*jTau j)) p.val).toLinearMap ∧
    0 < LinearMap.det (fderiv ℝ
      (childCoord (T.kinkCount 1 w) (FiniteCorrectedOuterMark.correction (T.sign 1 w)) (Incoming.seamDelta T w)) q.val).toLinearMap

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.childInverseWindowOrientationTarget
#print axioms Poincare4D.ActualOriginalIncomingOrientation.incomingChildJunctionSignsTarget
