import IncomingChildInverseCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Metric
open scoped ContDiff
open ThreeStageSmoothAtlas

/-- The literal outside-arc child inverse sign on its actual primitive guards. -/
def childInverseArcOrientationTarget : Prop :=
  ∀ (nC : ℕ) (m : ℤ) (δ : ℝ),0 < δ →∀ q : ℂ × ℂ,
    q.1.re ∈ Ioo (1/2:ℝ) 1 → q.1.im < FiniteKinkPorts.outerRadius nC →
    0 < LinearMap.det (fderiv ℝ (childInv nC m δ) (childCoord nC m δ q)).toLinearMap

/-- Both physical signs for EVERY true child/outside-seam intersection. -/
def incomingChildSeamSignsTarget : Prop :=
  ∀ (T : FiniteBranchingPlumbingTower.LevelTree) (v : FiniteBranchingPlumbingTower.Vertex T 1)
    (b : Option (FiniteKinkPorts.Label (T.kinkCount 1 v))) (p : blockSrc b)
    (q : seamSrc (Incoming.seamDelta T v) seamEps),
    CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn T 1 v (blockMap (T.sign 1 v) b p).val =
      Incoming.seamChart T v q →
    0 < LinearMap.det (fderiv ℝ
      (childInv (T.kinkCount 1 v) (FiniteCorrectedOuterMark.correction (T.sign 1 v)) (Incoming.seamDelta T v)) p.val).toLinearMap ∧
    0 < LinearMap.det (fderiv ℝ
      (childCoord (T.kinkCount 1 v) (FiniteCorrectedOuterMark.correction (T.sign 1 v)) (Incoming.seamDelta T v)) q.val).toLinearMap

/-- Actual parent inverse with true image-only smoothness and EVERY physical
root/outside-seam overlap sign. The inverse itself is produced, not assumed. -/
def incomingParentSeamSignsTarget : Prop :=
  ∀ (T : FiniteBranchingPlumbingTower.LevelTree) (v : FiniteBranchingPlumbingTower.Vertex T 1),
    ∃ Q : (ℂ × ℂ) → (ℂ × ℂ),
      ContDiffOn ℝ ∞ Q (parentCoord (T.sign 0 (T.children 0 v).1) (T.children 0 v).2 ''
        (seamSrc (Incoming.seamDelta T v) seamEps ∩ {q | q.1.im < 0})) ∧
      (∀ q ∈ seamSrc (Incoming.seamDelta T v) seamEps ∩ {q | q.1.im < 0},
        Q (parentCoord (T.sign 0 (T.children 0 v).1) (T.children 0 v).2 q) = q) ∧
      (∀ q ∈ seamSrc (Incoming.seamDelta T v) seamEps ∩ {q | q.1.im < 0},
        0 < LinearMap.det (fderiv ℝ Q
          (parentCoord (T.sign 0 (T.children 0 v).1) (T.children 0 v).2 q)).toLinearMap) ∧
      ∀ (b : Option (FiniteKinkPorts.Label (T.kinkCount 0 (T.children 0 v).1))) (p : blockSrc b)
        (q : seamSrc (Incoming.seamDelta T v) seamEps),
        CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn T 0 (T.children 0 v).1
          (blockMap (T.sign 0 (T.children 0 v).1) b p).val = Incoming.seamChart T v q →
        0 < LinearMap.det (fderiv ℝ Q p.val).toLinearMap ∧
        0 < LinearMap.det (fderiv ℝ (parentCoord (T.sign 0 (T.children 0 v).1) (T.children 0 v).2) q.val).toLinearMap

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.childInverseArcOrientationTarget
#print axioms Poincare4D.ActualOriginalIncomingOrientation.incomingChildSeamSignsTarget
#print axioms Poincare4D.ActualOriginalIncomingOrientation.incomingParentSeamSignsTarget
