import IncomingPositiveCompatibilityTarget
import OldJunctionParentTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set
open scoped ContDiff
open ThreeStageSmoothAtlas

/-- Positive actual old outside-parent inverse on its true image, needed by unchanged old compatibility. -/
def oldParentSeamInverseOrientationTarget : Prop :=
  ∀ (T : FiniteBranchingPlumbingTower.LevelTree)
    (v : FiniteBranchingPlumbingTower.Vertex T 2),
    ∃ Q : (ℂ × ℂ) → (ℂ × ℂ),
      ContDiffOn ℝ ∞ Q (parentCoord (T.sign 1 (T.children 1 v).1) (T.children 1 v).2 ''
        (seamSrc (seamDelta T v) seamEps ∩ {q | q.1.im<0})) ∧
      (∀ q ∈ seamSrc (seamDelta T v) seamEps ∩ {q | q.1.im<0},
        Q (parentCoord (T.sign 1 (T.children 1 v).1) (T.children 1 v).2 q)=q) ∧
      ∀ q ∈ seamSrc (seamDelta T v) seamEps ∩ {q | q.1.im<0},
        0 < LinearMap.det (fderiv ℝ Q (parentCoord (T.sign 1 (T.children 1 v).1) (T.children 1 v).2 q)).toLinearMap

/-- Both literal unchanged old junction/outside-seam transitions, including true zero-depth overlaps. -/
def oldJunctionSeamPositiveCompatibilityTarget : Prop :=
  ∀ (T : FiniteBranchingPlumbingTower.LevelTree)
    (v : FiniteBranchingPlumbingTower.Vertex T 2) (j : Bool),
    positiveCompatOn (ThreeStageSmoothAtlas.jChart T v j) (ThreeStageSmoothAtlas.seamChart T v) ∧
    positiveCompatOn (ThreeStageSmoothAtlas.seamChart T v) (ThreeStageSmoothAtlas.jChart T v j)

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.oldParentSeamInverseOrientationTarget
#print axioms Poincare4D.ActualOriginalIncomingOrientation.oldJunctionSeamPositiveCompatibilityTarget
