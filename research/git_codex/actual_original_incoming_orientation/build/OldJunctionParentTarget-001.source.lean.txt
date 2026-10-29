import IncomingJunctionParentCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set
open scoped ContDiff
open ThreeStageSmoothAtlas

/-- The true full real determinant sign on the unchanged old depth-one-to-two junction parent half.
The source is the SAME stored jSW, and the map is the literal ThreeStageSmoothAtlas.jParent. -/
def oldJunctionParentOrientationTarget : Prop :=
  ∀ (T : FiniteBranchingPlumbingTower.LevelTree)
    (v : FiniteBranchingPlumbingTower.Vertex T 2) (j : Bool) (q : ℂ × ℂ),
    q ∈ ThreeStageSmoothAtlas.jSW T v j ∩ {q | q.1.im < 0} →
    0 < LinearMap.det (fderiv ℝ (ThreeStageSmoothAtlas.jParent T v j) q).toLinearMap

/-- The actual image-only smooth junction inverse, with positive derivative at every
true parent-half image. No global smoothness or successful orientation is assumed. -/
def oldJunctionParentInverseOrientationTarget : Prop :=
  ∀ (T : FiniteBranchingPlumbingTower.LevelTree)
    (v : FiniteBranchingPlumbingTower.Vertex T 2) (j : Bool),
    ∃ Q : (ℂ × ℂ) → (ℂ × ℂ),
      ContDiffOn ℝ ∞ Q (ThreeStageSmoothAtlas.jParent T v j ''
        (ThreeStageSmoothAtlas.jSW T v j ∩ {q | q.1.im < 0})) ∧
      (∀ q ∈ ThreeStageSmoothAtlas.jSW T v j ∩ {q | q.1.im < 0}, Q (ThreeStageSmoothAtlas.jParent T v j q) = q) ∧
      ∀ q ∈ ThreeStageSmoothAtlas.jSW T v j ∩ {q | q.1.im < 0},
        0 < LinearMap.det (fderiv ℝ Q (ThreeStageSmoothAtlas.jParent T v j q)).toLinearMap

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.oldJunctionParentOrientationTarget
#print axioms Poincare4D.ActualOriginalIncomingOrientation.oldJunctionParentInverseOrientationTarget
