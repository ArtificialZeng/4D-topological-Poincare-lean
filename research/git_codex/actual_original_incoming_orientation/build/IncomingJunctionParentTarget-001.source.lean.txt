import IncomingSeamSignsTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set
open scoped ContDiff
open ThreeStageSmoothAtlas

/-- The true full real determinant sign on the original incoming junction parent half.
The source is the SAME stored jSW, and the map is the literal Incoming.jParent. -/
def incomingJunctionParentOrientationTarget : Prop :=
  ∀ (T : FiniteBranchingPlumbingTower.LevelTree)
    (v : FiniteBranchingPlumbingTower.Vertex T 1) (j : Bool) (q : ℂ × ℂ),
    q ∈ Incoming.jSW T v j ∩ {q | q.1.im < 0} →
    0 < LinearMap.det (fderiv ℝ (Incoming.jParent T v j) q).toLinearMap

/-- The actual image-only smooth junction inverse, with positive derivative at every
true parent-half image. No global smoothness or successful orientation is assumed. -/
def incomingJunctionParentInverseOrientationTarget : Prop :=
  ∀ (T : FiniteBranchingPlumbingTower.LevelTree)
    (v : FiniteBranchingPlumbingTower.Vertex T 1) (j : Bool),
    ∃ Q : (ℂ × ℂ) → (ℂ × ℂ),
      ContDiffOn ℝ ∞ Q (Incoming.jParent T v j ''
        (Incoming.jSW T v j ∩ {q | q.1.im < 0})) ∧
      (∀ q ∈ Incoming.jSW T v j ∩ {q | q.1.im < 0}, Q (Incoming.jParent T v j q) = q) ∧
      ∀ q ∈ Incoming.jSW T v j ∩ {q | q.1.im < 0},
        0 < LinearMap.det (fderiv ℝ Q (Incoming.jParent T v j q)).toLinearMap

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.incomingJunctionParentOrientationTarget
#print axioms Poincare4D.ActualOriginalIncomingOrientation.incomingJunctionParentInverseOrientationTarget
