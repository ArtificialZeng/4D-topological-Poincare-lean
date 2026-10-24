import RetainedUnitMain
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The ORIGINAL child-core boundary, not a freely oriented local chart.
Freedman1982 pp385,388. Compute its actual outward-radial / increasing-source
orientation, and identify its literal depth-two seam. This does not give a
smooth structure to the doubled compact Sum or solve generic cap intersections. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalC3TransverseAssembly
open Set Metric Function Topology unitInterval
open ActualThirdCoreTrack GlobalSelfPlumbing
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (blockIn)

/-- The literal boundary source used in the original attachment track. -/
def originalBoundaryCurve (m : ℕ) (negative : Bool) (r : ℝ) : ℂ :=
  (radialSource m negative r : Plane)

/-- Angular speed of the specified source marking, not a sign input. -/
def originalBoundarySpeed (negative : Bool) : ℝ :=
  Real.pi / (BoundaryPeriodicLocal.rightParameter negative -
    BoundaryPeriodicLocal.leftParameter negative)

/-- Determinant in the prescribed ordered real basis (1,i) of the source disk. -/
def sourcePlaneDet (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

def originalBoundaryOrientationTarget : Prop :=
  (∀ (m : ℕ) (negative : Bool) (r : ℝ),
    HasDerivAt (originalBoundaryCurve m negative)
      ((originalBoundarySpeed negative : ℂ) * Complex.I * originalBoundaryCurve m negative r) r ∧
    sourcePlaneDet (originalBoundaryCurve m negative r)
      (deriv (originalBoundaryCurve m negative) r) =
      originalBoundarySpeed negative * (FiniteKinkPorts.outerRadius m)^2 ∧
    0 < sourcePlaneDet (originalBoundaryCurve m negative r)
      (deriv (originalBoundaryCurve m negative) r)) ∧
  (∀ (T : LevelTree) (w : Vertex T 2) (r : ℝ),
    let z := radialSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) r
    thirdCoreTrack T w 0 z =
      blockIn T 2 w (FiniteKinkCore.coreDisk (T.sign 2 w)
        ⟨z, sphere_subset_closedBall z.2⟩))

end Poincare4D.ActualOriginalC3TransverseAssembly
#print Poincare4D.ActualOriginalC3TransverseAssembly.originalBoundaryOrientationTarget
