import ThirdCoreTrackMain
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Exact radial source coordinates of the ORIGINAL C3 attachment track.
Freedman 1982 pp.385,388; this is the local computation needed before transporting
transversality to the marked native manifold. It is not that transport itself. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualThirdCoreTrack
open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)

def radialLongitudinal (negative : Bool) (r : ℝ) : ℝ :=
  (if negative then 3 * Real.pi / 2 else 0) + r - 1 / 8

def radialLocalTime (negative : Bool) (r : ℝ) : ℝ :=
  (radialLongitudinal negative r - BoundaryPeriodicLocal.leftParameter negative) /
    (BoundaryPeriodicLocal.rightParameter negative - BoundaryPeriodicLocal.leftParameter negative)

def radialSource (m : ℕ) (negative : Bool) (r : ℝ) :
    sphere (0 : Plane) (FiniteKinkPorts.outerRadius m) :=
  (FiniteOuterCoordinates.circleCoordinate m).symm
    ((radialLocalTime negative r / 2 : ℝ) : loopCircle)

def trackRadii (x : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - x.1) / 8, (1 + x.1) * x.2 - x.1 / 4)

/-- Actual quotient equality for every original parameter in the local source
interval, together with full rank of its computed radial derivative.
No differentiability/transversality of the native quotient map is assumed. -/
def thirdCoreRadialTarget : Prop :=
  (∀ (T : LevelTree) (w : Vertex T 2) (t : I) (r : ℝ),
    1 / 8 < r → r < 1 / 4 →
    ∃ p : GlobalSelfPlumbing.LocalPatch (T.sign 1 (T.children 1 w).1 (T.children 1 w).2),
      thirdCoreTrack T w t
          (radialSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) r) =
        blockIn T 1 (T.children 1 w).1
          (FiniteKinkPlumbing.localInclusion (T.sign 1 (T.children 1 w).1) (T.children 1 w).2 p) ∧
      KinkyPlumbing.closedRealization (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)
          (by norm_num : normalRadius ≤ portRadius) p =
        ((trackRadii (t,r)).1 • ((crossingAngles (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)).1 : ℂ),
         (trackRadii (t,r)).2 • ((crossingAngles (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)).2 : ℂ))) ∧
  (∀ x : ℝ × ℝ, -1 < x.1 → Function.Bijective (fderiv ℝ trackRadii x))

end Poincare4D.ActualThirdCoreTrack
#print Poincare4D.ActualThirdCoreTrack.thirdCoreRadialTarget
