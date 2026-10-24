import C3NegPieceCover
import CornerFormula
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualLocalTrackBranchReadout
open Set Metric Function Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualThirdCoreTrack (thirdCoreTrack radialSource crossingAngles)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open GlobalSelfPlumbing (normalRadius portRadius)
open FiniteKinkPorts (Label center)
open ManifoldRelativeImmersion (IPlane ICoord JFour)

/-- The ORIGINAL local-track branch, before the actual port chart. -/
def branchPhysical (negative right : Bool) (x : ℝ × ℝ) : ℂ × ℂ :=
  if right then
    (((1-x.1)/8) • ((crossingAngles negative).1:ℂ),
     ((1-x.1)/8+(1+x.1)*(x.2-1/8)) • ((crossingAngles negative).2:ℂ))
  else if negative then ActualC3NegativePieceCover.negLeft x
  else
    (((1-x.1)/8+(1+x.1)*(1/8-x.2)) • ((crossingAngles false).1:ℂ),
     ((1-x.1)/8) • ((crossingAngles false).2:ℂ))

def branchSide (right : Bool) (r : ℝ) : Prop :=
  if right then 1/8≤r else r≤1/8

def branchCoord (T : LevelTree) (w : Vertex T 2) (right : Bool) (x : ℝ × ℝ) : ℂ × ℂ :=
  portMap (T.sign 1 (T.children 1 w).1) ((T.children 1 w).2,right)
    (branchPhysical (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) right x) +
      (center (((T.children 1 w).2,right):Label (T.kinkCount 1 (T.children 1 w).1)),0)

/-- All signs, all strictly positive times below one, whole local arc, both
closed sides at the original corner. No chart-membership or readout input. -/
def localBranchReadoutTarget : Prop :=
  (∀ s b:Bool, ContDiff ℝ ∞ (branchPhysical s b)) ∧
  ∀ (T:LevelTree) (w:Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    ∃ i:Bool→FIndex T (T.children 1 w).1,
      ∀ (b:Bool) (t:I) (r:ℝ), 0<(t:ℝ) → (t:ℝ)<1 →
        0<r → r<1/4 → branchSide b r →
        ∃ h:branchCoord T w b ((t:ℝ),r)∈fSrc T (T.children 1 w).1 (i b),
          fVal T (T.children 1 w).1
            (fMap T (T.children 1 w).1 (i b) ⟨branchCoord T w b ((t:ℝ),r),h⟩)=
              thirdCoreTrack T w t (radialSource (T.kinkCount 2 w)
                (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) r)
end Poincare4D.ActualLocalTrackBranchReadout
#print axioms Poincare4D.ActualLocalTrackBranchReadout.localBranchReadoutTarget
