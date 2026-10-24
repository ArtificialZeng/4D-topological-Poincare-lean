import TorusCommutator
import TorusCollar

/-!
The original extended third-stage core contains the track of the actual child
attaching circle in its parent. This target concerns that literal track, not a
replacement radial disk and not the bare core in the child block.
Freedman 1982, pp.385 and388: connecting cylinders and the torus dual to C3.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualThirdCoreTrack
open Set Metric Topology unitInterval
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)

/-- The actual original depth-one-to-depth-two core-circle track. -/
def thirdCoreTrack (T : LevelTree) (w : Vertex T 2)
    (t : I) (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius (T.kinkCount 2 w))) :
    BlockUnion T :=
  blockIn T 1 (T.children 1 w).1
    (FiniteKinkRetraction.homotopyFun (T.sign 1 (T.children 1 w).1)
      (t, CoreFramedTubeBridge.explicitAttachMap (T.sign 1 (T.children 1 w).1)
        (fun _ => T.kinkCount 2 w) (T.children 1 w).2 (z, GlobalPlumbingCore.normalZero)))

/-- The intersection phases retain the original positive/negative generator marking. -/
def crossingAngles (negative : Bool) : Circle × Circle :=
  (Circle.exp (ThreeStageMeridian.facePuncture negative).1,
    Circle.exp (ThreeStageMeridian.facePuncture negative).2)

/-- Full source-parameter incidence for the original attachment track and original inner torus.
No native transversality, whole C3 embedding or surgery conclusion is included. -/
def thirdCoreTrackTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2),
    ∃ z₀ : sphere (0 : Plane) (FiniteKinkPorts.outerRadius (T.kinkCount 2 w)),
      ∀ (t : I) (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius (T.kinkCount 2 w)))
        (u : Circle × Circle),
        thirdCoreTrack T w t z =
          TorusNeighborhood.innerTorPoint T (T.children 1 w).1 (T.children 1 w).2 u ↔
        (t : ℝ) = 1 / 8 ∧ z = z₀ ∧
          u = crossingAngles (T.sign 1 (T.children 1 w).1 (T.children 1 w).2)

end Poincare4D.ActualThirdCoreTrack
#print Poincare4D.ActualThirdCoreTrack.thirdCoreTrackTarget
