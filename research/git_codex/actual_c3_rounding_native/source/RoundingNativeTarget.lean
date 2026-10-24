import NegativeNativeMain

/-! Actual port-complement criterion for the new negative C3 smoothing.
Both ORIGINAL patch coordinates nonzero and below normalRadius: no hidden off-spine premise. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3RoundingNative
open Set Metric Topology
open GlobalSelfPlumbing (normalRadius)
open FiniteKinkPorts (center Label)
open FiniteBranchingPlumbingTower (LevelTree Vertex)

def leftPortOffSpineTarget : Prop :=
  ∀ (T : LevelTree) (v : Vertex T 1) (k : Fin (T.kinkCount 1 v)) (p : ℂ × ℂ),
    p.1 ≠ 0 → p.2 ≠ 0 → ‖p.1‖ < normalRadius → ‖p.2‖ < normalRadius →
    p + (center ((k,false) : Label (T.kinkCount 1 v)),0) ∈
      ThreeStageSmoothAtlas.wSrc T v (some (k,false))

end Poincare4D.ActualC3RoundingNative
#print Poincare4D.ActualC3RoundingNative.leftPortOffSpineTarget
