import NegativeCornerTarget
import RadiusReadout

/-! Actual negative C3 readout in ONE native chart; no differentiability
at the corner is asserted. Same original producer, not a replacement map. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3NegativeNativeReadout
open Set Metric Topology unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualThirdCoreTrack (radialSource)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas.Incoming (FIndex fSrc fMap)
open ActualC3NativeRadiusReadout (readoutRect)

def negativePhysical (x : ℝ × ℝ) : ℂ × ℂ :=
  let rho := (1-x.1)/8
  let s := 3*Real.pi/2+x.2-1/8
  if x.2≤1/8 then (rho • (Circle.exp s:ℂ),rho • (Circle.exp s:ℂ))
  else (rho • (Circle.exp (3*Real.pi/2):ℂ),
    (rho+(1+x.1)*(x.2-1/8)) • (Circle.exp (3*Real.pi/2):ℂ))

def negativeNativeTarget : Prop :=
  IsOpen readoutRect ∧ ((1/8:ℝ),(1/8:ℝ))∈readoutRect ∧
  ∀ (T : LevelTree) (w : Vertex T 2),
    T.sign 1 (T.children 1 w).1 (T.children 1 w).2=true →
    ∃ (i : FIndex T (T.children 1 w).1) (c : ℂ × ℂ),
      ∀ x∈readoutRect,
        ∃ (h0 : x.1∈I) (h1 : ((⟨x.1,h0⟩:I):ℝ)≤t₁)
          (h : negativePhysical x+c∈fSrc T (T.children 1 w).1 i),
          truncC3Map T w (Sum.inr ⟨(⟨x.1,h0⟩,
            radialSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) x.2),h1⟩)
          = fMap T (T.children 1 w).1 i ⟨negativePhysical x+c,h⟩

end Poincare4D.ActualC3NegativeNativeReadout
#print Poincare4D.ActualC3NegativeNativeReadout.negativeNativeTarget
