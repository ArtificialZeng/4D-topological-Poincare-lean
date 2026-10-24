import ThirdCoreRadialMain
import TwoLiftOpposingNativeCore

/-! Native transverse chart on the ORIGINAL third-core track, with an actual
quotient equality on an open parameter neighbourhood. Freedman1982 pp.385,388.
The global compact extended-core source remains a separate producer obligation. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualThirdCoreTrack
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (ICoord JFour)
open ActualPhaseLiftCompression
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

def e2Prod : E2 ≃L[ℝ] (ℝ × ℝ) :=
  ((WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).trans (LinearEquiv.finTwoArrow ℝ ℝ)).toContinuousLinearEquiv

def nativeCrossing : E2 := e2Prod.symm (1/8,7/36)

/-- The existing marked chart uses additive radius offsets. -/
def markedTrack (negative : Bool) (x : ℝ × ℝ) : ℂ × ℂ :=
  ((1+(trackRadii x).1-7/64) • ((crossingAngles negative).1 : ℂ),
   (1+(trackRadii x).2-3/16) • ((crossingAngles negative).2 : ℂ))

def nativeTrack {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (negative : Bool) (x : E2) : X :=
  c (markedTrack negative (e2Prod x))

def thirdCoreNativeTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let negative := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
    let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
    MDifferentiableAt 𝓘(ℝ,E2) JFour (nativeTrack c negative) nativeCrossing ∧
    NativeSheetTransverse 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E2)
      (originalTorusPatch c (crossingAngles negative).1 (-(crossingAngles negative).2))
      (nativeTrack c negative) 0 nativeCrossing ∧
    ∃ O : Set (ℝ × ℝ), IsOpen O ∧ (1/8,7/36) ∈ O ∧
      ∀ (t : I) (r : ℝ), ((t:ℝ),r) ∈ O →
        fVal T (T.children 1 w).1 (nativeTrack c negative (e2Prod.symm (t,r))) =
          thirdCoreTrack T w t (radialSource (T.kinkCount 2 w) negative r)

end Poincare4D.ActualThirdCoreTrack
#print Poincare4D.ActualThirdCoreTrack.thirdCoreNativeTarget
