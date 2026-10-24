import RoundingContainmentMain
import CreaseRankTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3RoundingNative
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (ICoord JFour)
open ActualC3NativeRadiusReadout (readoutRect)
open ActualC3NegativeNativeReadout (readoutIndex readoutShift)
open ActualC3SmoothCrease (creaseMap smoothCrease)
open ActualThirdCoreTrack (radialSource)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)

/-- A genuine local native immersion replacing the ORIGINAL negative track,
with the same parameterization at every point outside the narrow strip. -/
def roundedNativeTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2)
    (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true)
    (eps : ℝ), 0 < eps →
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∃ g : (ℝ × ℝ) → ieSet T (T.children 1 w).1,
      (∀ x, g x = (lChartDiffeo (ieFamily T (T.children 1 w).1) (readoutIndex T w hk)).toPartialEquiv
        (creaseMap (smoothCrease eps) x + readoutShift T w)) ∧
      (∀ x ∈ readoutRect, ∃ h : creaseMap (smoothCrease eps) x + readoutShift T w ∈
          fSrc T (T.children 1 w).1 (readoutIndex T w hk),
        g x = fMap T (T.children 1 w).1 (readoutIndex T w hk) ⟨_,h⟩) ∧
      (∀ x ∈ readoutRect, eps ≤ |x.2-1/8| →
        ∃ (h0 : x.1 ∈ I) (h1 : ((⟨x.1,h0⟩:I):ℝ) ≤ t₁),
        g x = truncC3Map T w (Sum.inr ⟨(⟨x.1,h0⟩,
          radialSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) x.2),h1⟩)) ∧
      (∀ x ∈ readoutRect, ContMDiffAt 𝓘(ℝ,ℝ × ℝ) JFour ∞ g x ∧
        MDifferentiableAt 𝓘(ℝ,ℝ × ℝ) JFour g x ∧
        Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) JFour g x))

end Poincare4D.ActualC3RoundingNative
#print Poincare4D.ActualC3RoundingNative.roundedNativeTarget
