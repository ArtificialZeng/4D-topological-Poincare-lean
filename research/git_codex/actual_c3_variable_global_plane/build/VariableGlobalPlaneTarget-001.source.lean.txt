import VariableGlobalMain
import GlobalPlaneCore
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3VariableGlobalPlane
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly (OriginalExpandedDisk originalDiskGluing originalSourceCollar)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (ICoord JFour)
open ActualC3NativeRadiusReadout (readoutRect)
open ActualC3NegativeNativeReadout (readoutIndex readoutShift)
open ActualC3SupportedRounding (K)
open ActualC3VariableWidth (H)

/-- A genuine compactly supported modification of the SAME original expanded disk.
The entire active open time band is smoothly immersed, including the former
transition zones. Time-band endpoints, original time-zero seam and whole-disk
immersion remain separate obligations. -/
def variableGlobalPlaneTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2)
    (hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 = true),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    ∃ (f : OriginalExpandedDisk T w → ieSet T (T.children 1 w).1)
      (ψ : OpenPartialHomeomorph (ℝ × ℝ) (OriginalExpandedDisk T w))
      (G : I × OriginalExpandedDisk T w → ieSet T (T.children 1 w).1),
      Continuous f ∧
      (∀ z, f (originalDiskGluing T w z) = truncC3Map T w z) ∧
      ψ.source = {x : ℝ × ℝ | 0 < x.1 ∧ x.1 < 1/4 ∧ 0 < x.2 ∧ x.2 < 1/4} ∧
      (∀ x ∈ ψ.source, (ψ x : ℂ) = originalSourceCollar (T.kinkCount 2 w) true x) ∧
      Continuous G ∧ (∀ z, G (0,z) = f z) ∧
      IsCompact (ψ '' K) ∧
      (∀ (s : I) z, z ∉ ψ '' K → G (s,z) = f z) ∧
      (∀ (s : I) (z : OriginalExpandedDisk T w), (‖(z : ℂ)‖ ≤ FiniteKinkPorts.outerRadius (T.kinkCount 2 w) ∨
        (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w) ≤ ‖(z : ℂ)‖) → G (s,z) = f z) ∧
      (∀ (s : I) x, x ∈ readoutRect →
        G (s,ψ x) = (lChartDiffeo (ieFamily T (T.children 1 w).1) (readoutIndex T w hk)).toPartialEquiv
          (H (s,x) + readoutShift T w)) ∧
      (∀ x ∈ readoutRect, 5/64 < x.1 → x.1 < 11/64 →
        ContMDiffAt 𝓘(ℝ,ℝ × ℝ) JFour ∞ (fun y => G (1,ψ y)) x ∧
        MDifferentiableAt 𝓘(ℝ,ℝ × ℝ) JFour (fun y => G (1,ψ y)) x ∧
        Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) JFour (fun y => G (1,ψ y)) x))
 ∧
      (∀ x ∈ readoutRect, 5/64 < x.1 → x.1 < 11/64 →
        ∃ (V : Set ℂ) (j : ℂ → ieSet T (T.children 1 w).1),
          IsOpen V ∧ (ψ x : ℂ) ∈ V ∧
          (∀ z ∈ V, FiniteKinkPorts.outerRadius (T.kinkCount 2 w) < ‖z‖ ∧
            ‖z‖ < (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)) ∧
          (∀ z ∈ V, ContMDiffAt 𝓘(ℝ,ℂ) JFour ∞ j z ∧
            MDifferentiableAt 𝓘(ℝ,ℂ) JFour j z ∧
            Injective (mfderiv 𝓘(ℝ,ℂ) JFour j z)) ∧
          (∀ z : OriginalExpandedDisk T w, (z : ℂ) ∈ V → G (1,z) = j (z : ℂ)))

end Poincare4D.ActualC3VariableGlobalPlane
#print Poincare4D.ActualC3VariableGlobalPlane.variableGlobalPlaneTarget
