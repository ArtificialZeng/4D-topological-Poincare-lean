import VariableIncidenceCore
import RoundingTorusAvoidanceMain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3VariableIncidence
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly (OriginalExpandedDisk originalDiskGluing originalSourceCollar originalHit)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (ICoord JFour)
open ActualC3NativeRadiusReadout (readoutRect)
open ActualC3NegativeNativeReadout (readoutIndex readoutShift)
open ActualC3SupportedRounding (K)
open ActualC3VariableWidth (H)
open ActualPhaseLiftCompression ActualThirdCoreTrack

/-- Exact original-disk incidence target; the only Core input is discharged by
root's proved geometric rounding-torus avoidance, not retained as a premise. -/
theorem variableIncidenceTarget_holds : variableIncidenceTarget :=
  variableIncidence_of_avoidance ActualC3RoundingTorusAvoidance.roundingTorusAvoidanceTarget_holds

/-- Literal full raw consumer, including all original global-homotopy clauses. -/
theorem variableIncidence_raw :
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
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
        Injective (mfderiv 𝓘(ℝ,ℝ × ℝ) JFour (fun y => G (1,ψ y)) x)) ∧
      (∀ s : I, OriginalSingleTorusIncidence
        (ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2)
        (crossingAngles true).1 (-(crossingAngles true).2)
        (fun z => G (s,z)) (originalDiskGluing T w (originalHit T w))) ∧
      (∀ s : I, (fun z => G (s,z)) =ᶠ[𝓝 (originalDiskGluing T w (originalHit T w))] f)
 := variableIncidenceTarget_holds

end Poincare4D.ActualC3VariableIncidence
#print axioms Poincare4D.ActualC3VariableIncidence.variableIncidenceTarget_holds
#print axioms Poincare4D.ActualC3VariableIncidence.variableIncidence_raw
