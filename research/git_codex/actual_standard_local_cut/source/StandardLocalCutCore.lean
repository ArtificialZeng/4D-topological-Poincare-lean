import StandardLocalCutTarget
import StrictCutCore
import TwoRadiusFinal
import LocalSignedMain

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualStandardLocalCut
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualPlumbingCollisionClassification
open ActualRealizedPlumbingCut ActualLocalSignedQuotient DifferentialGeometry.Topology

/-- No radial or successful-cut producer is assumed: both are actually built,
and every original local quotient uses the SAME radial map and source radius. -/
theorem standardLocalCutTarget_holds : standardLocalCutTarget := by
  classical
  intro X _ _ _ _ d S hS P G σ hσ a ha rmax hrmax
  obtain ⟨r,hr,hrr,hhalf,_,_,_,_,_,hreal⟩ :=
    ActualCutRadiusStrictBridge.strictCutAtRadiusTarget_holds X d S hS P G a ha rmax hrmax
  obtain ⟨ψ,h0,hA,hB,hc,hlinear⟩ :=
    TwoRadiusRadial.exists_original_plumbing_radial r a hr hhalf
  have hconj : ∀ z : ℂ, ψ (Complex.conjCLE z)=Complex.conjCLE (ψ z) := by
    intro z
    exact hc z
  have hC : ∀ i : P.representatives, Nonempty (LocalSignedComparison G i a r ha (σ i) ψ) := by
    intro i
    exact actualLocalSignedTarget_holds X d S P G i a r ha hr hhalf (σ i)
      (hσ i) ψ h0 hA hB hconj
  obtain ⟨R⟩ := hreal
  exact ⟨r,hr,hrr,hhalf,R,ψ,h0,hA,hB,hconj,hlinear,
    ⟨fun i => Classical.choice (hC i)⟩⟩

#print axioms standardLocalCutTarget_holds
end Poincare4D.ActualStandardLocalCut
