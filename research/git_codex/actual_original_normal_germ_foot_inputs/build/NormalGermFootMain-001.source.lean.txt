import NormalGermFootCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalNormalGermFootInputs
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualAnnularNormalJetIsotopy
open ActualSameGAnnularJetRoom ActualSameGNormalInverseComparison

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {beta : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c beta a}
  {R : MarkedBoundaryRefinement cap g C c beta a S} {U : Set X}

/-- Supply the frozen raw from the real primitive Dov/D and original
whole feet. No successful smooth/nonzero/compact/protected input remains. -/
theorem normalGermFootInputsTarget_holds : normalGermFootInputsTarget := by
  intro X _ _ _ _ cap g C P G c beta a S R U Dov M D
  exact ⟨normalGerm_smooth Dov,
    fun _ hz => normalGerm_ne_zero Dov hz,
    normalGerm_circle Dov D,wholeSourceFeet_compact,
    wholeSourceFeet_interior,wholeSourceFeet_disjoint_circle⟩

end Poincare4D.ActualOriginalNormalGermFootInputs
#print axioms Poincare4D.ActualOriginalNormalGermFootInputs.normalGermFootInputsTarget_holds
