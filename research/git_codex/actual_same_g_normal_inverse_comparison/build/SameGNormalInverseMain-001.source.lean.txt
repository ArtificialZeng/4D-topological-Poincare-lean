import SameGNormalInverseCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGNormalInverseComparison
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualAnnularNormalJetIsotopy
open ActualSameGAnnularJetRoom ActualContinuousNormalDiskRounding

theorem actualSameGNormalInverseTarget_holds : actualSameGNormalInverseTarget := by
  intro X _ _ _ _ cap g C P G c β a S R U Dov M D
  exact ⟨actual_normal_inverse Dov D,actual_normal_reading Dov D⟩

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}
  (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
  {M : MarkedBoundaryFrame cap c β}
  (D : NormalizedMarkedComparison cap P G c β M)

/-- Exact actual radial reading, in the ORIGINAL source circle parameter.
No winding value or zero obstruction is inferred from normalization. -/
theorem actual_radial_reading (u : Circle) :
    radialRound (normalBlock Dov.coordinates (u:ℂ)) 1=
      (1/‖(D.reading u).val‖) • (D.reading u).val := by
  unfold radialRound
  rw [actual_normal_reading Dov D u]
  simp only [norm_one]

end Poincare4D.ActualSameGNormalInverseComparison
#print axioms Poincare4D.ActualSameGNormalInverseComparison.actualSameGNormalInverseTarget_holds
#print axioms Poincare4D.ActualSameGNormalInverseComparison.actual_radial_reading
