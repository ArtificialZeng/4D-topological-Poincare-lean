import OriginalBoundaryNonlinearTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalBoundaryNonlinearAssembly
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualOriginalCanonicalBoundaryJet
open ActualOriginalBoundaryPlacementAssembly ActualOriginalMarkedBoundaryNonlinearOverlap
open ActualSupportedSourceCoreControl

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Extend the existing normalization by overlap on THAT SAME G'. The entire
old cuts/marked-comparison callback are returned unchanged, with no new factory. -/
theorem normalizedRealizedWithNonlinearOverlap_of_overlap
    (hOverlap : sameGMarkedOverlapTarget)
    (cap g : ℂ → X) {C : Set ℂ}
    {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
    {U : Set X} (hOpen : IsOpen U) (hCore : originalCore cap g disk C ⊆ U)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (hNorm : NormalizedRealizedWithBoundaryJet cap P G U c β) :
    NormalizedRealizedWithNonlinearOverlap cap g C P G U c β a := by
  rcases hNorm with ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare⟩
  refine ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,?_⟩
  intro S R
  exact hOverlap X cap g C P G' (hFH.trans hH.symm) c β a S R U hOpen
    (capCircle_subset_of_core cap g hCore)

/-- Forget ONLY the nonlinear callback, preserving exactly the selected
epsilon/N/Z/G', every old normalization field, cut and actual comparison. -/
theorem normalizedRealizedWithNonlinearOverlap_forget
    (cap g : ℂ → X) {C : Set ℂ}
    {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
    {U : Set X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ} :
    NormalizedRealizedWithNonlinearOverlap cap g C P G U c β a →
      NormalizedRealizedWithBoundaryJet cap P G U c β := by
  rintro ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,_hoverlap⟩
  exact ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare⟩

end Poincare4D.ActualOriginalBoundaryNonlinearAssembly
#print axioms Poincare4D.ActualOriginalBoundaryNonlinearAssembly.normalizedRealizedWithNonlinearOverlap_of_overlap
#print axioms Poincare4D.ActualOriginalBoundaryNonlinearAssembly.normalizedRealizedWithNonlinearOverlap_forget
