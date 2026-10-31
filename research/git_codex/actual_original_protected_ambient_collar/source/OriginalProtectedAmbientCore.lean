import OriginalProtectedAmbientTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalProtectedAmbientCollar
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualOriginalCanonicalBoundaryJet
open ActualOriginalFiniteSourceFootNormalization ActualUnitCapWholeOuterMark
open ActualSameGAnnularJetRoom ActualOriginalMarkedBoundaryNonlinearOverlap
open ActualOriginalAnnularMarkedCollar ActualSameGProtectedAmbientCollar

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Keep the exact old normalization witnesses and exact old annular family
on its selected Dov, and append the protected ambient extension on THAT Dov. -/
theorem normalizedRealizedWithProtectedAmbientCollar_of_protected
    (hProtected : protectedAmbientCollarTarget)
    (cap g : ℂ → X) {C : Set ℂ}
    {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
    {U : Set X} (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (hNorm : NormalizedRealizedWithAnnularMarkedCollar cap g C P G U c β a) :
    NormalizedRealizedWithProtectedAmbientCollar cap g C P G U c β a := by
  rcases hNorm with ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,hannular,hwhole⟩
  refine ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,?_,hwhole⟩
  intro S R
  obtain ⟨Dov,hJ⟩ := hannular S R
  exact ⟨Dov,hJ,hProtected X cap g C P G' (hFH.trans hH.symm) c β a S R U Dov⟩

/-- Drop only the newly appended protected extension. The original annular
Nonempty witness and the SAME Dov are returned without reconstruction. -/
theorem normalizedRealizedWithProtectedAmbientCollar_forget
    (cap g : ℂ → X) {C : Set ℂ}
    {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
    {U : Set X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ} :
    NormalizedRealizedWithProtectedAmbientCollar cap g C P G U c β a →
      NormalizedRealizedWithAnnularMarkedCollar cap g C P G U c β a := by
  rintro ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,hprotected,hwhole⟩
  refine ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,?_,hwhole⟩
  intro S R
  obtain ⟨Dov,hJ,_⟩ := hprotected S R
  exact ⟨Dov,hJ⟩

end Poincare4D.ActualOriginalProtectedAmbientCollar
#print axioms Poincare4D.ActualOriginalProtectedAmbientCollar.normalizedRealizedWithProtectedAmbientCollar_of_protected
#print axioms Poincare4D.ActualOriginalProtectedAmbientCollar.normalizedRealizedWithProtectedAmbientCollar_forget
