import OriginalProtectedMarkedWholeCutTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalProtectedMarkedWholeCut
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualOriginalCanonicalBoundaryJet
open ActualOriginalFiniteSourceFootNormalization ActualUnitCapWholeOuterMark
open ActualSameGAnnularJetRoom ActualOriginalMarkedBoundaryNonlinearOverlap
open ActualOriginalProtectedAmbientCollar ActualSameGProtectedAmbientCollar
open ActualProtectedMarkedWholeCut ActualRealizedPlumbingCut ActualPlumbingCutPresentation

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The factory consumes the unchanged hwhole with its ORIGINAL enumeration
and sign; it is applied to the SAME chosen B, Dov and old annular witness. -/
theorem normalizedRealizedWithProtectedMarkedWholeCut_of_factory
    (hFactory : protectedMarkedWholeCutFactoryTarget)
    (cap g : ℂ → X) {C : Set ℂ}
    {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
    {U : Set X} (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (hNorm : NormalizedRealizedWithProtectedAmbientCollar cap g C P G U c β a) :
    NormalizedRealizedWithProtectedMarkedWholeCut cap g C P G U c β a := by
  rcases hNorm with ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,hprotected,hwhole⟩
  refine ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,?_,hwhole⟩
  intro S R
  obtain ⟨Dov,hJ,⟨B⟩⟩ := hprotected S R
  refine ⟨Dov,hJ,B,?_⟩
  let : Fintype P.representatives := P.representatives_finite.fintype
  let n := Fintype.card P.representatives
  let κ : P.representatives ≃ Fin n := Fintype.equivFin P.representatives
  let sign : Fin n → Bool := fun k =>
    decide (ActualTriangularPlumbingIsotopy.normalDet (G.jets.left (κ.symm k)).change < 0)
  exact hFactory X cap g C P G' c β a S R U Dov B n κ sign hwhole

/-- Forget only the added whole-cut transport: retain the same selected B
as the old Nonempty witness, without selecting a new protected extension. -/
theorem normalizedRealizedWithProtectedMarkedWholeCut_forget
    (cap g : ℂ → X) {C : Set ℂ}
    {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
    {U : Set X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ} :
    NormalizedRealizedWithProtectedMarkedWholeCut cap g C P G U c β a →
      NormalizedRealizedWithProtectedAmbientCollar cap g C P G U c β a := by
  rintro ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,htransport,hwhole⟩
  refine ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,?_,hwhole⟩
  intro S R
  obtain ⟨Dov,hJ,B,_⟩ := htransport S R
  exact ⟨Dov,hJ,⟨B⟩⟩

end Poincare4D.ActualOriginalProtectedMarkedWholeCut
#print axioms Poincare4D.ActualOriginalProtectedMarkedWholeCut.normalizedRealizedWithProtectedMarkedWholeCut_of_factory
#print axioms Poincare4D.ActualOriginalProtectedMarkedWholeCut.normalizedRealizedWithProtectedMarkedWholeCut_forget
