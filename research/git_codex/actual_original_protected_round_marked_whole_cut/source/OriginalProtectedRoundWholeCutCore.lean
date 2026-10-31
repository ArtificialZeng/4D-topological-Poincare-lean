import OriginalProtectedRoundWholeCutTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalProtectedRoundMarkedWholeCut
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualOriginalCanonicalBoundaryJet
open ActualOriginalFiniteSourceFootNormalization ActualUnitCapWholeOuterMark
open ActualSameGAnnularJetRoom ActualOriginalMarkedBoundaryNonlinearOverlap
open ActualOriginalProtectedMarkedWholeCut ActualSameGProtectedAmbientCollar
open ActualProtectedMarkedWholeCut ActualProtectedRoundMarkedWholeCut ActualSameGMarkedRadialGauge
open ActualRealizedPlumbingCut ActualPlumbingCutPresentation

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Keep the entire old per-caller callback as DATA and use it as the actual
ParentSupply. The SAME B/J/Dov and original n/kappa/sign are never reselected. -/
theorem normalizedRealizedWithProtectedRoundMarkedWholeCut_of_round
    (hRound : protectedRoundMarkedWholeCutTarget)
    (cap g : ℂ → X) {C : Set ℂ}
    {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
    {U : Set X} (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (hNorm : NormalizedRealizedWithProtectedMarkedWholeCut cap g C P G U c β a) :
    NormalizedRealizedWithProtectedRoundMarkedWholeCut cap g C P G U c β a := by
  rcases hNorm with ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,hprotected,hwhole⟩
  refine ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,?_,hwhole⟩
  intro S R
  obtain ⟨Dov,hJ,B,hParent⟩ := hprotected S R
  refine ⟨Dov,hJ,B,?_⟩
  let : Fintype P.representatives := P.representatives_finite.fintype
  let n := Fintype.card P.representatives
  let κ : P.representatives ≃ Fin n := Fintype.equivFin P.representatives
  let sign : Fin n → Bool := fun k =>
    decide (ActualTriangularPlumbingIsotopy.normalDet (G.jets.left (κ.symm k)).change < 0)
  obtain ⟨W,hNew⟩ := hRound X cap g C P G' c β a S R U Dov B n κ sign hParent
  exact ⟨hParent,W,hNew⟩

theorem normalizedRealizedWithProtectedRoundMarkedWholeCut_forget
    (cap g : ℂ → X) {C : Set ℂ}
    {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
    {U : Set X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ} :
    NormalizedRealizedWithProtectedRoundMarkedWholeCut cap g C P G U c β a →
      NormalizedRealizedWithProtectedMarkedWholeCut cap g C P G U c β a := by
  rintro ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,htransport,hwhole⟩
  refine ⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,
    hleft,hright,hswap,hfront,hcuts,hcompare,?_,hwhole⟩
  intro S R
  obtain ⟨Dov,hJ,B,hParent,W,hNew⟩ := htransport S R
  exact ⟨Dov,hJ,B,hParent⟩

end Poincare4D.ActualOriginalProtectedRoundMarkedWholeCut
#print axioms Poincare4D.ActualOriginalProtectedRoundMarkedWholeCut.normalizedRealizedWithProtectedRoundMarkedWholeCut_of_round
#print axioms Poincare4D.ActualOriginalProtectedRoundMarkedWholeCut.normalizedRealizedWithProtectedRoundMarkedWholeCut_forget
