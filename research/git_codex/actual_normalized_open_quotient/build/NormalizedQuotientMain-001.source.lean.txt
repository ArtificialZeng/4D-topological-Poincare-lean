import NormalizedRealization

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNormalizedOpenQuotient
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing ActualFinitePlumbingRooms
open OriginalRawGenericWhitneyFilling ActualPrescribedThickeningNextSpec
open ActualPrescribedPlumbingNextSpec ActualSameHNonlinearPlumbing
open ActualPrescribedGlobalCollisionNextSpec ActualPrescribedQuotientNextSpec ActualPrescribedOpenQuotient
open ActualRelativeGermPlumbing ActualRelativeGermFinite
open ActualGlobalSourceNormalization ActualSupportedPlumbingIsotopy ActualGlobalPlumbingPasting

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d:ℂ→X} {S O:Set ℂ} {u:∀z:ℂ,TangentSpace JFour (d z)}

/-- Keep a previously selected exact original quotient, J and source radius.
The global nonlinear normalization K is genuinely produced here. -/
theorem normalized_same_selected_quotient
    (hd:ContMDiff IPlane JFour ∞ d) (hS:IsCompact S)
    (Tn:PrescribedThickening d S O u) (P:IsolatedDoublePointPacket d S)
    {δ ρ:ℝ} (hδ:0<δ) (hρ:0<ρ) (hρr:ρ<Tn.radius)
    (hsource:∀i:P.representatives,sourceClosedBall i.val.val.1 δ⊆interior S∧
      sourceClosedBall i.val.val.2 δ⊆interior S)
    (J:∀i:P.representatives,SameHPairNormalization Tn P i δ ρ)
    (Ω:Set ℂ) (r:ℝ) (hΩ:IsOpen Ω) (hSΩ:S⊆Ω) (hΩT:Ω⊆Tn.omega) (hr:0<r)
    (hkernel:∀p q:OpenParameters Ω r,
      (nonlinearPlumbingSetoid Tn P J Ω r).r p q ↔ Tn.H p.val=Tn.H q.val)
    (hopen:IsOpen (Tn.H '' OpenParameters Ω r))
    (hcontains:d '' S⊆Tn.H '' OpenParameters Ω r)
    (E:NonlinearPlumbingQuotient Tn P J Ω r ≃ₜ (Tn.H '' OpenParameters Ω r))
    (hE:∀p:OpenParameters Ω r,(E (Quotient.mk _ p)).val=Tn.H p.val)
    (hfrontier:∀p q:OpenParameters Ω r,p.val.1∈frontier S→
      (Quotient.mk (nonlinearPlumbingSetoid Tn P J Ω r) p=Quotient.mk _ q ↔ p=q)) :
    normalizedSameJOutput Tn P J Ω r := by
  obtain ⟨a,b,ε,ha,haδ,hb,hbρ,hε,N,Z,hsmall,_hdis,_hHloc,hmarks,hL,hR⟩ :=
    selectedSameJGermGlobalTarget_holds X d hd S hS O u Tn P δ ρ hδ hρ hρr hsource J
  refine ⟨a,b,ε,ha,haδ,hb,hbρ,hε,N,Z,hsmall,hmarks,hL,hR,?_⟩
  exact realization_from_original Tn P J (Z.K 1) Ω r (fun z=>(Z.axis 1 z).1)
    (fun z hz w=>(Z.frontier_fixed 1 z hz w).1)
    hΩ hSΩ hΩT hr hkernel hopen hcontains E hE hfrontier

/-- Both successful original quotient and finite nonlinear source diffeomorphism
are eliminated internally. No new prescribed normal-frame condition is inserted. -/
theorem normalizedPrescribedOpenQuotientTarget_holds :
    normalizedPrescribedOpenQuotientTarget := by
  intro X _ _ _ _ d hd S hS hi O u hu Tn P hcenters
  obtain ⟨δ,ρ,hδ,hρ,hρr,hsource,J,Ω,hΩ,hSΩ,hΩT,r,hr,hrρ,
    _hlocal,hkernel,hopen,hcontains,E,hE,_hinv,_hzero,hfrontier⟩ :=
    sameHPrescribedOpenQuotientTarget_holds X d hd S hS hi O u hu Tn P hcenters
  exact ⟨δ,ρ,hδ,hρ,hρr,hsource,J,Ω,hΩ,hSΩ,hΩT,r,hr,hrρ,
    normalized_same_selected_quotient hd hS Tn P hδ hρ hρr hsource J Ω r
      hΩ hSΩ hΩT hr hkernel hopen hcontains E hE hfrontier⟩

end Poincare4D.ActualNormalizedOpenQuotient
#print axioms Poincare4D.ActualNormalizedOpenQuotient.normalizedPrescribedOpenQuotientTarget_holds
