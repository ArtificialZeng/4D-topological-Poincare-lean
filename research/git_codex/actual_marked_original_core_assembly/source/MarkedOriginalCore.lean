import MarkedOriginalCoreTarget
import OutsideTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualMarkedOriginalCoreAssembly
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualLocalSignedQuotient
open ActualRealizedPlumbingCut ActualPlumbingCollisionClassification DifferentialGeometry.Topology
open WholeWhitneyCollar ActualWhitneyCircle ActualCollarImmersionBridge
open ActualWholeWhitneyBoundarySection CollarFillingInsertion
open ActualWholeFiniteCutComparison ActualOriginalOuterMark ActualFiniteCoreIdentification

/-- The actual original marked finite assembly.  The radial homeomorphism is
produced internally by the two-radius supplier, reflected at the source, and the
outside base is produced internally by the original outside-base supplier; the
only geometric input is the genuine supplied source homeomorphism `h` with its
lower/upper branch and reflected-room laws. -/
theorem markedOriginalCoreTarget_holds : markedOriginalCoreTarget := by
  intro X _ _ _ _ d P G n κ a r ha hr hra h hl hu e he hf sign hsign R
  obtain ⟨ψ, hψ0, hψa, hψb, hψconj, hψinner, hψouter⟩ :=
    Poincare4D.TwoRadiusRadial.exists_original_plumbing_radial_with_boundary r a hr hra
  let χ : ℂ ≃ₜ ℂ := Poincare4D.ActualOriginalOutsideTransport.reflected ψ
  have hχ0 : χ 0 = 0 :=
    Poincare4D.ActualOriginalOutsideTransport.reflected_zero ψ hψ0
  have hA : χ '' closedBall (0:ℂ) a = closedBall 0 GlobalSelfPlumbing.portRadius := by
    have h := Poincare4D.ActualOriginalOutsideTransport.reflected_closedBall ψ a (1/4) hψa
    simpa [χ, GlobalSelfPlumbing.portRadius] using h
  have hB : χ '' closedBall (0:ℂ) (r/2) = closedBall 0 GlobalSelfPlumbing.normalRadius := by
    have h := Poincare4D.ActualOriginalOutsideTransport.reflected_closedBall ψ (r/2) (1/8) hψb
    simpa [χ, GlobalSelfPlumbing.normalRadius] using h
  have hconj : ∀ z, χ (Complex.conjCLE z) = Complex.conjCLE (χ z) := by
    have hψ : ∀ z, ψ (Complex.conjCLE z) = Complex.conjCLE (ψ z) := by
      intro z
      change ψ (star z) = star (ψ z)
      exact hψconj z
    simpa [χ] using Poincare4D.ActualOriginalOutsideTransport.reflected_conj ψ hψ
  have hinner : ∀ z, ‖z‖ ≤ r/2 → χ z = (GlobalSelfPlumbing.normalRadius/(r/2)) • star z := by
    intro z hz
    change ψ (star z) = _
    rw [hψinner (star z) (by simpa using hz)]
  have houter : ∀ z, ‖z‖ = a → χ z = (GlobalSelfPlumbing.portRadius/a) • star z := by
    intro z hz
    have h := Poincare4D.ActualOriginalOutsideTransport.reflected_sphere ψ a (1/4) hψouter z hz
    simpa [χ, GlobalSelfPlumbing.portRadius] using h
  obtain ⟨-, B, hBmap⟩ :=
    Poincare4D.ActualOriginalOutsideBase.actualOutsideBaseTarget_holds
      X d complexLens P G n κ a ha h hf
  let Ci : ∀i:P.representatives,LocalSignedComparison G i a r ha (sign (κ i)) χ :=
    fun i => (actualLocalSignedTarget_holds X d complexLens P G i a r ha hr hra
      (sign (κ i)) (hsign i) χ hχ0 hA hB hconj).some
  let L := finiteLocalComparison Ci
  obtain ⟨O,T,hO,hT,hout⟩ :=
    Poincare4D.ActualOriginalOutsideTransport.outsideTransportTarget_holds
      X d complexLens P G n κ a r ha h B hBmap χ hA hB houter hf
  have hloc : ∀t,L (localPort G ha t)=FiniteKinkPlumbing.localPorts sign (T t) := by
    rintro ⟨⟨i,side⟩,u,w⟩
    rw [hT i side u w]
    exact finiteLocalComparison_port Ci hA hB i side u w
  let C := comparisonOfComponents G a r ha n sign T L O hloc hout R
  have hco := ActualFiniteCoreIdentification.core_outside hr h B hBmap hχ0 hO R C
  have hch := ActualFiniteCoreIdentification.core_hole Ci hr hχ0 hA R C
  have hcore : ActualFiniteCoreIdentification.CoreIdentification G κ a r ha h χ sign R C :=
    ⟨hco,hch,ActualFiniteCoreIdentification.range_of_piece_formulas ha h B hBmap hA _ hco hch⟩
  have hO' : ∀ p, (O p).1.val=(h p.1.val).val ∧ (O p).2.val=χ p.2.val := by
    intro p
    exact ⟨(congrArg Subtype.val (hO p).1).trans (hBmap p.1),(hO p).2⟩
  refine ⟨χ,hA,hB,hχ0,hconj,hinner,houter,O,T,L,hO',hT,C,hcore,?_⟩
  intro θ w
  obtain ⟨hp,hm⟩ := originalOuterMarkTarget_holds X d P G n a r ha h hl hu e he χ hB O hO' θ w
  change realizedMap R C.equiv
    (FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkPorts.outerMark (standardOuter n χ hB θ w)))=_
  rw [←hm]
  exact C.frontier (boundaryParameter e θ w) hp

#print axioms markedOriginalCoreTarget_holds
end Poincare4D.ActualMarkedOriginalCoreAssembly
