import StandardLocalCutCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualStandardLocalCut
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualPlumbingCollisionClassification
open ActualRealizedPlumbingCut ActualLocalSignedQuotient DifferentialGeometry.Topology

/-- Full literal raw quantifiers and output: no target alias hides an input. -/
theorem raw_standard_local_cut_consumer :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (hS : IsCompact S)
    (P : IsolatedDoublePointPacket d S) (G : CompatiblePlumbingData d S P)
    (σ : P.representatives → Bool),
    (∀ i, plumbingTransition (G.jets.left i).change (G.jets.right i).change =
      KinkyPlumbing.signedSwap (σ i)) →
    ∀ (a : ℝ) (ha : CutRadius G a) (rmax : ℝ), 0<rmax →
    ∃ r : ℝ, 0<r ∧ r<min rmax G.rho ∧ r/2<a ∧
      ∃ (_R : RealizedCut G a r ha) (ψ : ℂ ≃ₜ ℂ),
        ψ 0=0 ∧
        ψ '' closedBall 0 a = closedBall 0 GlobalSelfPlumbing.portRadius ∧
        ψ '' closedBall 0 (r/2) = closedBall 0 GlobalSelfPlumbing.normalRadius ∧
        (∀ z : ℂ, ψ (Complex.conjCLE z)=Complex.conjCLE (ψ z)) ∧
        (∀ z : ℂ, ‖z‖≤r/2 → ψ z=((1/8:ℝ)/(r/2)) • z) ∧
        Nonempty (∀ i : P.representatives, LocalSignedComparison G i a r ha (σ i) ψ) := standardLocalCutTarget_holds

/-- BOTH whole sphere times normal closed-disk ports, using the very same
realized cut, radius, radial map and original local quotient comparisons. -/
theorem same_realized_cut_full_local_ports :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (hS : IsCompact S)
    (P : IsolatedDoublePointPacket d S) (G : CompatiblePlumbingData d S P)
    (σ : P.representatives → Bool),
    (∀ i, plumbingTransition (G.jets.left i).change (G.jets.right i).change =
      KinkyPlumbing.signedSwap (σ i)) →
    ∀ (a : ℝ) (ha : CutRadius G a) (rmax : ℝ), 0<rmax →
    ∃ r : ℝ, 0<r ∧ r<min rmax G.rho ∧ r/2<a ∧
      ∃ (_R : RealizedCut G a r ha) (ψ : ℂ ≃ₜ ℂ)
        (C : ∀ i : P.representatives, LocalSignedComparison G i a r ha (σ i) ψ),
        ψ 0=0 ∧
        ψ '' closedBall 0 a = closedBall 0 GlobalSelfPlumbing.portRadius ∧
        ψ '' closedBall 0 (r/2) = closedBall 0 GlobalSelfPlumbing.normalRadius ∧
        (∀ z : ℂ, ψ (Complex.conjCLE z)=Complex.conjCLE (ψ z)) ∧
        (∀ z : ℂ, ‖z‖≤r/2 → ψ z=((1/8:ℝ)/(r/2)) • z) ∧
        (∀ (i : P.representatives) (side : Bool)
          (u : sphere (0 : ℂ) a) (w : closedBall (0 : ℂ) (r/2)),
          (C i).equiv (Quotient.mk _
            (localPortParameter G ha (⟨(i,side),(u,w)⟩ : Trace P a r))) =
          GlobalSelfPlumbing.localPorts (σ i) (side,((C i).sphere u,(C i).disk w))) := by
  intro X _ _ _ _ d S hS P G σ hσ a ha rmax hrmax
  obtain ⟨r,hr,hrr,hhalf,R,ψ,h0,hA,hB,hc,hlin,⟨C⟩⟩ :=
    standardLocalCutTarget_holds X d S hS P G σ hσ a ha rmax hrmax
  refine ⟨r,hr,hrr,hhalf,R,ψ,C,h0,hA,hB,hc,hlin,?_⟩
  intro i side u w
  cases side
  · exact (C i).left_port u w
  · exact (C i).right_port u w

#print axioms raw_standard_local_cut_consumer
#print axioms same_realized_cut_full_local_ports
end Poincare4D.ActualStandardLocalCut
