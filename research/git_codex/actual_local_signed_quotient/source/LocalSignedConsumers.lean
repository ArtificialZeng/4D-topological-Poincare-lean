import LocalSignedFinite

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLocalSignedQuotient
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling

theorem expanded_unscaled_raw_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (P : IsolatedDoublePointPacket d S)
    (G : CompatiblePlumbingData d S P) (i : P.representatives)
    (a r : ℝ) (ha : CutRadius G a) (hr : 0<r) (hba : r/2<a) (σ : Bool),
    plumbingTransition (G.jets.left i).change (G.jets.right i).change = KinkyPlumbing.signedSwap σ →
    Nonempty (UnscaledComparison G i a r ha σ hba) :=
  unscaledLocalSignedTarget_holds

theorem expanded_actual_local_signed_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (P : IsolatedDoublePointPacket d S)
    (G : CompatiblePlumbingData d S P) (i : P.representatives)
    (a r : ℝ) (ha : CutRadius G a) (hr : 0<r) (hba : r/2<a) (σ : Bool),
    plumbingTransition (G.jets.left i).change (G.jets.right i).change = KinkyPlumbing.signedSwap σ →
    ∀ (ψ : ℂ ≃ₜ ℂ), ψ 0=0 →
      ψ '' closedBall 0 a = closedBall 0 GlobalSelfPlumbing.portRadius →
      ψ '' closedBall 0 (r/2) = closedBall 0 GlobalSelfPlumbing.normalRadius →
      (∀ z : ℂ, ψ (Complex.conjCLE z) = Complex.conjCLE (ψ z)) →
      Nonempty (LocalSignedComparison G i a r ha σ ψ) :=
  actualLocalSignedTarget_holds

theorem expanded_finite_full_port_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (P : IsolatedDoublePointPacket d S)
    (G : CompatiblePlumbingData d S P) (a r : ℝ) (ha : CutRadius G a)
    (hr : 0<r) (hba : r/2<a) (n : ℕ) (κ : P.representatives ≃ Fin n) (sign : Fin n → Bool),
    (∀ i, plumbingTransition (G.jets.left i).change (G.jets.right i).change =
      KinkyPlumbing.signedSwap (sign (κ i))) →
    ∀ (ψ : ℂ ≃ₜ ℂ) (hψ0 : ψ 0=0)
      (hA : ψ '' closedBall 0 a = closedBall 0 GlobalSelfPlumbing.portRadius)
      (hB : ψ '' closedBall 0 (r/2) = closedBall 0 GlobalSelfPlumbing.normalRadius)
      (hc : ∀ z : ℂ, ψ (Complex.conjCLE z) = Complex.conjCLE (ψ z)),
    ∃ L : LocalPieces G a r ≃ₜ FiniteKinkPlumbing.LocalPatches sign,
      ∀ (i : P.representatives) (side : Bool) (u : sphere (0 : ℂ) a)
        (w : closedBall (0 : ℂ) (r/2)),
        L (localPort G ha (⟨(i,side),(u,w)⟩ : Trace P a r)) =
          FiniteKinkPlumbing.localPorts sign
            ⟨(κ i,side),(sphereTransport ψ a _ hA u,
              setTransport ψ _ _ hB w)⟩ :=
  finiteLocalSignedTarget_holds

end Poincare4D.ActualLocalSignedQuotient
