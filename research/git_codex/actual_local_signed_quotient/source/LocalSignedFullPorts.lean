import LocalSignedConsumers

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLocalSignedQuotient
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling

/-- Bare actual homeomorphism with all original full-port parameters expanded. -/
theorem expanded_original_full_ports :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (P : IsolatedDoublePointPacket d S)
    (G : CompatiblePlumbingData d S P) (i : P.representatives)
    (a r : ℝ) (ha : CutRadius G a) (hr : 0<r) (hba : r/2<a) (σ : Bool),
    plumbingTransition (G.jets.left i).change (G.jets.right i).change = KinkyPlumbing.signedSwap σ →
    ∀ (ψ : ℂ ≃ₜ ℂ) (hψ0 : ψ 0=0)
      (hA : ψ '' closedBall 0 a = closedBall 0 GlobalSelfPlumbing.portRadius)
      (hB : ψ '' closedBall 0 (r/2) = closedBall 0 GlobalSelfPlumbing.normalRadius)
      (hc : ∀ z : ℂ, ψ (Complex.conjCLE z) = Complex.conjCLE (ψ z)),
    ∃ E : LocalPiece G i a r ≃ₜ GlobalSelfPlumbing.LocalPatch σ,
      ∀ (side : Bool) (u : sphere (0 : ℂ) a) (w : closedBall (0 : ℂ) (r/2)),
        E (Quotient.mk _ (localPortParameter G ha (⟨(i,side),(u,w)⟩ : Trace P a r))) =
          GlobalSelfPlumbing.localPorts σ
            (side,(sphereTransport ψ a _ hA u,setTransport ψ _ _ hB w)) := by
  intro X _ _ _ _ d S P G i a r ha hr hba σ hσ ψ hψ0 hA hB hc
  obtain ⟨C⟩ := actualLocalSignedTarget_holds X d S P G i a r ha hr hba σ hσ ψ hψ0 hA hB hc
  refine ⟨C.equiv,?_⟩
  intro side u w
  have hs : C.sphere u = sphereTransport ψ a _ hA u := by
    apply Subtype.ext
    exact C.sphere_apply u
  have hd : C.disk w = setTransport ψ _ _ hB w := by
    apply Subtype.ext
    exact C.disk_apply w
  cases side
  · rw [C.left_port,hs,hd]
    rfl
  · rw [C.right_port,hs,hd]
    rfl

/-- Original representative signs are reindexed by sign=σ∘κ.symm explicitly. -/
theorem expanded_original_sign_finite_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (P : IsolatedDoublePointPacket d S)
    (G : CompatiblePlumbingData d S P) (a r : ℝ) (ha : CutRadius G a)
    (hr : 0<r) (hba : r/2<a) (n : ℕ) (κ : P.representatives ≃ Fin n) (σ : P.representatives → Bool),
    (∀ i, plumbingTransition (G.jets.left i).change (G.jets.right i).change =
      KinkyPlumbing.signedSwap (σ i)) →
    ∀ (ψ : ℂ ≃ₜ ℂ) (hψ0 : ψ 0=0)
      (hA : ψ '' closedBall 0 a = closedBall 0 GlobalSelfPlumbing.portRadius)
      (hB : ψ '' closedBall 0 (r/2) = closedBall 0 GlobalSelfPlumbing.normalRadius)
      (hc : ∀ z : ℂ, ψ (Complex.conjCLE z) = Complex.conjCLE (ψ z)),
    ∃ L : LocalPieces G a r ≃ₜ FiniteKinkPlumbing.LocalPatches (σ ∘ κ.symm),
      ∀ (i : P.representatives) (side : Bool) (u : sphere (0 : ℂ) a)
        (w : closedBall (0 : ℂ) (r/2)),
        L (localPort G ha (⟨(i,side),(u,w)⟩ : Trace P a r)) =
          FiniteKinkPlumbing.localPorts (σ ∘ κ.symm)
            ⟨(κ i,side),(sphereTransport ψ a _ hA u,setTransport ψ _ _ hB w)⟩ := by
  intro X _ _ _ _ d S P G a r ha hr hba n κ σ hσ ψ hψ0 hA hB hc
  apply finiteLocalSignedTarget_holds X d S P G a r ha hr hba n κ (σ ∘ κ.symm)
    (fun i => ?_) ψ hψ0 hA hB hc
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using hσ i

end Poincare4D.ActualLocalSignedQuotient
