import OutsideTransport
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalOutsideTransport
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation
open OriginalRawGenericWhitneyFilling ActualLocalSignedQuotient

theorem outsideTransport_expanded :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (P : IsolatedDoublePointPacket d S)
    (G : CompatiblePlumbingData d S P)
    (n : ℕ) (κ : P.representatives ≃ Fin n)
    (a r : ℝ) (ha : CutRadius G a)
    (h : S ≃ₜ closedBall (0:ℂ) (FiniteKinkPorts.outerRadius n))
    (B : OutsideBase G a ≃ₜ FiniteKinkPorts.Base n)
    (hBmap : ∀ z, (B z).val = (h z.val).val)
    (χ : ℂ ≃ₜ ℂ)
    (hA : χ '' closedBall (0:ℂ) a = closedBall 0 GlobalSelfPlumbing.portRadius)
    (hB : χ '' closedBall (0:ℂ) (r/2) = closedBall 0 GlobalSelfPlumbing.normalRadius),
    (∀ u : ℂ, ‖u‖ = a → χ u = (GlobalSelfPlumbing.portRadius/a) • star u) →
    (∀ (i : P.representatives) (side : Bool) (u : ℂ) (hu : ‖u‖ ≤ a),
      (h ⟨center (i,side) + u, interior_subset (source_interior_radius G ha (i,side)
        (by simpa [dist_eq_norm] using hu))⟩).val =
        FiniteKinkPorts.center (κ i,side) + (GlobalSelfPlumbing.portRadius/a) • star u) →
    ∃ (O : Outside G a r ≃ₜ FiniteKinkPorts.Outside n)
      (T : Trace P a r ≃ₜ FiniteKinkPorts.Trace n),
      (∀ p, (O p).1 = B p.1 ∧ (O p).2.val = χ p.2.val) ∧
      (∀ (i : P.representatives) (side : Bool) (u : sphere (0:ℂ) a)
        (w : closedBall (0:ℂ) (r/2)),
        T ⟨(i,side),(u,w)⟩ = ⟨(κ i,side),
          (sphereTransport χ a _ hA u,setTransport χ _ _ hB w)⟩) ∧
      (∀ t : Trace P a r, O (outsidePort G ha t) = FiniteKinkPorts.outsidePort (T t)) := outsideTransportTarget_holds

#print axioms outsideTransport_expanded
end Poincare4D.ActualOriginalOutsideTransport
