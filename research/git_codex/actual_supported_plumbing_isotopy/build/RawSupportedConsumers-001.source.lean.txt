import ActualGSupported
noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualSupportedPlumbingIsotopy
open ActualGlobalPlumbingCompatibility ActualTriangularPlumbingIsotopy
open ManifoldRelativeImmersion ActualImmersionSelfPairs OriginalRawGenericWhitneyFilling
open ActualDoublePointPlumbing

theorem rawSupportedPathConsumer :
  ∀ (C : TriangularChange) (K U : Set Ambient), IsCompact K → IsOpen U →
  (∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ K, triangularPath C t x ∈ U) →
  ∃ V : Set Ambient, IsOpen V ∧ K ⊆ V ∧
  ∃ Φ : ℝ → (Ambient ≃ₘ[ℝ] Ambient),
    ContDiff ℝ ∞ (fun p : ℝ × Ambient => Φ p.1 p.2) ∧
    ContDiff ℝ ∞ (fun p : ℝ × Ambient => (Φ p.1).symm p.2) ∧
    Φ 0 = Diffeomorph.refl 𝓘(ℝ,Ambient) Ambient ∞ ∧
    (∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ V, Φ t (C.Lambda x) = triangularPath C t x) ∧
    (∀ t u, Φ t (u,0) = (u,0) ∧ (Φ t).symm (u,0) = (u,0)) ∧
    ∃ Q : Set Ambient, IsCompact Q ∧ Q ⊆ U ∧ ∀ t,
      EqOn (Φ t) id Qᶜ ∧ EqOn (Φ t).symm id Qᶜ := supportedPathTarget_holds

theorem rawSourceRoomConsumer :
  ∀ (C : TriangularChange) (R : Set Ambient), IsOpen R → (0:Ambient) ∈ R →
    ∃ ε > 0, Nonempty (SourceNormalization C R ε) := sourceRoomTarget_holds

theorem rawActualGSupportedConsumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (P : IsolatedDoublePointPacket d S)
    (G : CompatiblePlumbingData d S P),
  ∃ ε > 0, ∀ i : P.representatives,
    ∃ NL : SourceNormalization (G.jets.left i).change
      (Metric.ball (0:ℂ) G.delta ×ˢ Metric.ball (0:ℂ) G.rho) ε,
    ∃ NR : SourceNormalization (G.jets.right i).change
      (Metric.ball (0:ℂ) G.delta ×ˢ Metric.ball (0:ℂ) G.rho) ε,
    (∀ t ∈ Icc (0:ℝ) 1, ∀ p ∈ NL.V,
      G.H (i.val.val.1 + (NL.Psi t p).1,(NL.Psi t p).2) =
        H0 (P.normal_form i) (triangularPath (G.jets.left i).change t p)) ∧
    (∀ t ∈ Icc (0:ℝ) 1, ∀ p ∈ NR.V,
      G.H (i.val.val.2 + (NR.Psi t p).1,(NR.Psi t p).2) =
        H1 (P.normal_form i) (triangularPath (G.jets.right i).change t p)) ∧
    (∀ p ∈ closedPolydisk ε,
      G.H (i.val.val.1 + (NL.Psi 1 p).1,(NL.Psi 1 p).2) =
        H0 (P.normal_form i) (p.1,reflection (G.jets.left i).change p.2)) ∧
    (∀ p ∈ closedPolydisk ε,
      G.H (i.val.val.2 + (NR.Psi 1 p).1,(NR.Psi 1 p).2) =
        H1 (P.normal_form i) (p.1,reflection (G.jets.right i).change p.2)) := actualGSupportedTarget_holds

end Poincare4D.ActualSupportedPlumbingIsotopy
