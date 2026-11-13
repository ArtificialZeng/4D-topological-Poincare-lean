import BetaSphereUniform
import BetaSphereBridge
import BetaRecognitionAdapter
import LayerPasting
import CompactLayers

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.BetaLocalization

/-- The layers need only be locally finite in the open space, not at infinity. -/
structure LayerCover (Y : Type) [MetricSpace Y] where
  band : ℕ → Set Y
  wall : ℕ → Set Y
  closed : ∀ n, IsClosed (band n)
  compact : ∀ n, IsCompact (band n)
  cover : ⋃ n, band n = univ
  locallyFinite : LocallyFinite band
  overlap : ∀ i j, i ≠ j → band i ∩ band j ⊆ wall i

/-- Geometric capping and control, not an approximation oracle. -/
structure CappedLayer {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (q : C(X,Y)) (B W : Set Y) (A : Set X) where
  F : Set DiagramSphere
  L : Set DiagramSphere
  source : ↥(q ⁻¹' B) ≃ₜ ↥F
  target : ↥B ≃ₜ ↥L
  f : C(DiagramSphere,DiagramSphere)
  surjective : Function.Surjective f
  saturated : f ⁻¹' L = F
  commute : ∀ x : ↥(q ⁻¹' B), (target (B.restrictPreimage q x) : DiagramSphere) = f (source x)
  C : Set DiagramSphere
  closed : IsClosed C
  regular : Disjoint C (SingularValues f)
  caps : Lᶜ ⊆ C
  protects : ∀ x : ↥(q ⁻¹' B), (x : X) ∈ A ∨ q x ∈ W → f (source x) ∈ C
  finite_large : ∀ δ : ℝ, 0 < δ → (LargeFiberValues f δ).Finite
  nowhere_dense : IsNowhereDense (SingularValues f)

/-- General B10 analytic localization: no regular tail or finite active core. -/
def betaLocalizationTarget : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y]
    (q : C(X,Y)) (A : Set X), IsProperMap q → Function.Surjective q →
    ∀ (G : LayerCover Y), (∀ n, CappedLayer q (G.band n) (G.wall n) A) →
      CollarEndpoint.RelativeMajorantApproximation q A
end Poincare4D.BetaLocalization
