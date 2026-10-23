import NativeRoundPositionMain
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualInteriorPositionTransport
open ManifoldArcRealization.FiniteFamilyDiskClearing

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H H' M M' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace H M] [ChartedSpace H' M']
  {J : ModelWithCorners ℝ E H} {K : ModelWithCorners ℝ E' H'}
  {HN N : Type*} [TopologicalSpace HN] [TopologicalSpace N] [ChartedSpace HN N]
  {I : ModelWithCorners ℝ ℂ HN}

/-- Preserve the actual source chart; the disk may have changed away from p. -/
def startDataTransportTarget (e : M' → M) (f : N → M) (f' : N → M')
    (δ : ℂ → M) (δ' : ℂ → M') (p : ℂ) : Prop :=
  Injective e → IsLocalDiffeomorph K J ∞ e → ContMDiff I K ∞ f' →
  (∀ x, e (f' x) = f x) → (e ∘ δ') =ᶠ[𝓝 p] δ →
  MDifferentiableAt 𝓘(ℝ, ℂ) K δ' p →
  ∀ d : StartData (I:=I) (J:=J) f δ p,
    ∃ d' : StartData (I:=I) (J:=K) f' δ' p, d'.chart = d.chart

/-- Preserve the boundary clock, full source uniqueness and actual chart. -/
def exitDataTransportTarget (e : M' → M) (f : N → M) (f' : N → M')
    (δ : ℂ → M) (δ' : ℂ → M') (q : ℂ) : Prop :=
  Injective e → IsLocalDiffeomorph K J ∞ e → ContMDiff I K ∞ f' →
  (∀ x, e (f' x) = f x) → (e ∘ δ') =ᶠ[𝓝 q] δ →
  MDifferentiableAt 𝓘(ℝ, ℂ) K δ' q →
  ∀ d : ExitData (I:=I) (J:=J) f δ q,
    ∃ d' : ExitData (I:=I) (J:=K) f' δ' q, d'.chart = d.chart

/-- Actual fixed normal sphere is injective. No new successful Position,
normal form or endpoint input is assumed on the lifted maps. -/
def injectivePositionTransportTarget (e : M' → M) (f : C(N,M)) (f' : C(N,M'))
    (δ : ℂ → M) (δ' : ℂ → M') (F : Set ℂ) (q : ℂ) : Prop :=
  Injective e → IsLocalDiffeomorph K J ∞ e → ContMDiff I K ∞ f' →
  (∀ x, e (f' x) = f x) → Injective f →
  (∀ z ∈ closedBall (0:ℂ) 1, (e ∘ δ') =ᶠ[𝓝 z] δ) →
  (∀ z ∈ closedBall (0:ℂ) 1, z ∉ F → MDifferentiableAt 𝓘(ℝ,ℂ) K δ' z) →
  q ∈ sphere (0:ℂ) 1 → q ∉ F →
  Position (I:=I) (J:=J) f δ F q → Position (I:=I) (J:=K) f' δ' F q

end Poincare4D.ActualInteriorPositionTransport
