import InteriorPositionMain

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
theorem actual_start_data_transport (e : M' → M) (f : N → M) (f' : N → M')
    (δ : ℂ → M) (δ' : ℂ → M') (p : ℂ) :
  Injective e → IsLocalDiffeomorph K J ∞ e → ContMDiff I K ∞ f' →
  (∀ x, e (f' x) = f x) → (e ∘ δ') =ᶠ[𝓝 p] δ →
  MDifferentiableAt 𝓘(ℝ, ℂ) K δ' p →
  ∀ d : StartData (I:=I) (J:=J) f δ p,
    ∃ d' : StartData (I:=I) (J:=K) f' δ' p, d'.chart = d.chart :=
  startDataTransportTarget_holds e f f' δ δ' p

/-- Preserve the boundary clock, full source uniqueness and actual chart. -/
theorem actual_exit_data_transport (e : M' → M) (f : N → M) (f' : N → M')
    (δ : ℂ → M) (δ' : ℂ → M') (q : ℂ) :
  Injective e → IsLocalDiffeomorph K J ∞ e → ContMDiff I K ∞ f' →
  (∀ x, e (f' x) = f x) → (e ∘ δ') =ᶠ[𝓝 q] δ →
  MDifferentiableAt 𝓘(ℝ, ℂ) K δ' q →
  ∀ d : ExitData (I:=I) (J:=J) f δ q,
    ∃ d' : ExitData (I:=I) (J:=K) f' δ' q, d'.chart = d.chart :=
  exitDataTransportTarget_holds e f f' δ δ' q

/-- Actual fixed normal sphere is injective. No new successful Position,
normal form or endpoint input is assumed on the lifted maps. -/
theorem actual_injective_position_transport (e : M' → M) (f : C(N,M)) (f' : C(N,M'))
    (δ : ℂ → M) (δ' : ℂ → M') (F : Set ℂ) (q : ℂ) :
  Injective e → IsLocalDiffeomorph K J ∞ e → ContMDiff I K ∞ f' →
  (∀ x, e (f' x) = f x) → Injective f →
  (∀ z ∈ closedBall (0:ℂ) 1, (e ∘ δ') =ᶠ[𝓝 z] δ) →
  (∀ z ∈ closedBall (0:ℂ) 1, z ∉ F → MDifferentiableAt 𝓘(ℝ,ℂ) K δ' z) →
  q ∈ sphere (0:ℂ) 1 → q ∉ F →
  Position (I:=I) (J:=J) f δ F q → Position (I:=I) (J:=K) f' δ' F q :=
  injectivePositionTransportTarget_holds e f f' δ δ' F q

end Poincare4D.ActualInteriorPositionTransport
