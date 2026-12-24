import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ActiveCleanAxisRebase4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Source-local protection through finite stationary disc moves. The
ambient edit support can touch the bottom guiding sheet, yet its
actual SOURCE branch is left unchanged in a neighborhood of the axis.
Closed source support sets are the correct criterion for this germ
agreement, and exact signed source bookkeeping supplies clean axes. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ δ' : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ} (D : Stage3MixedWhitneyArcs S)
  (V : Stage2BalancedDETData P δ') (L : Set D.κ)

namespace Stage3MixedWhitneyArcs

/-- The actual support of source edits may lie anywhere in the ambient
normal chart, but it misses a neighborhood of each central guide point
in the respective parameter sheet. This gives the exact current raw
core germ on that axis, even for the active bottom guiding sheet. -/
theorem raw_core_germs_of_source_supports
    (CF : ι → Set (Euc 2)) (CG : ι → Set SphereS2)
    (hCF : ∀ i, IsClosed (CF i)) (hCG : ∀ i, IsClosed (CG i))
    (hF : ∀ i (x : ClosedD2), x.1 ∉ CF i → (V.F₁ i).core x = (S.F₁ i).core x)
    (hG : ∀ i (u : SphereS2), u ∉ CG i → (V.G₁ i).core u = (S.G₁ i).core u)
    (hAxisF : ∀ k ∈ L, ∀ t : unitInterval, (D.α k t : Euc 2) ∉ CF (D.pair k).disc)
    (hAxisG : ∀ k ∈ L, ∀ t : unitInterval, D.β k t ∉ CG (D.pair k).sphere) :
    (∀ k ∈ L, ∀ t : unitInterval,
      D.currentRawDiscCore V k =ᶠ[𝓝 (stripLine (D.discY k) t)] D.currentRawDiscCore S k) ∧
    (∀ k ∈ L, ∀ t : unitInterval,
      D.currentRawSphereCore V k =ᶠ[𝓝 (stripLine (D.sphereY k) t)] D.currentRawSphereCore S k) := by
  refine ⟨?_,?_⟩
  · intro k hk t
    let i := (D.pair k).disc
    have hAxis : D.discMap k (stripLine (D.discY k) t) ∈ OpenD2 ∩ (CF i)ᶜ :=
      ⟨D.α_open k t,hAxisF k hk t⟩
    have hO : IsOpen (OpenD2 ∩ (CF i)ᶜ) := Metric.isOpen_ball.inter (hCF i).isOpen_compl
    filter_upwards [(D.discMap k).continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hAxis)] with u hu
    have hu' : D.discMap k u ∈ OpenD2 ∩ (CF i)ᶜ := hu
    let x : ClosedD2 := ⟨D.discMap k u,Metric.ball_subset_closedBall hu'.1⟩
    change discCoreMap4D (V.F₁ i) x.1 = discCoreMap4D (S.F₁ i) x.1
    rw [discCoreMap4D_eq_core,discCoreMap4D_eq_core]
    exact hF i x hu'.2
  · intro k hk t
    let i := (D.pair k).sphere
    have hAxis : D.rawSphereParam k (stripLine (D.sphereY k) t) ∉ CG i := hAxisG k hk t
    filter_upwards [(D.rawSphereParam_continuous k).continuousAt.preimage_mem_nhds
      ((hCG i).isOpen_compl.mem_nhds hAxis)] with u hu
    exact hG i _ hu

/-- Exact source-level control of newly added intrafamily intersections
is sufficient to preserve the central guides' clean-axis property. -/
theorem clean_axes_of_new_bad_source_exclusion
    (BF : ι → Set ClosedD2) (BG : ι → Set SphereS2)
    (hF : ∀ i, V.discIntraPoints i ⊆ S.discIntraPoints i ∪ BF i)
    (hG : ∀ i, V.sphereIntraPoints i ⊆ S.sphereIntraPoints i ∪ BG i)
    (hDiag : ∀ i, (V.diag_dual_pt i).1 = (S.diag_dual_pt i).1)
    (hAxisF : ∀ k ∈ L, ∀ t : unitInterval, D.α k t ∉ BF (D.pair k).disc)
    (hAxisG : ∀ k ∈ L, ∀ t : unitInterval, D.β k t ∉ BG (D.pair k).sphere) :
    (∀ k ∈ L, ∀ t : unitInterval, (D.α k t : Euc 2) ∉ V.discCrossBad (D.pair k).disc) ∧
    (∀ k ∈ L, ∀ t : unitInterval, D.β k t ∉ V.sphereCrossBad (D.pair k).sphere) := by
  constructor
  · intro k hk t h
    rcases h with ⟨x,hx,he⟩|h
    · have heq : x = D.α k t := Subtype.ext he
      subst x
      rcases hF _ hx with h|h
      · exact D.α_avoid k t (Or.inl ⟨D.α k t,h,rfl⟩)
      · exact hAxisF k hk t h
    · exact D.α_avoid k t (Or.inr (by rw [← hDiag]; exact h))
  · intro k hk t h
    rcases h with h|h
    · rcases hG _ h with h|h
      · exact D.β_avoid k t (Or.inl h)
      · exact hAxisG k hk t h
    · exact D.β_avoid k t (Or.inr (by rw [← hDiag]; exact h))

end Stage3MixedWhitneyArcs
#print axioms Stage3MixedWhitneyArcs.raw_core_germs_of_source_supports
#print axioms Stage3MixedWhitneyArcs.clean_axes_of_new_bad_source_exclusion

end Poincare4DModern.Core
