-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade05F_ScheduledBirthTwists.lean (sha256 98683de47df76cd2d88ca8a75e94b8e9ed44666078ed3e24e0db526f509d3d49), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_05F_TwistConnect

/-!
Realization of scheduled collar twists in an unchanged height window
of an edited field. This is the actual application of module 03 to the
transferred strip equations, not an additional twist existence axiom.
-/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer.Close6
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

theorem w2_swarm_scheduled_twist_in_preserved_strip_5d
    {M ι κ : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    {F g r : M → ℝ}
    {hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F}
    (hg : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g) (hr : Continuous r)
    {X Y : SmoothVectorField 5 M}
    {l c u : ℝ} {hreg : ∀ x, F x = c → ¬ IsCriticalPt 5 F x}
    (S : W2SwarmStripProduct5D F hF X l c u hreg)
    (hband : ∀ x, l < F x → F x < u → 0 < X.lieDeriv F x)
    {F_min F_max lo hi δ_s : ℝ}
    (hlo : l ≤ lo - δ_s) (hhi : hi + δ_s ≤ u)
    (hF_bounds : ∀ x : M, F_min ≤ g x ∧ g x ≤ F_max)
    (hF_lo : F_min ≤ lo) (hlo_hi : lo < hi) (hhi_F : hi ≤ F_max) (hδs : 0 < δ_s)
    (hagree : ∀ x, F x ∈ Set.Ioo (lo-δ_s) (hi+δ_s) ∨ g x ∈ Set.Ioo (lo-δ_s) (hi+δ_s) →
      g x = F x ∧ Y.toFun x = X.toFun x)
    (hYnn : ∀ x, 0 ≤ Y.lieDeriv g x)
    {R : ℝ} (hR : 0 ≤ R)
    (hYspread : ∀ a b, a ≤ b → ∀ γ : ℝ → M,
      IsPosCollinearCurve Y γ a b → |r (γ b) - r (γ a)| ≤ R)
    (hΨrad : ∀ y s, s ∈ Set.Ioo (lo-δ_s) (hi+δ_s) → |r (S.Ψ (y,s)) - r y.1| ≤ R)
    {a : ι → ℝ} (ha_lb : ∀ i, -1 ≤ a i) (ha_fin : ∀ s, {i | a i ≤ s}.Finite)
    {d : ℝ} (hd_pos : 0 < d)
    {γ_bot γ_top : ι → ℝ → {x : M // F x = c}}
    (hγb_inj : ∀ i, Set.InjOn (γ_bot i) (Set.Ico 0 (2 * Real.pi)))
    (hγt_inj : ∀ i, Set.InjOn (γ_top i) (Set.Ico 0 (2 * Real.pi)))
    (hγb_imm : let _ := regularLevelChartedSpace hF hreg
      ∀ i θ, ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc4)) ∞ {x : M // F x = c},
        γ_bot i θ ∈ e.source → deriv (e ∘ γ_bot i) θ ≠ 0)
    (hγt_imm : let _ := regularLevelChartedSpace hF hreg
      ∀ i θ, ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ,Euc4)) ∞ {x : M // F x = c},
        γ_top i θ ∈ e.source → deriv (e ∘ γ_top i) θ ≠ 0)
    (hγb_disj : ∀ i k, i ≠ k → ∀ θ₁ θ₂, γ_bot i θ₁ ≠ γ_bot k θ₂)
    (hγt_disj : ∀ i k, i ≠ k → ∀ θ₁ θ₂, γ_top i θ₁ ≠ γ_top k θ₂)
    (hγbt_disj : ∀ i k, i ≠ k → ∀ θ₁ θ₂, γ_bot i θ₁ ≠ γ_top k θ₂)
    {H₀ : ι → ℝ → ℝ → {x : M // F x = c}}
    (hH₀_sm : let _ := regularLevelChartedSpace hF hreg
      ∀ i, ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,ℝ)) (𝓘(ℝ,Euc4)) ∞ (Function.uncurry (H₀ i)))
    (hH₀_per : ∀ i t θ, H₀ i t (θ + 2 * Real.pi) = H₀ i t θ)
    (hH₀_0 : ∀ i, ∀ t ≤ 1 / 8, ∀ θ, H₀ i t θ = γ_bot i θ)
    (hH₀_1 : ∀ i, ∀ t, 7/8 ≤ t → ∀ θ, H₀ i t θ = γ_top i θ)
    (hH₀_rad : ∀ i, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ θ, |r (H₀ i t θ).1 - a i| < d)
    {Obs : κ → ℝ → {x : M // F x = c}}
    (hObs_sm : let _ := regularLevelChartedSpace hF hreg
      ∀ k, ContMDiff 𝓘(ℝ,ℝ) (𝓘(ℝ,Euc4)) ∞ (Obs k))
    (hObs_per : ∀ k θ, Obs k (θ + 2 * Real.pi) = Obs k θ)
    (hObs_fin : ∀ s, {k : κ | (Set.range (Obs k) ∩ {y | r y.1 ≤ s}).Nonempty}.Finite)
    (hObs_disj_b : ∀ i k θ₁ θ₂, γ_bot i θ₁ ≠ Obs k θ₂)
    (hObs_disj_t : ∀ i k θ₁ θ₂, γ_top i θ₁ ≠ Obs k θ₂) :
    let _ := regularLevelChartedSpace hF hreg
    let _ := (regular_level_is_smooth_4manifold hF hreg).1
    Nonempty (W2SwarmScheduledTwistsData5D g r Y lo hi δ_s S.Ψ S.π_M4 γ_bot γ_top Obs) := by
  intro inst instM
  obtain ⟨hΨ_sm,hπ_sm,hΨ_inv,hU_inv,hpos,hflow⟩ :=
    w2_swarm_transfer_regular_strip_5d S hband hlo hhi hagree
  exact w2_swarm_scheduled_collar_twists_5d hg hr hF_bounds hF_lo hlo_hi hhi_F hδs
    hYnn hR hYspread (hr.comp continuous_subtype_val)
    hΨ_sm hπ_sm hΨ_inv hU_inv hpos hflow hΨrad ha_lb ha_fin hd_pos
    hγb_inj hγt_inj hγb_imm hγt_imm hγb_disj hγt_disj hγbt_disj
    hH₀_sm hH₀_per hH₀_0 hH₀_1 hH₀_rad hObs_sm hObs_per hObs_fin hObs_disj_b hObs_disj_t

#print axioms w2_swarm_scheduled_twist_in_preserved_strip_5d
end Poincare4DModern.Outer.Close6
