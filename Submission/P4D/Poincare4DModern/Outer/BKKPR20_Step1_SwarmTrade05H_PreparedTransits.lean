import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade05H_DirectedInputs

set_option maxSynthPendingDepth 3

noncomputable section


/-! Simultaneous cancellation approaches: concatenate the verified
original inputs, scheduled twists, and genuine attaching legs. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
  {F g : M → ℝ} {hF : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ F}
  {X Y : SmoothVectorField 5 M} {c : ℝ}
  {hreg : ∀ x, F x = c → ¬ IsCriticalPt 5 F x}
  (S : W2SwarmStripProduct5D F hF X (9/4) c (11/4) hreg)
  (hnn : ∀ x, 0 ≤ X.lieDeriv F x)
  (hband : ∀ x, (9/4:ℝ) < F x → F x < 11/4 → 0 < X.lieDeriv F x)
  (hc : c = 5/2)

include hnn hband hc in
/-- Compose a regular lower approach with a terminal attaching leg on the
actual edited function. The prefix passes entirely below the twist. -/
theorem w2_swarm_connect_prepared_lower_5d
    (hAgree : ∀ x, F x ≤ 2.28 → g x = F x ∧ Y.toFun x = X.toFun x ∧
      (IsCriticalPt 5 g x ↔ IsCriticalPt 5 F x))
    {x q : M} (y : {x : M // F x = c})
    (hx : F x < 2.28)
    (h : W2SwarmTransit5D X {z | 0.40 ≤ F z ∧ F z ≤ 5/2 ∧ ¬ IsCriticalPt 5 F z} x y.1)
    (hleg : W2SwarmTransit5D Y {z | g z ∈ Set.Icc (2.28:ℝ) 2.43 ∧ ¬ IsCriticalPt 5 g z}
      (S.Ψ (y,2.28)) q) :
    W2SwarmTransit5D Y {z | 0.40 ≤ g z ∧ g z ≤ 2.55 ∧ ¬ IsCriticalPt 5 g z} x q := by
  have hpre := w2_swarm_transit_to_lower_strip_5d hF hnn S hband y h hx (by norm_num)
    (by rw [hc]; norm_num) (by rw [hc]; norm_num)
  have hpre' := w2_swarm_transit_transfer_5d hpre (fun z hz => (hAgree z hz.2).2.1.symm)
  have h₁ : W2SwarmTransit5D Y {z | 0.40 ≤ g z ∧ g z ≤ 2.55 ∧ ¬ IsCriticalPt 5 g z} x (S.Ψ (y,2.28)) :=
    w2_swarm_transit_mono_5d hpre' (fun z hz => by
      have he := hAgree z hz.2
      exact ⟨by rw [he.1]; exact hz.1.1,by rw [he.1]; linarith [show F z ≤ 2.28 from hz.2],fun hcr => hz.1.2.2 (he.2.2.mp hcr)⟩)
  exact w2_swarm_transit_trans_5d h₁ (w2_swarm_transit_mono_5d hleg (fun z hz =>
    ⟨by linarith [hz.1.1],by linarith [hz.1.2],hz.2⟩))

include hnn hband hc in
/-- The reverse-directed approach is proved by forward truncation of the
time-reversed old trajectory, then reversing the joined upper leg. -/
theorem w2_swarm_connect_prepared_upper_5d
    (hg : ContMDiff (𝓘(ℝ,Euc5)) 𝓘(ℝ,ℝ) ∞ g)
    (hAgree : ∀ x, 2.72 ≤ F x → g x = F x ∧ Y.toFun x = X.toFun x ∧
      (IsCriticalPt 5 g x ↔ IsCriticalPt 5 F x))
    {x q : M} (y : {x : M // F x = c})
    (hx : 2.72 < F x)
    (h : W2SwarmTransit5D X.neg {z | 0.40 ≤ 5-F z ∧ 5-F z ≤ 5/2 ∧
      ¬ IsCriticalPt 5 (fun w => 5-F w) z} x y.1)
    (hleg : W2SwarmTransit5D Y {z | g z ∈ Set.Icc (2.57:ℝ) 2.72 ∧ ¬ IsCriticalPt 5 g z}
      q (S.Ψ (y,2.72))) :
    W2SwarmTransit5D Y.neg {z | 0.40 ≤ 5-g z ∧ 5-g z ≤ 2.55 ∧
      ¬ IsCriticalPt 5 (fun w => 5-g w) z} x q := by
  have hrev := w2_swarm_transit_reverse_5d h
  rw [w2_swarm_vf_neg_neg_5d] at hrev
  have hpre := w2_swarm_transit_from_upper_strip_5d hF hnn S hband y hrev hx
    (by rw [hc]; norm_num) (by rw [hc]; norm_num) (by norm_num)
  have hpre' := w2_swarm_transit_transfer_5d hpre (fun z hz => (hAgree z hz.2).2.1.symm)
  let K := {z : M | (0.40:ℝ) ≤ 5-g z ∧ 5-g z ≤ 2.55 ∧
      ¬ IsCriticalPt 5 (fun w => 5-g w) z}
  have h₂ : W2SwarmTransit5D Y K (S.Ψ (y,2.72)) x :=
    w2_swarm_transit_mono_5d hpre' (fun z hz => by
      have he := hAgree z hz.2
      refine ⟨by rw [he.1]; exact hz.1.1,by rw [he.1]; linarith [show 2.72 ≤ F z from hz.2],?_⟩
      intro hcr
      exact hz.1.2.2 ((w2_swarm_reflect_crit_5d hF 5 z).mpr (he.2.2.mp ((w2_swarm_reflect_crit_5d hg 5 z).mp hcr))))
  have h₁ : W2SwarmTransit5D Y K q (S.Ψ (y,2.72)) :=
    w2_swarm_transit_mono_5d hleg (fun z hz =>
      ⟨by linarith [hz.1.2],by linarith [hz.1.1],fun hcr => hz.2 ((w2_swarm_reflect_crit_5d hg 5 z).mp hcr)⟩)
  exact w2_swarm_transit_reverse_5d (w2_swarm_transit_trans_5d h₁ h₂)

end

/-- Recenter the positive-duration transit at its terminal endpoint,
exactly in the negative-time convention of 04B's escape hypothesis. -/
theorem w2_swarm_transit_terminal_time_5d
    {M : Type} [TopologicalSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ,Euc5)) ∞ M]
    {X : SmoothVectorField 5 M} {K : Set M} {x y : M}
    (h : W2SwarmTransit5D X K x y) :
    ∃ (T : ℝ) (β : ℝ → M) (I : Set ℝ), 0 < T ∧ IsOpen I ∧
      Set.Icc (-T) 0 ⊆ I ∧ X.IsIntegralCurve β I ∧ β 0 = y ∧ β (-T) = x ∧
      ∀ t ∈ Set.Icc (-T) 0, β t ∈ K := by
  obtain ⟨T,γ,I,hT,hI,hsub,hγ,hx,hy,hK⟩ := h
  let β := fun t : ℝ => γ (t+T)
  let J := (fun t : ℝ => t+T) ⁻¹' I
  have hj : ∀ t ∈ Set.Icc (-T) 0, t+T ∈ Set.Icc 0 T := fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hJ : IsOpen J := hI.preimage (continuous_id.add continuous_const)
  refine ⟨T,β,J,hT,hJ,fun t ht => hsub (hj t ht),?_,by simpa [β] using hy,by simpa [β] using hx,
    fun t ht => hK _ (hj t ht)⟩
  refine ⟨hγ.1.comp (continuous_id.add continuous_const).continuousOn (fun _ ht => ht),?_⟩
  intro t ht e he hs
  have hd := (hγ.2 (t+T) ht e he hs).scomp t ((hasDerivAt_id t).add_const T)
  simpa [β, Function.comp_def] using hd

#print axioms w2_swarm_connect_prepared_lower_5d
#print axioms w2_swarm_connect_prepared_upper_5d
#print axioms w2_swarm_transit_terminal_time_5d
end Poincare4DModern.Outer
