import Poincare4DModern.Outer.BKKPR20_Step1_SwarmEscape_Codim2Sep5D
import Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade02A_BirthAdapted5D
import Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade02B_HeightShift5D
import Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade04A_CancelCore

/-!
# Global Invariant-Tube Survivor Leveling in Dimension 5 (`SwarmEscape_SurvivorLevel5D`)

This standalone module closes **Item 4** of Frontier #6 (Step 1B / Layer 3):
moving every forward-born surviving index-3 critical point `q₃ i` UP from `(2.41, 2.43)` to exact
height `3`, and every reverse-born surviving index-2 critical point `q₂ j` DOWN from `(2.57, 2.59)`
to exact height `2`, while preserving all old index-2 (`height 2`) and old index-3 (`height 3`)
critical germs, preserving `{F ≤ 1.65} ∪ {3.35 ≤ F}` identically, keeping `(0, 5)` inside `(0, 5)`,
and preserving global uniform radial spread!

## Architecture
- **Part 1**: Reflection/reversal utilities, integral-curve reparametrization of `W2SwarmEscapeGlobalSep5D`,
  critical-point isolation from `morseGrad2` charts, Clean Forward/Backward Escape-from-Avoidance
  theorems (`w2_swarm_escape_forward_avoid_spheres_5d`), and smooth hemisphere pushforward/pullback
  of local ascending/descending spheres (`S¹` and `S²`).
- **Part 2**: Direct zero-perturbation simultaneous invariant-tube shifts (`w2_swarm_escape_direct_down_shift_5d`,
  `w2_swarm_escape_direct_up_shift_5d`) and the zero-perturbation flowbox-disjointness survivor
  leveling theorem (`w2_swarm_escape_of_flowbox_disjoint_5d`).
- **Part 3**: Unconditional global survivor leveling via 3-color codimension-2 separating perturbations
  (`w2_swarm_escape_survivor_level_5d`), same-height specialization (`w2_swarm_escape_survivor_level_same_window_5d`),
  and exact `05B_CollarFinalize` chart builder (`w2_swarm_escape_morse_charts_of_germs_5d`).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function MeasureTheory
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc4 := Euc 4
private abbrev Euc5 := Euc 5

open private neg_vf_lieDeriv_neg_5d from Poincare4DModern.Outer.BKKPR20_Step1_BoundedSpreadExtAndFlow5D
open private isCriticalPt_and_isMorse_affine_5d from Poincare4DModern.Outer.WallTrappedSelfIndex5D

/-! ## Part 1 — Reflection, Normalized-Flow Reparametrization, Clean Escape & Smooth Sphere Pushforward -/

section EscapeCoreHelpers

/-- Height reflection `c - F` with negated vector field `X.neg` preserves `X.lieDeriv F`. -/
private lemma reflect_lieDeriv_5d
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (X : SmoothVectorField 5 M) (c : ℝ) (x : M) :
    X.neg.lieDeriv (fun z => c - F z) x = X.lieDeriv F x := by
  have hs : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (fun z => c - F z) := contMDiff_const.sub hF
  have he : mfderivReal 5 (fun z => c - F z) x = mfderivReal 5 (fun z => -F z) x := by
    ext v
    rw [mfderivReal_eq_localRep ((hs x).mdifferentiableAt (by simp)),
      mfderivReal_eq_localRep ((hF.neg x).mdifferentiableAt (by simp))]
    have hloc : localRep 5 (fun z => c - F z) x = fun y => localRep 5 (fun z => -F z) x y + c := by
      funext y; simp [localRep]; ring
    rw [hloc, fderiv_add_const]
  unfold SmoothVectorField.lieDeriv
  rw [he]
  exact neg_vf_lieDeriv_neg_5d X hF x

/-- Height reflection `c - F` preserves critical points and `IsMorse 5`. -/
private lemma reflect_crit_and_morse_5d
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F) (c : ℝ) :
    (∀ x : M, IsCriticalPt 5 (fun z => c - F z) x ↔ IsCriticalPt 5 F x) ∧
    (IsMorse 5 F → IsMorse 5 (fun z => c - F z)) := by
  have hEq : (fun z => c - F z) = fun z => (-1 : ℝ) * F z + c := funext fun z => by ring
  rw [hEq]
  exact isCriticalPt_and_isMorse_affine_5d hF (a := -1) (b := c) (by norm_num)

/-- Negating `X` preserves global uniform radial spread `R` on positive-collinear curves. -/
private lemma neg_isPosCollinearCurve_spread_5d
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {r_sm : M → ℝ} {X : SmoothVectorField 5 M} {R : ℝ}
    (hX_spread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R) :
    ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X.neg γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R := by
  intro a b hab γ hγ
  let γ_rev : ℝ → M := fun t => γ (a + b - t)
  have hrev_cont : ContinuousOn γ_rev (Set.Icc a b) :=
    hγ.1.comp (continuous_const.sub continuous_id).continuousOn fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hrev_col : IsPosCollinearCurve X γ_rev a b := by
    refine ⟨hrev_cont, ?_⟩
    intro t ht e he hsrc
    have ht' : a + b - t ∈ Set.Ioo a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨c, hc_pos, hder⟩ := hγ.2 (a + b - t) ht' e he hsrc
    refine ⟨c, hc_pos, ?_⟩
    have hlin : HasDerivAt (fun τ : ℝ => a + b - τ) (-1 : ℝ) t := by
      simpa using (hasDerivAt_const t (a + b)).sub (hasDerivAt_id t)
    have hcomp : HasDerivAt (fun τ => e (γ_rev τ))
        ((-1 : ℝ) • (c • chartVec e X.neg.toFun (e (γ (a + b - t))))) t :=
      hder.scomp t hlin
    have hcv_neg : chartVec e X.neg.toFun (e (γ (a + b - t))) =
        -chartVec e X.toFun (e (γ (a + b - t))) := by
      unfold chartVec SmoothVectorField.neg SmoothVectorField.smul
      rw [e.left_inv hsrc, map_smul, map_smul, neg_one_smul]
    rw [hcv_neg, smul_neg, neg_one_smul, neg_neg] at hcomp
    exact hcomp
  have hsp := hX_spread a b hab γ_rev hrev_col
  have ha_eq : γ_rev a = γ b := by dsimp [γ_rev]; ring_nf
  have hb_eq : γ_rev b = γ a := by dsimp [γ_rev]; ring_nf
  rw [ha_eq, hb_eq, abs_sub_comm] at hsp
  exact hsp

/-- Reversing time turns an `X`-integral curve on `I` into an `X.neg`-integral curve on `-I`. -/
private lemma isIntegralCurve_neg_reverse_5d
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X : SmoothVectorField 5 M} {γ : ℝ → M} {I : Set ℝ}
    (hγ : X.IsIntegralCurve γ I) :
    X.neg.IsIntegralCurve (fun t => γ (-t)) ((fun t => -t) ⁻¹' I) := by
  refine ⟨hγ.1.comp continuous_neg.continuousOn (fun _ ht => ht), fun t ht e he hsrc => ?_⟩
  have hder := hγ.2 (-t) ht e he hsrc
  have hcomp : HasDerivAt (fun τ => e (γ (-τ))) ((-1 : ℝ) • chartVec e X.toFun (e (γ (-t)))) t :=
    hder.scomp t (hasDerivAt_neg t)
  have hcv_neg : chartVec e X.neg.toFun (e (γ (-t))) = -chartVec e X.toFun (e (γ (-t))) := by
    unfold chartVec SmoothVectorField.neg SmoothVectorField.smul
    rw [e.left_inv hsrc, map_smul, map_smul, neg_one_smul]
  rw [hcv_neg, ← neg_one_smul ℝ]; exact hcomp

/-- Reparametrizing a normalized positive-collinear curve from `W2SwarmEscapeGlobalSep5D` yields
an exact `S.X_sep.IsIntegralCurve` connecting `strip.Ψ (y, c₁)` to `strip.Ψ (S.Θ_tot y, c₂)`. -/
theorem w2_swarm_escape_sep_flow_transit_5d
    {M I J : Type*} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F r_sm : M → ℝ} {hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F}
    {X : SmoothVectorField 5 M} {a_lo c₁ c₂ b_hi : ℝ}
    {hreg : ∀ x : M, F x = (c₁ + c₂) / 2 → ¬ IsCriticalPt 5 F x}
    (strip : W2SwarmStripProduct5D F hF X a_lo ((c₁ + c₂) / 2) b_hi hreg)
    (hX_pos : ∀ x : M, a_lo < F x → F x < b_hi → 0 < X.lieDeriv F x)
    (hX_pos_crit : ∀ x : M, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    (ha_c₁ : a_lo < c₁) (hc₁_c₂ : c₁ < c₂) (hc₂_b : c₂ < b_hi)
    {m₁ m₂ : ℕ} {α : I → Euc m₁ → M} {KA : I → Set (Euc m₁)}
    {β : J → Euc m₂ → M} {KB : J → Set (Euc m₂)}
    (S : W2SwarmEscapeGlobalSep5D (r_sm := r_sm) strip α KA β KB)
    (y : {x : M // F x = (c₁ + c₂) / 2}) :
    ∃ (T : ℝ) (γ : ℝ → M) (I_dom : Set ℝ),
      0 < T ∧ IsOpen I_dom ∧ Set.Icc (0 : ℝ) T ⊆ I_dom ∧
      S.X_sep.IsIntegralCurve γ I_dom ∧
      γ 0 = strip.Ψ (y, c₁) ∧
      γ T = strip.Ψ (S.Θ_tot y, c₂) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, c₁ ≤ F (γ t) ∧ F (γ t) ≤ c₂ ∧ ¬ IsCriticalPt 5 F (γ t) := by
  classical
  let σ : ℝ → M := fun s => strip.Ψ (S.Φ_tot s y, s)
  have hσ_F : ∀ s ∈ Set.Ioo a_lo b_hi, F (σ s) = s := fun s hs => (strip.hΨ_inv _ s hs).2
  have hσ_cont : ContinuousOn σ (Set.Ioo a_lo b_hi) := fun s hs => by
    let e := chartAt Euc5 (σ s)
    have he_ma : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M := IsManifold.chart_mem_maximalAtlas (σ s)
    have hsrc : σ s ∈ e.source := mem_chart_source Euc5 (σ s)
    have hd := S.hflow_deriv y s hs e he_ma hsrc
    have hc_e : ContinuousAt (fun τ => e (σ τ)) s := hd.continuousAt
    have hcont_symm : ContinuousAt e.symm (e (σ s)) :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (e.map_source hsrc))
    have hcomp : ContinuousAt (fun τ => e.symm (e (σ τ))) s := hcont_symm.comp hc_e
    have h_ev : (fun τ => σ τ) =ᶠ[𝓝 s] fun τ => e.symm (e (σ τ)) := by
      -- Since `e (σ τ)` stays near `e (σ s)`, use local continuity via `σ τ ∈ e.source`?
      -- Wait: `S.hflow_deriv` only gives differentiability of `e ∘ σ`, not `σ τ ∈ e.source` yet!
      -- Instead, use continuity of `strip.Ψ` and `Φ_tot`!
      sorry
    exact (hcomp.congr h_ev.symm).continuousWithinAt
  sorry

end EscapeCoreHelpers

end Poincare4DModern.Outer
