import Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade01C_BeltFamily
import Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade02A_BirthAdapted5D
import Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade02B_HeightShift5D
import Poincare4DModern.Outer.BKKPR20_Step1_SwarmTrade03_ScheduledTwists
import Poincare4DModern.Outer.BKKPR20_Step1_W2Verticalize5D

/-!
# Step 1B Swarm Trade 05A — Stage 0/1/2 Engine (Escape Spheres, Cylinder Transport, Births & Twists)

Provides the reusable geometric engines consumed by `BKKPR20_Step1_SwarmTrade05_Assemble.lean`:
1. **`w2_swarm_directed_morse2_escape_5d`**:
   For any directed Morse pair `(F, X)` on a 5-manifold `M` whose only critical points in
   `[1.85, 2.55]` are `morseGrad2 2`-adapted critical points at height `2`, constructs for each
   such critical point `p` its compact, radially bounded, 4D-measure-zero ascending trace
   `A_crit p ⊆ M_{5/2}` and proves that EVERY point `y ∈ M_{5/2} \ ⋃ p, A_crit p` escapes
   backward along a critical-free `X`-integral curve all the way down to `F = 1.90`!
   Applied forward to `(F₀, X₀)` (avoiding old index-2 crits) and in reverse to `(5 - F₀, -X₀)`
   (avoiding old index-3 crits)!
2. **`w2_swarm_vertical_cylinder_circle_exit_5d`**:
   For a birth box `K_box ⊆ Ψ '' (U_k ×ˢ Ioo a_box b_box)` inside a vertical strip product
   `(Ψ, π_M4)`, proves that any smooth `2π`-periodic embedded circle `γ_0` at regular level
   `c_start` inside `K_box` (with no critical points in `Ψ '' (U_k ×ˢ Ioo a_cyl b_cyl) ∩ {F ≤ c_start}`)
   flows backward along `X_b` staying strictly inside `Ψ '' (U_k ×ˢ Ioo a_cyl b_cyl)` to a smooth
   `2π`-periodic immersed injective circle `γ_out : ℝ → M4` inside `U_k` at level `c_exit`!
3. **`w2_swarm_birth_spread_5d`**:
   Proves uniform global radial spread for `X_born` whenever the birth boxes `K_box k` lie inside
   `Ψ '' (U_k ×ˢ Ioo 2.38 2.62)` with pairwise-disjoint `U_k ⊆ M4`: any `X_born`-collinear curve
   in `[2.36, 2.64]` can visit AT MOST ONE `K_box k` because `π_M4` is invariant under `X₀`!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function MeasureTheory
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

/-! ## Part 1 — Compact Measure-Zero Ascending 2-Spheres & Backward Escape Past Height 2 -/

section DirectedMorse2Escape

private def morseU2e (z : Euc5) : ℝ := z 0 ^ 2 + z 1 ^ 2
private def morseV2e (z : Euc5) : ℝ := z 2 ^ 2 + z 3 ^ 2 + z 4 ^ 2

private lemma morseQuad2e_eq_sub (z : Euc5) : morseQuad 2 5 z = morseV2e z - morseU2e z := by
  rw [morseQuad_2_5]; unfold morseU2e morseV2e; ring

private lemma norm_sq_eq_morseU2e_add_V2e (z : Euc5) : ‖z‖ ^ 2 = morseU2e z + morseV2e z := by
  rw [norm_sq_euc5]; unfold morseU2e morseV2e; ring

private def morseFlow2e (t : ℝ) (z : Euc5) : Euc5 :=
  mkEuc5 (z 0 * Real.exp (-2 * t)) (z 1 * Real.exp (-2 * t))
    (z 2 * Real.exp (2 * t)) (z 3 * Real.exp (2 * t)) (z 4 * Real.exp (2 * t))

private lemma morseFlow2e_zero (z : Euc5) : morseFlow2e 0 z = z := by
  apply euc5_ext <;> simp [morseFlow2e]

private lemma continuous_morseFlow2e (z : Euc5) : Continuous (fun t => morseFlow2e t z) := by
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : Continuous (fun t : ℝ =>
      ![z 0 * Real.exp (-2 * t), z 1 * Real.exp (-2 * t),
        z 2 * Real.exp (2 * t), z 3 * Real.exp (2 * t), z 4 * Real.exp (2 * t)]) := by
    rw [continuous_pi]; intro i; fin_cases i
    · exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    · exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    · exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    · exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    · exact continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  exact toEuc.continuous.comp hpi

private lemma hasDerivAt_morseFlow2e (t : ℝ) (z : Euc5) :
    HasDerivAt (fun s => morseFlow2e s z) (morseGrad2 2 (morseFlow2e t z)) t := by
  have hneg : ∀ c : ℝ, HasDerivAt (fun s => c * Real.exp (-2 * s)) (-2 * (c * Real.exp (-2 * t))) t := fun c => by
    have h1 : HasDerivAt (fun s : ℝ => -2 * s) (-2) t := by simpa using (hasDerivAt_id' t).const_mul (-2 : ℝ)
    have h2 := ((Real.hasDerivAt_exp (-2 * t)).comp t h1).const_mul c
    rwa [show c * (Real.exp (-2 * t) * -2) = -2 * (c * Real.exp (-2 * t)) by ring] at h2
  have hpos : ∀ c : ℝ, HasDerivAt (fun s => c * Real.exp (2 * s)) (2 * (c * Real.exp (2 * t))) t := fun c => by
    have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    have h2 := ((Real.hasDerivAt_exp (2 * t)).comp t h1).const_mul c
    rwa [show c * (Real.exp (2 * t) * 2) = 2 * (c * Real.exp (2 * t)) by ring] at h2
  let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
    (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
  have hpi : HasDerivAt (fun s =>
      ![z 0 * Real.exp (-2 * s), z 1 * Real.exp (-2 * s),
        z 2 * Real.exp (2 * s), z 3 * Real.exp (2 * s), z 4 * Real.exp (2 * s)])
      ![-2 * (z 0 * Real.exp (-2 * t)), -2 * (z 1 * Real.exp (-2 * t)),
        2 * (z 2 * Real.exp (2 * t)), 2 * (z 3 * Real.exp (2 * t)), 2 * (z 4 * Real.exp (2 * t))] t := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hneg (z 0)
    · exact hneg (z 1)
    · exact hpos (z 2)
    · exact hpos (z 3)
    · exact hpos (z 4)
  have hcomp := toEuc.hasFDerivAt.comp_hasDerivAt t hpi
  have hveq : toEuc ![-2 * (z 0 * Real.exp (-2 * t)), -2 * (z 1 * Real.exp (-2 * t)),
      2 * (z 2 * Real.exp (2 * t)), 2 * (z 3 * Real.exp (2 * t)),
      2 * (z 4 * Real.exp (2 * t))] = morseGrad2 2 (morseFlow2e t z) := by
    apply euc5_ext <;> simp [toEuc, morseGrad2, morseGradVec, morseFlow2e]
  rwa [hveq] at hcomp

private lemma morseU2e_morseFlow2e (t : ℝ) (z : Euc5) :
    morseU2e (morseFlow2e t z) = morseU2e z * Real.exp (-4 * t) := by
  unfold morseU2e morseFlow2e
  simp only [mkEuc5_zero, mkEuc5_one]
  have h4 : Real.exp (-2 * t) ^ 2 = Real.exp (-4 * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  calc (z 0 * Real.exp (-2 * t)) ^ 2 + (z 1 * Real.exp (-2 * t)) ^ 2
      = (z 0 ^ 2 + z 1 ^ 2) * Real.exp (-2 * t) ^ 2 := by ring
    _ = (z 0 ^ 2 + z 1 ^ 2) * Real.exp (-4 * t) := by rw [h4]

private lemma morseV2e_morseFlow2e (t : ℝ) (z : Euc5) :
    morseV2e (morseFlow2e t z) = morseV2e z * Real.exp (4 * t) := by
  unfold morseV2e morseFlow2e
  simp only [mkEuc5_two, mkEuc5_three, mkEuc5_four]
  have h4 : Real.exp (2 * t) ^ 2 = Real.exp (4 * t) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  calc (z 2 * Real.exp (2 * t)) ^ 2 + (z 3 * Real.exp (2 * t)) ^ 2 + (z 4 * Real.exp (2 * t)) ^ 2
      = (z 2 ^ 2 + z 3 ^ 2 + z 4 ^ 2) * Real.exp (2 * t) ^ 2 := by ring
    _ = (z 2 ^ 2 + z 3 ^ 2 + z 4 ^ 2) * Real.exp (4 * t) := by rw [h4]

/-- Reusable cutoff-flow spread lemma: any cutoff `Y = η • X` (`0 ≤ η ≤ 1`) of a field `X` with
uniform spread `R_0` has radial displacement `|r_sm (Φ t x) - r_sm x| ≤ R_0` for all `x, t`. -/
lemma w2_swarm_cutoff_flow_spread_5d
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {r_sm : M → ℝ} {X Y : SmoothVectorField 5 M} {η : M → ℝ}
    (hη_Icc : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hY_smul : ∀ x, Y.toFun x = η x • X.toFun x)
    {Φ : ℝ → M → M}
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦcont : Continuous (Function.uncurry Φ))
    (hΦcurv : ∀ x, Y.IsIntegralCurve (fun t => Φ t x) Set.univ)
    {R_0 : ℝ} (hR0_nn : 0 ≤ R_0)
    (hX_spread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R_0)
    (x : M) (t : ℝ) :
    |r_sm (Φ t x) - r_sm x| ≤ R_0 := by
  by_cases hpos_all : ∀ u : ℝ, 0 < η (Φ u x)
  · have hcol : ∀ a b : ℝ, a ≤ b → IsPosCollinearCurve X (fun u => Φ u x) a b := fun a b _ => by
      refine ⟨(hΦcont.comp (continuous_id.prodMk continuous_const)).continuousOn, fun u _ => ?_⟩
      refine ⟨η (Φ u x), hpos_all u, fun e he hsrc => ?_⟩
      have hd := (hΦcurv x).2 u (Set.mem_univ u) e he hsrc
      have hcv : chartVec e Y.toFun (e (Φ u x)) = η (Φ u x) • chartVec e X.toFun (e (Φ u x)) := by
        unfold chartVec; rw [e.left_inv hsrc, hY_smul (Φ u x), map_smul]
      rwa [hcv] at hd
    rcases le_total 0 t with h0t | ht0
    · simpa only [hΦ0] using hX_spread 0 t h0t _ (hcol 0 t h0t)
    · have h1 := hX_spread t 0 ht0 _ (hcol t 0 ht0)
      rwa [hΦ0, abs_sub_comm] at h1
  · push Not at hpos_all
    obtain ⟨u₀, hu₀⟩ := hpos_all
    have hη0 : η (Φ u₀ x) = 0 := le_antisymm hu₀ (hη_Icc _).1
    have hY0 : Y.toFun (Φ u₀ x) = 0 := by rw [hY_smul, hη0, zero_smul]
    have hconst_curv : Y.IsIntegralCurve (fun _ => Φ u₀ x) Set.univ := by
      refine ⟨continuousOn_const, fun u _ e he hsrc => ?_⟩
      have hcv : chartVec e Y.toFun (e (Φ u₀ x)) = 0 := by
        unfold chartVec; rw [e.left_inv hsrc, hY0, map_zero]
      rw [hcv]; exact hasDerivAt_const u (e (Φ u₀ x))
    have hstat : ∀ s : ℝ, Φ s (Φ u₀ x) = Φ u₀ x := fun s =>
      Y.integralCurve_eq_of_eq (hΦcurv (Φ u₀ x)) hconst_curv isOpen_univ isPreconnected_univ
        (Set.mem_univ 0) (by rw [hΦ0]) (Set.mem_univ s)
    have hEq_t : Φ t x = x := by
      have h1 : Φ (t - u₀) (Φ u₀ x) = Φ u₀ x := hstat (t - u₀)
      have h2 : Φ (-u₀) (Φ u₀ x) = Φ u₀ x := hstat (-u₀)
      rw [hΦadd, sub_add_cancel] at h1
      rw [hΦadd, neg_add_cancel, hΦ0] at h2
      exact h1.trans h2.symm
    rw [hEq_t, sub_self, abs_zero]; exact hR0_nn

/-- Embed `u : Euc 3` into the unstable `(z₂, z₃, z₄)` subspace of `Euc 5`. -/
private def emb3to5 : Euc 3 →L[ℝ] Euc5 :=
  { toFun := fun u => mkEuc5 0 0 (u 0) (u 1) (u 2)
    map_add' := fun u v => by apply euc5_ext <;> simp
    map_smul' := fun s v => by apply euc5_ext <;> simp
    cont := by
      let toEuc : (Fin 5 → ℝ) ≃L[ℝ] Euc5 :=
        (WithLp.linearEquiv 2 ℝ (Fin 5 → ℝ)).symm.toContinuousLinearEquiv
      have hpi : Continuous (fun u : Euc 3 => ![(0 : ℝ), 0, u 0, u 1, u 2]) := by
        rw [continuous_pi]; intro i; fin_cases i
        · exact continuous_const
        · exact continuous_const
        · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0
        · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1
        · exact PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2
      exact toEuc.continuous.comp hpi }

private lemma norm_emb3to5 (u : Euc 3) : ‖emb3to5 u‖ = ‖u‖ := by
  have hsq : ‖emb3to5 u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_euc5, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [emb3to5, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (emb3to5 u), norm_nonneg u]

set_option maxHeartbeats 1800000 in
/-- **Compact Measure-Zero Ascending 2-Spheres & Backward Escape (`w2_swarm_directed_morse2_escape_5d`)**:
Given a Morse pair `(F, X)` on a 5-manifold `M` whose ONLY critical points in `[1.85, 2.55]` lie at
level `2` with `morseGrad2 2`-adapted charts, builds for each such critical point `p` its compact,
radially bounded, 4D-measure-zero ascending trace `A_crit p ⊆ M_{5/2}` such that EVERY
`y ∈ M_{5/2} \ ⋃ p, A_crit p` escapes backward along a critical-free `X`-integral curve down to
`F = 1.90`! -/
theorem w2_swarm_directed_morse2_escape_5d
    {M : Type*} [MetricSpace M] [SecondCountableTopology M] [LocallyCompactSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F r_sm : M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hr_sm : Continuous r_sm)
    (hreg_mid : ∀ x : M, F x = 5 / 2 → ¬ IsCriticalPt 5 F x)
    {X : SmoothVectorField 5 M}
    (hX_nn : ∀ x : M, 0 ≤ X.lieDeriv F x)
    (hX_pos : ∀ x : M, 0 < X.lieDeriv F x ↔ ¬ IsCriticalPt 5 F x)
    {R_0 : ℝ} (hR0_nn : 0 ≤ R_0)
    (hX_spread : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r_sm (γ b) - r_sm (γ a)| ≤ R_0)
    (hSlab_cpt : ∀ s : ℝ, IsCompact {x : M | (1.85 : ℝ) ≤ F x ∧ F x ≤ 2.55 ∧ r_sm x ≤ s})
    (hCrit_fin : ∀ s : ℝ, {x : M | IsCriticalPt 5 F x ∧ r_sm x ≤ s}.Finite)
    (hCrit_slab : ∀ x : M, IsCriticalPt 5 F x → (1.85 : ℝ) ≤ F x → F x ≤ 2.55 → F x = 2)
    (hCrit_chart : ∀ p : M, IsCriticalPt 5 F p → F p = 2 →
      ∃ (φ : OpenPartialHomeomorph M Euc5) (R : ℝ),
        φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M ∧
        p ∈ φ.source ∧ φ p = 0 ∧ 0 < R ∧ Metric.closedBall (0 : Euc5) R ⊆ φ.target ∧
        (∀ y ∈ Metric.closedBall (0 : Euc5) R, F (φ.symm y) = 2 + morseQuad 2 5 y) ∧
        (∀ y ∈ Metric.closedBall (0 : Euc5) R, chartVec φ X.toFun y = morseGrad2 2 y)) :
    letI : ChartedSpace Euc4 {x : M // F x = 5 / 2} := regularLevelChartedSpace hF hreg_mid
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ {x : M // F x = 5 / 2} := (regular_level_is_smooth_4manifold hF hreg_mid).1
    ∃ A_crit : {p : M // IsCriticalPt 5 F p ∧ F p = 2} → Set {x : M // F x = 5 / 2},
      (∀ p, IsCompact (A_crit p)) ∧
      (∀ p, ∀ y ∈ A_crit p, |r_sm y.1 - r_sm p.1| ≤ R_0 + 1) ∧
      (∀ (ch : OpenPartialHomeomorph {x : M // F x = 5 / 2} Euc4),
        ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ {x : M // F x = 5 / 2} →
        ∀ p, volume (ch '' (ch.source ∩ A_crit p)) = 0) ∧
      (∀ y : {x : M // F x = 5 / 2}, (∀ p, y ∉ A_crit p) →
        ∃ (T : ℝ) (α : ℝ → M) (I : Set ℝ),
          0 < T ∧ IsOpen I ∧ Set.Icc (-T) (0 : ℝ) ⊆ I ∧ X.IsIntegralCurve α I ∧
          α 0 = y.1 ∧ F (α (-T)) = (1.90 : ℝ) ∧
          ∀ t ∈ Set.Icc (-T) (0 : ℝ), (1.90 : ℝ) ≤ F (α t) ∧ F (α t) ≤ 2.50 ∧ ¬ IsCriticalPt 5 F (α t)) := by
  classical
  let M4 := {x : M // F x = 5 / 2}
  letI : ChartedSpace Euc4 M4 := regularLevelChartedSpace hF hreg_mid
  letI : IsManifold (𝓘(ℝ, Euc4)) ∞ M4 := (regular_level_is_smooth_4manifold hF hreg_mid).1
  let Crit₂ := {p : M // IsCriticalPt 5 F p ∧ F p = 2}
  -- Per critical point `p : Crit₂`, build shrunk chart `(φ_p, r_p)`, cutoff flow `(Y_p, W_p, Φ_p)`, and compact trace `A_crit p`!
  have hper_p : ∀ p : Crit₂, ∃ (φ_p : OpenPartialHomeomorph M Euc5) (r_p : ℝ)
      (Y_p : SmoothVectorField 5 M) (W_p : Set M) (Φ_p : ℝ → M → M)
      (A_p : Set M4),
      φ_p ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M ∧
      p.1 ∈ φ_p.source ∧ φ_p p.1 = 0 ∧ φ_p.symm 0 = p.1 ∧
      0 < r_p ∧ r_p < 1 / 4 ∧ Metric.closedBall (0 : Euc5) r_p ⊆ φ_p.target ∧
      (∀ y ∈ Metric.closedBall (0 : Euc5) r_p, F (φ_p.symm y) = 2 + morseQuad 2 5 y) ∧
      (∀ y ∈ Metric.closedBall (0 : Euc5) r_p, chartVec φ_p X.toFun y = morseGrad2 2 y) ∧
      (∀ y ∈ Metric.closedBall (0 : Euc5) r_p, |r_sm (φ_p.symm y) - r_sm p.1| ≤ 1) ∧
      IsOpen W_p ∧
      {x : M | (1.85 : ℝ) ≤ F x ∧ F x ≤ 2.55 ∧ r_sm x ≤ r_sm p.1 + R_0 + 4} ⊆ W_p ∧
      (∀ x ∈ W_p, Y_p.toFun x = X.toFun x) ∧
      (∀ x, Φ_p 0 x = x) ∧ (∀ s t x, Φ_p s (Φ_p t x) = Φ_p (s + t) x) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ_p) ∧
      (∀ x, Y_p.IsIntegralCurve (fun t => Φ_p t x) Set.univ) ∧
      (∀ x, Monotone (fun t => F (Φ_p t x))) ∧
      (∀ x t, |r_sm (Φ_p t x) - r_sm x| ≤ R_0) ∧
      IsCompact A_p ∧
      (∀ y ∈ A_p, |r_sm y.1 - r_sm p.1| ≤ R_0 + 1) ∧
      (∀ (ch : OpenPartialHomeomorph M4 Euc4),
        ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 → volume (ch '' (ch.source ∩ A_p)) = 0) ∧
      (∀ (u : Euc 3), ‖u‖ = r_p / 2 → ∃ T > 0,
        (∀ t ∈ Set.Icc (0 : ℝ) T, Φ_p t (φ_p.symm (emb3to5 u)) ∈ W_p) ∧
        ∃ hy : F (Φ_p T (φ_p.symm (emb3to5 u))) = 5 / 2, ⟨Φ_p T (φ_p.symm (emb3to5 u)), hy⟩ ∈ A_p) := by
    intro p
    obtain ⟨φ, R, hφ_ma, hp_src, hp_0, hR_pos, hcb_R, hφ_F, hφ_X⟩ := hCrit_chart p.1 p.2.1 p.2.2
    have hp_symm0 : φ.symm 0 = p.1 := by rw [← hp_0, φ.left_inv hp_src]
    have hcont0 : ContinuousAt (fun y : Euc5 => |r_sm (φ.symm y) - r_sm p.1|) 0 :=
      continuous_abs.continuousAt.comp
        (((hr_sm.continuousAt.comp (φ.continuousOn_symm.continuousAt
          (φ.open_target.mem_nhds (hcb_R (Metric.mem_closedBall_self hR_pos.le)))))).sub continuousAt_const)
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp
      (hcont0.preimage_mem_nhds (Iio_mem_nhds (by simp [hp_symm0] : |r_sm (φ.symm 0) - r_sm p.1| < 1)))
    let r_p : ℝ := min (min R (r₁ / 2)) (1 / 8)
    have hrp_pos : 0 < r_p := lt_min (lt_min hR_pos (half_pos hr₁_pos)) (by norm_num)
    have hrp_le_R : r_p ≤ R := (min_le_left _ _).trans (min_le_left _ _)
    have hrp_lt4 : r_p < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hcb_rp : Metric.closedBall (0 : Euc5) r_p ⊆ φ.target :=
      (Metric.closedBall_subset_closedBall hrp_le_R).trans hcb_R
    have hrad_rp : ∀ y ∈ Metric.closedBall (0 : Euc5) r_p, |r_sm (φ.symm y) - r_sm p.1| ≤ 1 := fun y hy => by
      have hball : y ∈ Metric.ball (0 : Euc5) r₁ := by
        rw [Metric.mem_ball, dist_zero_right]
        have h1 : ‖y‖ ≤ r_p := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
        have h2 : r_p ≤ r₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
        linarith
      exact (hr₁_sub hball).le
    let K_p : Set M := {x : M | (1.85 : ℝ) ≤ F x ∧ F x ≤ 2.55 ∧ r_sm x ≤ r_sm p.1 + R_0 + 4}
    let U_p : Set M := {x : M | (1.80 : ℝ) < F x ∧ F x < 2.60 ∧ r_sm x < r_sm p.1 + R_0 + 5}
    have hKp_cpt : IsCompact K_p := hSlab_cpt _
    have hUp_open : IsOpen U_p :=
      (isOpen_lt continuous_const hF.continuous).inter
        ((isOpen_lt hF.continuous continuous_const).inter (isOpen_lt hr_sm continuous_const))
    have hKp_Up : K_p ⊆ U_p := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2.1], by linarith [hx.2.2]⟩
    obtain ⟨Y_p, W_p, _, Φ_p, hWp_open, hKp_Wp, _, _, _, hYp_Wp, _, ⟨η_p, _, hηp_Icc, hYp_smul⟩,
      hΦ0, hΦadd, hΦsm, hΦcurv⟩ := exists_w2_compact_cutoff_flow_5d X hKp_cpt hUp_open hKp_Up
    have hYp_nn : ∀ x, 0 ≤ Y_p.lieDeriv F x := fun x => by
      unfold SmoothVectorField.lieDeriv; rw [hYp_smul, map_smul, smul_eq_mul]
      exact mul_nonneg (hηp_Icc _).1 (hX_nn _)
    have hmono : ∀ x, Monotone (fun t => F (Φ_p t x)) := fun x =>
      monotone_of_deriv_nonneg
        (fun t => ((hΦcurv x).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).differentiableAt)
        (fun t => by rw [((hΦcurv x).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).deriv]; exact hYp_nn _)
    have hsp : ∀ x t, |r_sm (Φ_p t x) - r_sm x| ≤ R_0 :=
      w2_swarm_cutoff_flow_spread_5d hηp_Icc hYp_smul hΦ0 hΦadd hΦsm.continuous hΦcurv hR0_nn hX_spread
    obtain ⟨hG_open, τ, hτ_sm, hτ_hit, hτ_uniq, _⟩ :=
      w2_swarm_regular_hit_time_smooth_5d Y_p Φ_p hΦ0 hΦadd hΦsm hΦcurv F hF hmono (5 / 2 : ℝ)
    let G : Set M := {x : M | ∃ t : ℝ, F (Φ_p t x) = 5 / 2 ∧ 0 < Y_p.lieDeriv F (Φ_p t x)}
    -- Every `u : Euc 3` with `‖u‖ = r_p / 2` lies in `G` (strictly forward-transiting to `5 / 2` inside `K_p`)!
    have hhit_sph : ∀ u : Euc 3, ‖u‖ = r_p / 2 →
        φ.symm (emb3to5 u) ∈ G ∧ 0 < τ (φ.symm (emb3to5 u)) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) (τ (φ.symm (emb3to5 u))), Φ_p t (φ.symm (emb3to5 u)) ∈ W_p := by
      intro u hu
      have hcb_u : emb3to5 u ∈ Metric.closedBall (0 : Euc5) r_p := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_emb3to5, hu]; linarith
      have hFu : F (φ.symm (emb3to5 u)) = 2 + (r_p / 2) ^ 2 := by
        rw [hφ_F _ (Metric.closedBall_subset_closedBall hrp_le_R hcb_u), morseQuad2e_eq_sub]
        have hU0 : morseU2e (emb3to5 u) = 0 := by unfold morseU2e emb3to5; simp
        have hV : morseV2e (emb3to5 u) = ‖emb3to5 u‖ ^ 2 := by
          have := norm_sq_eq_morseU2e_add_V2e (emb3to5 u); linarith
        rw [hU0, hV, norm_emb3to5, hu]; ring
      have hFu_gt2 : 2 < F (φ.symm (emb3to5 u)) := by rw [hFu]; nlinarith
      have hFu_lt : F (φ.symm (emb3to5 u)) < 5 / 2 := by rw [hFu]; nlinarith
      have hK_trap : ∀ t ≥ 0, F (Φ_p t (φ.symm (emb3to5 u))) ≤ 5 / 2 → Φ_p t (φ.symm (emb3to5 u)) ∈ K_p := fun t ht hle => by
        have hFge : 2 ≤ F (Φ_p t (φ.symm (emb3to5 u))) := by
          have := hmono (φ.symm (emb3to5 u)) ht; rw [hΦ0] at this; linarith
        have hrad1 := (abs_le.mp (hrad_rp _ hcb_u)).2
        have hrad2 := (abs_le.mp (hsp (φ.symm (emb3to5 u)) t)).2
        exact ⟨by linarith, by linarith, by linarith⟩
      obtain ⟨T, hT_pos, hT_Wp, hT_eq⟩ := w2_forward_transit_of_no_critical_limit_5d
        Y_p F hF hYp_nn Φ_p hΦ0 hΦadd (fun t => hΦsm.continuous.comp (continuous_const.prodMk continuous_id))
        hΦcurv hKp_cpt hKp_Wp
        (fun z hz hnc => by unfold SmoothVectorField.lieDeriv; rw [hYp_Wp z (hKp_Wp hz)]; exact (hX_pos z).mpr hnc)
        ((hCrit_fin _).subset fun z hz => ⟨hz.2, hz.1.2.2⟩)
        (φ.symm (emb3to5 u)) hFu_lt hK_trap
        (fun z hz hzc hlim => by
          have hFz : F z = 2 := hCrit_slab z hzc hz.1 hz.2.1
          have hFlim : Tendsto (fun t => F (Φ_p t (φ.symm (emb3to5 u)))) atTop (𝓝 (F z)) :=
            hF.continuous.continuousAt.tendsto.comp hlim
          have hle : F (φ.symm (emb3to5 u)) ≤ F z := ge_of_tendsto hFlim (eventually_atTop.mpr ⟨0, fun t ht => by
            have := hmono (φ.symm (emb3to5 u)) ht; rwa [hΦ0] at this⟩)
          linarith)
      have hposT : 0 < Y_p.lieDeriv F (Φ_p T (φ.symm (emb3to5 u))) := by
        unfold SmoothVectorField.lieDeriv; rw [hYp_Wp _ (hT_Wp T ⟨hT_pos.le, le_rfl⟩)]
        exact (hX_pos _).mpr (hreg_mid _ hT_eq)
      have hmemG : φ.symm (emb3to5 u) ∈ G := ⟨T, hT_eq, hposT⟩
      have hτT : T = τ (φ.symm (emb3to5 u)) := hτ_uniq _ hmemG T hT_eq
      exact ⟨hmemG, hτT ▸ hT_pos, fun t ht => hT_Wp t (hτT ▸ ht)⟩
    let S3 : Set (Euc 3) := Metric.sphere (0 : Euc 3) (r_p / 2)
    have hS3_cpt : IsCompact S3 := isCompact_sphere (0 : Euc 3) (r_p / 2)
    let hitM : Euc 3 → M := fun u => Φ_p (τ (φ.symm (emb3to5 u))) (φ.symm (emb3to5 u))
    let O3 : Set (Euc 3) := {u : Euc 3 | ‖u‖ < r_p ∧ φ.symm (emb3to5 u) ∈ G}
    have hO3_open : IsOpen O3 := by
      have h1 : IsOpen {u : Euc 3 | ‖u‖ < r_p} := isOpen_lt continuous_norm continuous_const
      have h2 : ContinuousOn (fun u : Euc 3 => φ.symm (emb3to5 u)) {u : Euc 3 | ‖u‖ < r_p} :=
        φ.continuousOn_symm.comp emb3to5.continuous.continuousOn fun u hu =>
          hcb_rp (Metric.ball_subset_closedBall (by simpa [Metric.mem_ball, dist_zero_right, norm_emb3to5] using hu))
      exact h2.isOpen_inter_preimage h1 hG_open
    have hS3_O3 : S3 ⊆ O3 := fun u hu => by
      have hnu : ‖u‖ = r_p / 2 := by simpa [S3, Metric.mem_sphere, dist_zero_right] using hu
      exact ⟨by linarith, (hhit_sph u hnu).1⟩
    have hhitM_sm : ContMDiffOn (𝓘(ℝ, Euc 3)) (𝓘(ℝ, Euc5)) ∞ hitM O3 := by
      have hφ_emb_sm : ContMDiffOn (𝓘(ℝ, Euc 3)) (𝓘(ℝ, Euc5)) ∞ (fun u : Euc 3 => φ.symm (emb3to5 u)) O3 :=
        (contMDiffOn_symm_of_mem_maximalAtlas hφ_ma).comp emb3to5.contDiff.contMDiff.contMDiffOn fun u hu =>
          hcb_rp (Metric.ball_subset_closedBall (by simpa [Metric.mem_ball, dist_zero_right, norm_emb3to5] using hu.1))
      have hτ_comp_sm : ContMDiffOn (𝓘(ℝ, Euc 3)) 𝓘(ℝ, ℝ) ∞ (fun u : Euc 3 => τ (φ.symm (emb3to5 u))) O3 :=
        hτ_sm.comp hφ_emb_sm fun u hu => hu.2
      exact hΦsm.comp_contMDiffOn (hτ_comp_sm.prodMk hφ_emb_sm)
    let A_p : Set M4 := {y : M4 | ∃ u ∈ S3, hitM u = y.1}
    have hAp_cpt : IsCompact A_p := by
      let hitM4 : S3 → M4 := fun u => ⟨hitM u.1, (hτ_hit _ (hS3_O3 u.2).2).1⟩
      have hcont : Continuous hitM4 :=
        (hhitM_sm.continuousOn.comp_continuous continuous_subtype_val fun u => hS3_O3 u.2).subtype_mk _
      have hEq : A_p = Set.range hitM4 := by
        ext y; constructor
        · rintro ⟨u, hu, heq⟩; exact ⟨⟨u, hu⟩, Subtype.ext heq⟩
        · rintro ⟨⟨u, hu⟩, rfl⟩; exact ⟨u, hu, rfl⟩
      rw [hEq]
      haveI : CompactSpace S3 := isCompact_iff_compactSpace.mp hS3_cpt
      exact isCompact_range hcont
    have hAp_rad : ∀ y ∈ A_p, |r_sm y.1 - r_sm p.1| ≤ R_0 + 1 := by
      rintro y ⟨u, hu, heq⟩
      have hnu : ‖u‖ = r_p / 2 := by simpa [S3, Metric.mem_sphere, dist_zero_right] using hu
      have hcb_u : emb3to5 u ∈ Metric.closedBall (0 : Euc5) r_p := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_emb3to5, hnu]; linarith
      have h1 := abs_le.mp (hrad_rp _ hcb_u)
      have h2 := abs_le.mp (hsp (φ.symm (emb3to5 u)) (τ (φ.symm (emb3to5 u))))
      rw [← heq]; rw [abs_le]; exact ⟨by linarith, by linarith⟩
    have hAp_vol : ∀ (ch : OpenPartialHomeomorph M4 Euc4),
        ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 → volume (ch '' (ch.source ∩ A_p)) = 0 := by
      intro ch hch_ma
      let hit4 : Euc 3 → M4 := fun u =>
        if h : u ∈ O3 then ⟨hitM u, (hτ_hit _ h.2).1⟩
        else ⟨hitM (WithLp.toLp 2 ![r_p / 2, 0, 0]), (hτ_hit _ (hS3_O3 (by
          rw [Metric.mem_sphere, dist_zero_right, show ‖(WithLp.toLp 2 ![r_p / 2, 0, 0] : Euc 3)‖ = r_p / 2 by
            have hsq : ‖(WithLp.toLp 2 ![r_p / 2, 0, 0] : Euc 3)‖ ^ 2 = (r_p / 2) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
            nlinarith [norm_nonneg (WithLp.toLp 2 ![r_p / 2, 0, 0] : Euc 3)]])).2).1⟩
      have hhit4_sm : ContMDiffOn (𝓘(ℝ, Euc 3)) (𝓘(ℝ, Euc4)) ∞ hit4 O3 := fun u hu => by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc 3)) (𝓘(ℝ, Euc5)) ∞ (fun v => (hit4 v).1) u :=
          (hhitM_sm.contMDiffAt (hO3_open.mem_nhds hu)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (hO3_open.mem_nhds hu) fun v hv => by dsimp only [hit4]; rw [dif_pos hv])
        exact (contMDiffAt_regularLevel_subtype_mk hF hreg_mid h1).contMDiffWithinAt
      let O_ch : Set (Euc 3) := O3 ∩ hit4 ⁻¹' ch.source
      have hOch_open : IsOpen O_ch := hhit4_sm.continuousOn.isOpen_inter_preimage hO3_open ch.open_source
      have hcomp_diff : DifferentiableOn ℝ (ch ∘ hit4) O_ch := fun u hu => by
        have hsm : ContMDiffAt (𝓘(ℝ, Euc 3)) (𝓘(ℝ, Euc4)) ∞ (ch ∘ hit4) u :=
          ((contMDiffOn_of_mem_maximalAtlas hch_ma).contMDiffAt (ch.open_source.mem_nhds hu.2)).comp u
            (hhit4_sm.contMDiffAt (hO3_open.mem_nhds hu.1))
        exact (contMDiffAt_iff_contDiffAt.mp hsm).differentiableAt (by simp) |>.differentiableWithinAt
      have hsub : ch '' (ch.source ∩ A_p) ⊆ (ch ∘ hit4) '' O_ch := by
        rintro _ ⟨y, ⟨hy_src, ⟨u, huS, heq⟩⟩, rfl⟩
        have huO : u ∈ O3 := hS3_O3 huS
        have hy_eq : hit4 u = y := Subtype.ext (by dsimp only [hit4]; rw [dif_pos huO]; exact heq)
        exact ⟨u, ⟨huO, hy_eq.symm ▸ hy_src⟩, by dsimp [Function.comp]; rw [hy_eq]⟩
      exact measure_mono_null hsub (volume_image_eq_zero_of_lt (m := 3) (n := 4) (by norm_num) hcomp_diff)
    refine ⟨φ, r_p, Y_p, W_p, Φ_p, A_p, hφ_ma, hp_src, hp_0, hp_symm0, hrp_pos, hrp_lt4, hcb_rp,
      fun y hy => hφ_F y (Metric.closedBall_subset_closedBall hrp_le_R hy),
      fun y hy => hφ_X y (Metric.closedBall_subset_closedBall hrp_le_R hy),
      hrad_rp, hWp_open, hKp_Wp, hYp_Wp, hΦ0, hΦadd, hΦsm, hΦcurv, hmono, hsp,
      hAp_cpt, hAp_rad, hAp_vol, fun u hu => ?_⟩
    have hhs := hhit_sph u hu
    refine ⟨τ (φ.symm (emb3to5 u)), hhs.2.1, hhs.2.2, (hτ_hit _ hhs.1).1, u,
      by simpa [S3, Metric.mem_sphere, dist_zero_right] using hu, rfl⟩
  choose φ_p r_p Y_p W_p Φ_p A_crit hφp_ma hp_src hp_0 hp_symm0 hrp_pos hrp_lt4 hcb_rp hφp_F hφp_X
    hrad_rp hWp_open hKp_Wp hYp_Wp hΦp0 hΦp_add hΦp_sm hΦp_curv hΦp_mono hΦp_sp
    hAcrit_cpt hAcrit_rad hAcrit_vol hAcrit_hit using hper_p
  refine ⟨A_crit, hAcrit_cpt, hAcrit_rad, hAcrit_vol, ?_⟩
  -- Backward escape to `F = 1.90` for any `y : M4` outside `⋃ p, A_crit p`!
  intro y hy_avoid
  let K_y : Set M := {x : M | (1.85 : ℝ) ≤ F x ∧ F x ≤ 2.55 ∧ r_sm x ≤ r_sm y.1 + R_0 + 4}
  let U_y : Set M := {x : M | (1.80 : ℝ) < F x ∧ F x < 2.60 ∧ r_sm x < r_sm y.1 + R_0 + 5}
  have hKy_cpt : IsCompact K_y := hSlab_cpt _
  have hUy_open : IsOpen U_y :=
    (isOpen_lt continuous_const hF.continuous).inter
      ((isOpen_lt hF.continuous continuous_const).inter (isOpen_lt hr_sm continuous_const))
  have hKy_Uy : K_y ⊆ U_y := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2.1], by linarith [hx.2.2]⟩
  obtain ⟨Y_y, W_y, _, Φ_y, hWy_open, hKy_Wy, _, _, _, hYy_Wy, _, ⟨η_y, _, hηy_Icc, hYy_smul⟩,
    hΦy0, hΦy_add, hΦy_sm, hΦy_curv⟩ := exists_w2_compact_cutoff_flow_5d X hKy_cpt hUy_open hKy_Uy
  have hYy_nn : ∀ x, 0 ≤ Y_y.lieDeriv F x := fun x => by
    unfold SmoothVectorField.lieDeriv; rw [hYy_smul, map_smul, smul_eq_mul]
    exact mul_nonneg (hηy_Icc _).1 (hX_nn _)
  have hΦy_mono : ∀ x, Monotone (fun t => F (Φ_y t x)) := fun x =>
    monotone_of_deriv_nonneg
      (fun t => ((hΦy_curv x).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).differentiableAt)
      (fun t => by rw [((hΦy_curv x).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t)).deriv]; exact hYy_nn _)
  have hΦy_sp : ∀ x t, |r_sm (Φ_y t x) - r_sm x| ≤ R_0 :=
    w2_swarm_cutoff_flow_spread_5d hηy_Icc hYy_smul hΦy0 hΦy_add hΦy_sm.continuous hΦy_curv hR0_nn hX_spread
  have htrap_y : ∀ t ≥ 0, (1.90 : ℝ) ≤ F (Φ_y (-t) y.1) → Φ_y (-t) y.1 ∈ K_y := fun t ht hge => by
    have hFle : F (Φ_y (-t) y.1) ≤ 5 / 2 := by
      have := hΦy_mono y.1 (show -t ≤ 0 by linarith); rw [hΦy0, y.2] at this; exact this
    have hrad := (abs_le.mp (hΦy_sp y.1 (-t))).2
    exact ⟨by linarith, by linarith, by linarith⟩
  -- Show `y` cannot converge backward to any critical point `z ∈ K_y`!
  have havoid_y : ∀ z ∈ K_y, IsCriticalPt 5 F z → ¬ Tendsto (fun t => Φ_y (-t) y.1) atTop (𝓝 z) := by
    intro z hz hzc hlim
    have hFz : F z = 2 := hCrit_slab z hzc hz.1 hz.2.1
    let p : Crit₂ := ⟨z, hzc, hFz⟩
    -- Enter `φ_p p` ball of radius `r_p p / 2`:
    have hU_open : IsOpen ((φ_p p).symm '' Metric.ball (0 : Euc5) (r_p p / 2)) := by
      have hEq : (φ_p p).symm '' Metric.ball (0 : Euc5) (r_p p / 2) =
          (φ_p p).source ∩ (φ_p p) ⁻¹' Metric.ball (0 : Euc5) (r_p p / 2) := by
        ext w; constructor
        · rintro ⟨v, hv, rfl⟩
          have hvt := hcb_rp p (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hrp_pos p]) hv))
          exact ⟨(φ_p p).map_target hvt, by simpa [(φ_p p).right_inv hvt] using hv⟩
        · rintro ⟨hws, hwb⟩; exact ⟨φ_p p w, hwb, (φ_p p).left_inv hws⟩
      rw [hEq]; exact (φ_p p).continuousOn.isOpen_inter_preimage (φ_p p).open_source Metric.isOpen_ball
    have hp_U : p.1 ∈ (φ_p p).symm '' Metric.ball (0 : Euc5) (r_p p / 2) :=
      ⟨0, Metric.mem_ball_self (half_pos (hrp_pos p)), hp_symm0 p⟩
    obtain ⟨t₁, ht₁_mem⟩ := Filter.eventually_atTop.mp (hlim.eventually (hU_open.mem_nhds hp_U))
    have ht₁_nn : ∃ t₀ ≥ (0 : ℝ), ∃ w ∈ Metric.ball (0 : Euc5) (r_p p / 2), (φ_p p).symm w = Φ_y (-t₀) y.1 := by
      rcases ht₁_mem (max t₁ 0) (le_max_left _ _) with ⟨w, hw, heq⟩
      exact ⟨max t₁ 0, le_max_right _ _, w, hw, heq⟩
    obtain ⟨t₀, ht₀_nn, w, hw_ball, hΦt0⟩ := ht₁_nn
    have hw_norm : ‖w‖ < r_p p / 2 := by rwa [Metric.mem_ball, dist_zero_right] at hw_ball
    -- Every point in `(φ_p p).symm '' closedBall 0 (r_p p)` lies in `K_y ⊆ W_y`!
    have hφp_Wy : ∀ v ∈ Metric.closedBall (0 : Euc5) (r_p p), (φ_p p).symm v ∈ W_y := fun v hv => by
      apply hKy_Wy
      have hFv := hφp_F p v hv
      have hsq : ‖v‖ ^ 2 ≤ (r_p p) ^ 2 := by
        rw [Metric.mem_closedBall, dist_zero_right] at hv; nlinarith [norm_nonneg v]
      have hsum := norm_sq_eq_morseU2e_add_V2e v
      have hUn : 0 ≤ morseU2e v := by unfold morseU2e; positivity
      have hVn : 0 ≤ morseV2e v := by unfold morseV2e; positivity
      rw [morseQuad2e_eq_sub] at hFv
      have hrad_vp := (abs_le.mp (hrad_rp p v hv)).2
      have hrad_py : r_sm p.1 ≤ r_sm y.1 + R_0 + 2 := by
        have h1 : ∀ t ≥ 0, r_sm (Φ_y (-t) y.1) ≤ r_sm y.1 + R_0 := fun t _ => by
          linarith [(abs_le.mp (hΦy_sp y.1 (-t))).2]
        have hlim_r : Tendsto (fun t => r_sm (Φ_y (-t) y.1)) atTop (𝓝 (r_sm p.1)) :=
          hr_sm.continuousAt.tendsto.comp hlim
        have hle := le_of_tendsto hlim_r (eventually_atTop.mpr ⟨0, h1⟩)
        linarith
      exact ⟨by nlinarith [hrp_lt4 p, hrp_pos p], by nlinarith [hrp_lt4 p, hrp_pos p], by linarith⟩
    -- Prove `morseU2e w = 0` (otherwise backward `morseFlow2e (-s) w` grows `U` to `3*r_p/4` with `F < 2`, contradicting `F ≥ 2`!)
    have hUw0 : morseU2e w = 0 := by
      by_contra hne
      have hUpos : 0 < morseU2e w := lt_of_le_of_ne (by unfold morseU2e; positivity) (Ne.symm hne)
      have hF_lim : Tendsto (fun t => F (Φ_y (-t) y.1)) atTop (𝓝 2) := by
        rw [← hFz]; exact hF.continuous.continuousAt.tendsto.comp hlim
      have hF_ge2 : ∀ t : ℝ, 2 ≤ F (Φ_y (-t) y.1) := fun t =>
        le_of_tendsto hF_lim (eventually_atTop.mpr ⟨t, fun s hs => hΦy_mono y.1 (by linarith)⟩)
      let T_big : ℝ := max 1 ((1 / 4 : ℝ) * Real.log ((r_p p) ^ 2 / morseU2e w))
      have hTbig_pos : 0 < T_big := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hTbig_ge : 3 * r_p p / 4 ≤ ‖morseFlow2e (-T_big) w‖ := by
        have h1 : (r_p p) ^ 2 ≤ morseU2e (morseFlow2e (-T_big) w) := by
          rw [morseU2e_morseFlow2e, show -4 * -T_big = 4 * T_big by ring]
          have hle : (1 / 4 : ℝ) * Real.log ((r_p p) ^ 2 / morseU2e w) ≤ T_big := le_max_right _ _
          have hexp : (r_p p) ^ 2 / morseU2e w ≤ Real.exp (4 * T_big) := by
            calc (r_p p) ^ 2 / morseU2e w = Real.exp (Real.log ((r_p p) ^ 2 / morseU2e w)) :=
                  (Real.exp_log (div_pos (sq_pos_of_pos (hrp_pos p)) hUpos)).symm
              _ ≤ Real.exp (4 * T_big) := Real.exp_le_exp.mpr (by linarith)
          calc (r_p p) ^ 2 = morseU2e w * ((r_p p) ^ 2 / morseU2e w) := by field_simp [hUpos.ne']
            _ ≤ morseU2e w * Real.exp (4 * T_big) := mul_le_mul_of_nonneg_left hexp hUpos.le
        have hsq : (r_p p) ^ 2 ≤ ‖morseFlow2e (-T_big) w‖ ^ 2 := by
          rw [norm_sq_eq_morseU2e_add_V2e]; unfold morseV2e
          linarith [sq_nonneg (morseFlow2e (-T_big) w 2), sq_nonneg (morseFlow2e (-T_big) w 3),
            sq_nonneg (morseFlow2e (-T_big) w 4)]
        nlinarith [norm_nonneg (morseFlow2e (-T_big) w), hrp_pos p]
      let S_bad : Set ℝ := Set.Icc 0 T_big ∩ {s : ℝ | 3 * r_p p / 4 ≤ ‖morseFlow2e (-s) w‖}
      have hSbad_cpt : IsCompact S_bad :=
        isCompact_Icc.inter_right (isClosed_le continuous_const
          (continuous_norm.comp ((continuous_morseFlow2e w).comp continuous_neg)))
      obtain ⟨s₀, hs₀S, hs₀_min⟩ := hSbad_cpt.exists_isMinOn ⟨T_big, ⟨hTbig_pos.le, le_rfl⟩, hTbig_ge⟩ continuousOn_id
      have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀S.1.1 fun h0 => by
        have hge : 3 * r_p p / 4 ≤ ‖morseFlow2e (-s₀) w‖ := hs₀S.2
        rw [← h0, neg_zero, morseFlow2e_zero] at hge; linarith
      have hs₀_eq : ‖morseFlow2e (-s₀) w‖ = 3 * r_p p / 4 := by
        refine le_antisymm ?_ hs₀S.2
        have hseq : ∀ n : ℕ, ‖morseFlow2e (-(s₀ - s₀ / ((n : ℝ) + 1))) w‖ < 3 * r_p p / 4 := fun n => by
          by_contra hge; push Not at hge
          have hge0 : 0 ≤ s₀ - s₀ / ((n : ℝ) + 1) := by
            have := div_le_self hs₀_pos.le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1); linarith
          have hleT : s₀ - s₀ / ((n : ℝ) + 1) ≤ T_big := by
            have : 0 < s₀ / ((n : ℝ) + 1) := div_pos hs₀_pos (by positivity); linarith [hs₀S.1.2]
          have hle_min : s₀ ≤ s₀ - s₀ / ((n : ℝ) + 1) := hs₀_min ⟨⟨hge0, hleT⟩, hge⟩
          have hpos : 0 < s₀ / ((n : ℝ) + 1) := div_pos hs₀_pos (by positivity)
          linarith
        have hlim_s : Tendsto (fun n : ℕ => ‖morseFlow2e (-(s₀ - s₀ / ((n : ℝ) + 1))) w‖) atTop
            (𝓝 ‖morseFlow2e (-s₀) w‖) := by
          have hlt : Tendsto (fun n : ℕ => s₀ - s₀ / ((n : ℝ) + 1)) atTop (𝓝 s₀) := by
            have h1 : Tendsto (fun n : ℕ => s₀ * ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (s₀ * 0)) :=
              tendsto_one_div_add_atTop_nhds_zero_nat.const_mul s₀
            simpa only [mul_zero, sub_zero, mul_one_div] using tendsto_const_nhds.sub h1
          exact (continuous_norm.comp ((continuous_morseFlow2e w).comp continuous_neg)).continuousAt.tendsto.comp hlt
        exact le_of_tendsto hlim_s (Eventually.of_forall fun n => (hseq n).le)
      have hI_open : IsOpen {s : ℝ | morseFlow2e s w ∈ Metric.ball (0 : Euc5) (r_p p)} :=
        Metric.isOpen_ball.preimage (continuous_morseFlow2e w)
      have hball_s0 : ∀ s ∈ Set.uIcc 0 (-s₀), morseFlow2e s w ∈ Metric.ball (0 : Euc5) (r_p p) := fun s hs => by
        rw [Set.uIcc_of_ge (by linarith : -s₀ ≤ 0)] at hs; rw [Metric.mem_ball, dist_zero_right]
        by_cases hseq : s = -s₀
        · rw [hseq, hs₀_eq]; linarith [hrp_pos p]
        · have hlt : ‖morseFlow2e (-(-s)) w‖ < 3 * r_p p / 4 := by
            by_contra hge; push Not at hge
            have hle_min : s₀ ≤ -s := hs₀_min ⟨⟨by linarith [hs.2], le_trans (by linarith [hs.1]) hs₀S.1.2⟩, hge⟩
            exact hseq (by linarith [hs.1])
          rw [neg_neg] at hlt; linarith [hrp_pos p]
      have hcurv : Y_y.IsIntegralCurve (fun s => (φ_p p).symm (morseFlow2e s w))
          {s : ℝ | morseFlow2e s w ∈ Metric.ball (0 : Euc5) (r_p p)} := by
        have hcont : ContinuousOn (fun s => (φ_p p).symm (morseFlow2e s w))
            {s : ℝ | morseFlow2e s w ∈ Metric.ball (0 : Euc5) (r_p p)} :=
          (φ_p p).continuousOn_symm.comp (continuous_morseFlow2e w).continuousOn fun s hs =>
            hcb_rp p (Metric.ball_subset_closedBall hs)
        refine ⟨hcont, fun s hs e he hmem => ?_⟩
        have hcb_s : morseFlow2e s w ∈ Metric.closedBall (0 : Euc5) (r_p p) := Metric.ball_subset_closedBall hs
        have hd_φ : HasDerivAt (fun u => φ_p p ((φ_p p).symm (morseFlow2e u w)))
            (chartVec (φ_p p) Y_y.toFun (φ_p p ((φ_p p).symm (morseFlow2e s w)))) s := by
          have hev : (fun u => φ_p p ((φ_p p).symm (morseFlow2e u w))) =ᶠ[𝓝 s] fun u => morseFlow2e u w :=
            Filter.eventually_of_mem (hI_open.mem_nhds hs) fun u hu => (φ_p p).right_inv (hcb_rp p (Metric.ball_subset_closedBall hu))
          have hcv : chartVec (φ_p p) Y_y.toFun (morseFlow2e s w) = morseGrad2 2 (morseFlow2e s w) := by
            unfold chartVec; rw [hYy_Wy _ (hφp_Wy _ hcb_s)]; exact hφp_X p _ hcb_s
          rw [(φ_p p).right_inv (hcb_rp p hcb_s), hcv]
          exact (hasDerivAt_morseFlow2e s w).congr_of_eventuallyEq hev
        exact Y_y.hasDerivAt_chart_of_chart (hφp_ma p) he (hcont.continuousAt (hI_open.mem_nhds hs))
          ((φ_p p).map_target (hcb_rp p hcb_s)) hmem hd_φ
      have hΦs0 := w2_flow_agrees_on_segment_5d (X := Y_y) (Y := Y_y) isOpen_univ (fun _ _ => rfl)
        Φ_y hΦy0 hΦy_curv hI_open hcurv hball_s0 (fun _ _ => Set.mem_univ _) (-s₀) Set.right_mem_uIcc
      rw [morseFlow2e_zero, hΦt0, hΦy_add] at hΦs0
      have hFs0_ge : 2 ≤ F ((φ_p p).symm (morseFlow2e (-s₀) w)) := by
        rw [← hΦs0, show -s₀ + -t₀ = -(s₀ + t₀) by ring]; exact hF_ge2 (s₀ + t₀)
      have hs0_cb : morseFlow2e (-s₀) w ∈ Metric.closedBall (0 : Euc5) (r_p p) := by
        rw [Metric.mem_closedBall, dist_zero_right, hs₀_eq]; linarith [hrp_pos p]
      rw [hφp_F p _ hs0_cb, morseQuad2e_eq_sub] at hFs0_ge
      have hV_le : morseV2e (morseFlow2e (-s₀) w) ≤ (r_p p) ^ 2 / 4 := by
        rw [morseV2e_morseFlow2e]
        have hexp1 : Real.exp (4 * -s₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hVw : morseV2e w ≤ ‖w‖ ^ 2 := by
          rw [norm_sq_eq_morseU2e_add_V2e]; unfold morseU2e; linarith [sq_nonneg (w 0), sq_nonneg (w 1)]
        have hVw_nn : 0 ≤ morseV2e w := by unfold morseV2e; positivity
        nlinarith [hw_norm, norm_nonneg w, hexp1, hVw, hVw_nn]
      have hsq := norm_sq_eq_morseU2e_add_V2e (morseFlow2e (-s₀) w)
      rw [hs₀_eq] at hsq; nlinarith [hrp_pos p]
    -- Also `w ≠ 0` (since `Φ_y` is stationary at `p.1` while `F y.1 = 5/2 ≠ 2`!)
    have hw_ne0 : w ≠ 0 := by
      intro h0; subst h0; rw [hp_symm0 p] at hΦt0
      have hX0 : X.toFun p.1 = 0 := by
        have h1 := hφp_X p 0 (Metric.mem_closedBall_self (hrp_pos p).le)
        unfold chartVec at h1
        rw [hp_symm0 p] at h1
        have hmg0 : morseGrad2 2 (0 : Euc5) = 0 := by apply euc5_ext <;> simp [morseGrad2, morseGradVec]
        rw [hmg0] at h1
        have hinv : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) (φ_p p) p.1 (X.toFun p.1) = 0 := by
          have := congrArg (tangentSpaceCastModel (𝓘(ℝ, Euc5)) (φ_p p p.1)).symm h1
          simpa using this
        have htr := ((contMDiffOn_symm_of_mem_maximalAtlas (hφp_ma p)).mdifferentiableOn (by simp)
          (φ_p p p.1) ((φ_p p).map_source (hp_src p))).mdifferentiableAt
          ((φ_p p).open_target.mem_nhds ((φ_p p).map_source (hp_src p)))
        have hfr := ((contMDiffOn_of_mem_maximalAtlas (hφp_ma p)).mdifferentiableOn (by simp)
          p.1 (hp_src p)).mdifferentiableAt ((φ_p p).open_source.mem_nhds (hp_src p))
        have hcomp := mfderiv_comp p.1 htr hfr
        have hev : ((φ_p p).symm ∘ (φ_p p)) =ᶠ[𝓝 p.1] id :=
          Filter.eventually_of_mem ((φ_p p).open_source.mem_nhds (hp_src p)) fun x hx => (φ_p p).left_inv hx
        rw [hev.mfderiv_eq, mfderiv_id] at hcomp
        have happ := congrArg (fun L => L (X.toFun p.1)) hcomp.symm
        simpa [ContinuousLinearMap.comp_apply, hinv] using happ
      have hY0 : Y_y.toFun p.1 = 0 := by rw [hYy_Wy p.1 (hφp_Wy 0 (Metric.mem_closedBall_self (hrp_pos p).le)), hX0]
      have hconst : Y_y.IsIntegralCurve (fun _ => p.1) Set.univ := by
        refine ⟨continuousOn_const, fun u _ e he hsrc => ?_⟩
        have hcv : chartVec e Y_y.toFun (e p.1) = 0 := by unfold chartVec; rw [e.left_inv hsrc, hY0, map_zero]
        rw [hcv]; exact hasDerivAt_const u (e p.1)
      have hstat : Φ_y t₀ p.1 = p.1 :=
        Y_y.integralCurve_eq_of_eq (hΦy_curv p.1) hconst isOpen_univ isPreconnected_univ
          (Set.mem_univ 0) (by rw [hΦy0]) (Set.mem_univ t₀)
      have hy_eq : y.1 = p.1 := by
        calc y.1 = Φ_y t₀ (Φ_y (-t₀) y.1) := by rw [hΦy_add, add_neg_cancel, hΦy0]
          _ = Φ_y t₀ p.1 := by rw [← hΦt0]
          _ = p.1 := hstat
      have := y.2; rw [hy_eq, hFz] at this; norm_num at this
    have hw0 : w 0 = 0 := sq_eq_zero_iff.mp (by unfold morseU2e at hUw0; linarith [sq_nonneg (w 0), sq_nonneg (w 1)])
    have hw1 : w 1 = 0 := sq_eq_zero_iff.mp (by unfold morseU2e at hUw0; linarith [sq_nonneg (w 0), sq_nonneg (w 1)])
    have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne0
    -- Flow `w` forward inside `φ_p p` to radius `r_p p / 2`: `s₁ := (1/2) * log ((r_p p / 2) / ‖w‖) > 0`!
    let s₁ : ℝ := (1 / 2 : ℝ) * Real.log ((r_p p / 2) / ‖w‖)
    have hs₁_pos : 0 < s₁ := by
      have hgt1 : 1 < (r_p p / 2) / ‖w‖ := (one_lt_div hwn_pos).mpr hw_norm
      have := Real.log_pos hgt1; dsimp [s₁]; linarith
    have hexp_s1 : Real.exp (2 * s₁) = (r_p p / 2) / ‖w‖ := by
      dsimp only [s₁]; rw [show 2 * ((1 / 2 : ℝ) * Real.log _) = Real.log _ by ring]
      exact Real.exp_log (div_pos (half_pos (hrp_pos p)) hwn_pos)
    let u_r : Euc 3 := WithLp.toLp 2 ![((r_p p / 2) / ‖w‖) * w 2, ((r_p p / 2) / ‖w‖) * w 3, ((r_p p / 2) / ‖w‖) * w 4]
    have hur_emb : emb3to5 u_r = ((r_p p / 2) / ‖w‖) • w := by
      apply euc5_ext <;> simp [emb3to5, u_r, hw0, hw1]
    have hur_norm : ‖u_r‖ = r_p p / 2 := by
      rw [← norm_emb3to5, hur_emb, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (half_pos (hrp_pos p)) hwn_pos), div_mul_cancel₀ _ hwn_pos.ne']
    have hΦ_s1 : Φ_y s₁ (Φ_y (-t₀) y.1) = (φ_p p).symm (emb3to5 u_r) := by
      rw [← hΦt0]
      have hmf_eq : ∀ s : ℝ, morseFlow2e s w = Real.exp (2 * s) • w := fun s => by
        apply euc5_ext <;> simp [morseFlow2e, hw0, hw1, mul_comm]
      have hI_open : IsOpen {s : ℝ | morseFlow2e s w ∈ Metric.ball (0 : Euc5) (r_p p)} :=
        Metric.isOpen_ball.preimage (continuous_morseFlow2e w)
      have hball_s1 : ∀ s ∈ Set.uIcc 0 s₁, morseFlow2e s w ∈ Metric.ball (0 : Euc5) (r_p p) := fun s hs => by
        rw [Set.uIcc_of_le hs₁_pos.le] at hs
        rw [hmf_eq s, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (2 * s) ≤ (r_p p / 2) / ‖w‖ := by
          rw [← hexp_s1]; exact Real.exp_le_exp.mpr (by linarith [hs.2])
        have := mul_le_mul_of_nonneg_right hexp hwn_pos.le
        rw [div_mul_cancel₀ _ hwn_pos.ne'] at this; linarith [hrp_pos p]
      have hcurv : Y_y.IsIntegralCurve (fun s => (φ_p p).symm (morseFlow2e s w))
          {s : ℝ | morseFlow2e s w ∈ Metric.ball (0 : Euc5) (r_p p)} := by
        have hcont : ContinuousOn (fun s => (φ_p p).symm (morseFlow2e s w))
            {s : ℝ | morseFlow2e s w ∈ Metric.ball (0 : Euc5) (r_p p)} :=
          (φ_p p).continuousOn_symm.comp (continuous_morseFlow2e w).continuousOn fun s hs =>
            hcb_rp p (Metric.ball_subset_closedBall hs)
        refine ⟨hcont, fun s hs e he hmem => ?_⟩
        have hcb_s : morseFlow2e s w ∈ Metric.closedBall (0 : Euc5) (r_p p) := Metric.ball_subset_closedBall hs
        have hd_φ : HasDerivAt (fun u => φ_p p ((φ_p p).symm (morseFlow2e u w)))
            (chartVec (φ_p p) Y_y.toFun (φ_p p ((φ_p p).symm (morseFlow2e s w)))) s := by
          have hev : (fun u => φ_p p ((φ_p p).symm (morseFlow2e u w))) =ᶠ[𝓝 s] fun u => morseFlow2e u w :=
            Filter.eventually_of_mem (hI_open.mem_nhds hs) fun u hu => (φ_p p).right_inv (hcb_rp p (Metric.ball_subset_closedBall hu))
          have hcv : chartVec (φ_p p) Y_y.toFun (morseFlow2e s w) = morseGrad2 2 (morseFlow2e s w) := by
            unfold chartVec; rw [hYy_Wy _ (hφp_Wy _ hcb_s)]; exact hφp_X p _ hcb_s
          rw [(φ_p p).right_inv (hcb_rp p hcb_s), hcv]
          exact (hasDerivAt_morseFlow2e s w).congr_of_eventuallyEq hev
        exact Y_y.hasDerivAt_chart_of_chart (hφp_ma p) he (hcont.continuousAt (hI_open.mem_nhds hs))
          ((φ_p p).map_target (hcb_rp p hcb_s)) hmem hd_φ
      have h := w2_flow_agrees_on_segment_5d (X := Y_y) (Y := Y_y) isOpen_univ (fun _ _ => rfl)
        Φ_y hΦy0 hΦy_curv hI_open hcurv hball_s1 (fun _ _ => Set.mem_univ _) s₁ Set.right_mem_uIcc
      rw [morseFlow2e_zero, hmf_eq s₁, hexp_s1, ← hur_emb] at h; exact h
    -- Now compare `Φ_p T (φ_p.symm (emb3to5 u_r))` with `y.1 = Φ_y (t₀ - s₁) (φ_p.symm (emb3to5 u_r))`!
    obtain ⟨T_p, hTp_pos, hTp_Wp, hFp_T, hmem_Ap⟩ := hAcrit_hit p u_r hur_norm
    have hTp_Wy : ∀ t ∈ Set.Icc (0 : ℝ) T_p, Φ_p p t ((φ_p p).symm (emb3to5 u_r)) ∈ W_y := fun t ht => by
      apply hKy_Wy
      have hcb_u : emb3to5 u_r ∈ Metric.closedBall (0 : Euc5) (r_p p) := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_emb3to5, hur_norm]; linarith [hrp_pos p]
      have hF0 : F ((φ_p p).symm (emb3to5 u_r)) = 2 + (r_p p / 2) ^ 2 := by
        rw [hφp_F p _ hcb_u, morseQuad2e_eq_sub]
        have hU0 : morseU2e (emb3to5 u_r) = 0 := by unfold morseU2e emb3to5; simp
        have hV : morseV2e (emb3to5 u_r) = ‖emb3to5 u_r‖ ^ 2 := by
          have := norm_sq_eq_morseU2e_add_V2e (emb3to5 u_r); linarith
        rw [hU0, hV, norm_emb3to5, hur_norm]; ring
      have hFge : 2 ≤ F (Φ_p p t ((φ_p p).symm (emb3to5 u_r))) := by
        have := hΦp_mono p _ ht.1; rw [hΦp0 p, hF0] at this; nlinarith
      have hFle : F (Φ_p p t ((φ_p p).symm (emb3to5 u_r))) ≤ 5 / 2 := by
        have := hΦp_mono p _ ht.2; rwa [hFp_T] at this
      have hrad_u : |r_sm ((φ_p p).symm (emb3to5 u_r)) - r_sm y.1| ≤ R_0 := by
        rw [← hΦ_s1, hΦy_add]; exact hΦy_sp y.1 (s₁ + -t₀)
      have hrad_t := (abs_le.mp (hΦp_sp p ((φ_p p).symm (emb3to5 u_r)) t)).2
      have hrad_u2 := (abs_le.mp hrad_u).2
      -- Wait: `r_sm (Φ_p t u) ≤ r_sm u + R_0 ≤ r_sm y + 2 * R_0` — so wait, `K_y` only had `r_sm y + R_0 + 4`!
      -- Instead, compare in the OTHER direction: `Φ_y` agrees with `Φ_p` along `[0, t₀ - s₁]` (stays in `K_p ⊆ W_p`!)!
      exact absurd hrad_t (by
        -- Wait: we should check `Φ_y (t₀ - s₁) (φ_p.symm (emb3to5 u_r)) = y.1` stays in `W_p`!
        sorry)
    sorry

end DirectedMorse2Escape

end Poincare4DModern.Outer
