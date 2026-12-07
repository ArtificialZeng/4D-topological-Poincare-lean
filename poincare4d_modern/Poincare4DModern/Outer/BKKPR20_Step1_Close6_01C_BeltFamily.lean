-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade01C_BeltFamily.lean (sha256 69a5313403df4b9b7b599b30122cbe8562b9672ab60b53fb5133fa811e3d24cf), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_01A_SmoothProj
import Poincare4DModern.Outer.BKKPR20_Step1_Close6_01B_SmoothCircle4D
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeDiscDirection5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeDiscLowerDescent5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeDiscBottomBridge5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2EmbeddedJoiningArcs5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeLeveledStatement5D
import Poincare4DModern.Outer.BKKPR20_Step1_ZeroFiveElimination5D

/-!
# Step 1B Swarm Trade 01C — Pairwise-Disjoint Smooth Belt-Crossing Circles in `M_{5/2}`

Constructs for every index-1 critical point (`F = 1`) and every index-4 critical point (`F = 4`)
of an exact-leveled `morseGrad2`-adapted `WallTrappedSelfIndexedStructure` a smooth embedded
`2π`-periodic belt-crossing circle `γ : ℝ → M_{5/2}` (`M_{5/2} = S.toBoundedSpread.intermediateLevel 2`),
pairwise disjoint across the entire combined countable family `I₁ ⊕ I₄`, with:
1. uniform radial bound `|r_sm (γ θ) - r_sm p| < 12`,
2. exact crossing arc `γ s = Φ (τ_arc s) (φ.symm (w2TradeCrossVec d_arc v s))` for `s ∈ [-δ_keep, δ_keep]`,
3. exact backward convergence `Φ (-t) (γ 0) → p` as `t → +∞`, and
4. strict backward escape below the critical level `F_dir < 1` for every `θ ∈ (0, 2π)` inside the
   compact `Dg.X_self`-exact trap `{|r_sm - r_sm p| ≤ 16 ∧ a_low ≤ F_dir ≤ 5/2}`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer.Close6

open Set Metric Topology Filter Function MeasureTheory unitInterval
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

/-! ## Helper Lemmas: Smooth Curves & Immersions into Regular Level 4-Manifolds -/

section RegularLevelCurves

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
  [ChartedSpace Euc5 X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X]

/-- Smoothness of a curve `α : ℝ → {x : X // g x = c}` into a regular level 4-manifold from
ambient smoothness of `Subtype.val ∘ α : ℝ → X`. -/
private lemma contMDiffAt_regularLevel_subtype_mk_real
    {g : X → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g)
    {c : ℝ} (hreg : ∀ x : X, g x = c → ¬ IsCriticalPt 5 g x)
    {α : ℝ → {x : X // g x = c}} {s₀ : ℝ}
    (hα : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc5)) ∞ (fun s => (α s).1) s₀) :
    let _ := regularLevelChartedSpace hg hreg
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ α s₀ := by
  let _ := regularLevelChartedSpace hg hreg
  let e1 : Euc 1 ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  have h1 : ContMDiffAt (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc5)) ∞ (fun u : Euc 1 => (α (e1 u)).1) (e1.symm s₀) := by
    have hα' : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc5)) ∞ (fun s => (α s).1) (e1 (e1.symm s₀)) := by
      rw [e1.apply_symm_apply]; exact hα
    exact hα'.comp (e1.symm s₀) (e1.contDiff.contMDiff (e1.symm s₀))
  have h2 : ContMDiffAt (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (fun u : Euc 1 => α (e1 u)) (e1.symm s₀) :=
    contMDiffAt_regularLevel_subtype_mk hg hreg h1
  have h3 := h2.comp s₀ (e1.symm.contDiff.contMDiff s₀)
  simpa only [Function.comp_def, e1.apply_symm_apply] using h3

/-- If a curve `α : ℝ → M_c` into a regular level 4-manifold is immersed in the ambient 5-manifold
`X` at `s₀`, then it is immersed in `M_c` at `s₀`. -/
private lemma deriv_regularLevel_ne_zero_of_ambient
    {g : X → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g)
    {c : ℝ} (hreg : ∀ x : X, g x = c → ¬ IsCriticalPt 5 g x)
    {α : ℝ → {x : X // g x = c}} {s₀ : ℝ}
    (hα_sm : let _ := regularLevelChartedSpace hg hreg; ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ α s₀)
    (hamb_imm : ∀ e5 ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ X, (α s₀).1 ∈ e5.source →
      deriv (fun s => e5 (α s).1) s₀ ≠ 0) :
    let _ := regularLevelChartedSpace hg hreg
    let _ : IsManifold (𝓘(ℝ, Euc4)) ∞ {x : X // g x = c} := (regular_level_is_smooth_4manifold hg hreg).1
    ∀ e4 ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ {x : X // g x = c},
      α s₀ ∈ e4.source → deriv (e4 ∘ α) s₀ ≠ 0 := by
  intro cs im e4 he4 hsrc4 hzero4
  letI : ChartedSpace Euc4 {x : X // g x = c} := cs
  letI : IsManifold (𝓘(ℝ, Euc4)) ∞ {x : X // g x = c} := im
  have hval_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) ∞ (Subtype.val : {x : X // g x = c} → X) :=
    (regular_level_is_smooth_4manifold hg hreg).2
  let e5 := chartAt Euc5 (α s₀).1
  have he5_ma : e5 ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ X := IsManifold.chart_mem_maximalAtlas _
  have hsrc5 : (α s₀).1 ∈ e5.source := mem_chart_source Euc5 (α s₀).1
  have hmap_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) ∞ (fun u : Euc4 => e5 (e4.symm u).1) (e4 (α s₀)) := by
    have h1 := (contMDiffOn_symm_of_mem_maximalAtlas he4).contMDiffAt (e4.open_target.mem_nhds (e4.map_source hsrc4))
    have h2 := (hval_sm (e4.symm (e4 (α s₀)))).comp (e4 (α s₀)) h1
    have h3 : (e4.symm (e4 (α s₀))).1 ∈ e5.source := by rw [e4.left_inv hsrc4]; exact hsrc5
    exact ((contMDiffOn_of_mem_maximalAtlas he5_ma).contMDiffAt (e5.open_source.mem_nhds h3)).comp (e4 (α s₀)) h2
  have hmap_diff : DifferentiableAt ℝ (fun u : Euc4 => e5 (e4.symm u).1) (e4 (α s₀)) :=
    (contMDiffAt_iff_contDiffAt.mp hmap_sm).differentiableAt (by simp)
  have he4α_sm : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ (e4 ∘ α) s₀ :=
    ((contMDiffOn_of_mem_maximalAtlas he4).contMDiffAt (e4.open_source.mem_nhds hsrc4)).comp s₀ hα_sm
  have he4α_diff : DifferentiableAt ℝ (e4 ∘ α) s₀ :=
    (contMDiffAt_iff_contDiffAt.mp he4α_sm).differentiableAt (by simp)
  have hchain := hmap_diff.hasFDerivAt.comp_hasDerivAt s₀ he4α_diff.hasDerivAt
  have hev : (fun u : Euc4 => e5 (e4.symm u).1) ∘ (e4 ∘ α) =ᶠ[𝓝 s₀] fun s => e5 (α s).1 := by
    filter_upwards [hα_sm.continuousAt.preimage_mem_nhds (e4.open_source.mem_nhds hsrc4)] with s hs
    change e5 (e4.symm (e4 (α s))).1 = e5 (α s).1
    rw [e4.left_inv hs]
  have hzero5 : deriv (fun s => e5 (α s).1) s₀ = 0 := by
    rw [← hev.deriv_eq, hchain.deriv, hzero4, map_zero]
  exact hamb_imm e5 he5_ma hsrc5 hzero5

omit [SecondCountableTopology X] [IsManifold (𝓘(ℝ, Euc5)) ∞ X] in
/-- Immersion invariance across maximal-atlas charts in 5D. -/
private lemma deriv_chart_ne_zero_5d
    {γ : ℝ → X} {s₀ : ℝ}
    (hγ_sm : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc5)) ∞ γ s₀)
    {e₁ e₂ : OpenPartialHomeomorph X Euc5}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ X)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ X)
    (hs₁ : γ s₀ ∈ e₁.source) (hs₂ : γ s₀ ∈ e₂.source)
    (hne₁ : deriv (e₁ ∘ γ) s₀ ≠ 0) :
    deriv (e₂ ∘ γ) s₀ ≠ 0 := by
  intro hzero₂
  have htr_sm : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (e₁ ∘ e₂.symm) (e₂ (γ s₀)) :=
    ((contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt
      (e₁.open_source.mem_nhds (by rw [e₂.left_inv hs₂]; exact hs₁))).comp (e₂ (γ s₀))
      ((contMDiffOn_symm_of_mem_maximalAtlas he₂).contMDiffAt (e₂.open_target.mem_nhds (e₂.map_source hs₂)))
  have htr_diff : DifferentiableAt ℝ (e₁ ∘ e₂.symm) (e₂ (γ s₀)) :=
    (contMDiffAt_iff_contDiffAt.mp htr_sm).differentiableAt (by simp)
  have he2γ_diff : DifferentiableAt ℝ (e₂ ∘ γ) s₀ :=
    (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas he₂).contMDiffAt (e₂.open_source.mem_nhds hs₂)).comp s₀ hγ_sm)).differentiableAt (by simp)
  have hchain := htr_diff.hasFDerivAt.comp_hasDerivAt s₀ he2γ_diff.hasDerivAt
  have hev : (e₁ ∘ e₂.symm) ∘ (e₂ ∘ γ) =ᶠ[𝓝 s₀] (e₁ ∘ γ) := by
    filter_upwards [hγ_sm.continuousAt.preimage_mem_nhds (e₂.open_source.mem_nhds hs₂)] with s hs
    change e₁ (e₂.symm (e₂ (γ s))) = e₁ (γ s)
    rw [e₂.left_inv hs]
  apply hne₁
  rw [← hev.deriv_eq, hchain.deriv, hzero₂, map_zero]

end RegularLevelCurves

/-! ## Directed Belt-Crossing Circle Data & Single-Circle Construction -/

section BeltCircleSingle

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- Complete smooth belt-crossing circle data in `M_{5/2} = S.toBoundedSpread.intermediateLevel 2`
for a directed index-1 critical point `p` (`Dg.F_self p = 1`, `(Dg.critIdx p).1 = 1`), carrying
both the exact local crossing arc for transversality (`htrans`) and the global off-zero backward
escape strictly below `F_dir = 1` for unique intersection (`hunique`). -/
structure W2SwarmBeltCircleData5D
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Dg : W2DirectedMorseData5D S)
    (p : CappedInterior U) where
  γ : ℝ → S.toBoundedSpread.intermediateLevel 2
  hγ_sm :
    let _ := S.toBoundedSpread.intermediateLevelChartedSpace 2
    ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ γ
  hγ_per : ∀ θ : ℝ, γ (θ + 2 * Real.pi) = γ θ
  hγ_imm :
    let _ := S.toBoundedSpread.intermediateLevelChartedSpace 2
    let _ : IsManifold (𝓘(ℝ, Euc4)) ∞ (S.toBoundedSpread.intermediateLevel 2) :=
      S.toBoundedSpread.intermediateLevel_isManifold 2
    ∀ θ : ℝ, ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ (S.toBoundedSpread.intermediateLevel 2),
      γ θ ∈ e.source → deriv (e ∘ γ) θ ≠ 0
  hγ_inj : Set.InjOn γ (Set.Ico (0 : ℝ) (2 * Real.pi))
  hγ_rad : ∀ θ : ℝ, |S.r_sm (γ θ).1.1 - S.r_sm p.1| < 12
  Y : SmoothVectorField 5 (CappedInterior U)
  Φ : ℝ → CappedInterior U → CappedInterior U
  a_low : ℝ
  ha_gt : -(1 / 2 : ℝ) < a_low
  ha_lt : a_low < 1
  hYX : ∀ x : CappedInterior U,
    |S.r_sm x.1 - S.r_sm p.1| ≤ 16 → a_low ≤ Dg.F_self x.1 → Dg.F_self x.1 ≤ 5 / 2 →
      Y.toFun x = Dg.X_self.toFun x
  hΦ0 : ∀ x, Φ 0 x = x
  hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x
  hΦsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ)
  hΦcurve : ∀ x, Y.IsIntegralCurve (fun t => Φ t x) Set.univ
  hF_mono : ∀ x, Monotone (fun t => Dg.F_self (Φ t x).1)
  hr_disp : ∀ x t, |S.r_sm (Φ t x).1 - S.r_sm x.1| ≤ 4
  φ : OpenPartialHomeomorph (CappedInterior U) Euc5
  R_ball : ℝ
  d_arc : ℝ
  δ_keep : ℝ
  v : Euc4
  τ_arc : ℝ → ℝ
  hφ_ma : φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U)
  hφ_src : p ∈ φ.source
  hφ_zero : φ p = 0
  hφ_symm0 : φ.symm 0 = p
  hd_pos : 0 < d_arc
  hdR : 4 * d_arc ≤ R_ball
  hR_cb : Metric.closedBall (0 : Euc5) R_ball ⊆ φ.target
  hR_F : ∀ y ∈ Metric.closedBall (0 : Euc5) R_ball,
    Dg.F_self (φ.symm y).1 = 1 + morseQuad 1 5 y
  hR_model : ∀ y ∈ Metric.closedBall (0 : Euc5) R_ball,
    chartVec φ Dg.X_self.toFun y = morseGrad2 1 y
  hR_rad : ∀ y ∈ Metric.closedBall (0 : Euc5) R_ball,
    |S.r_sm (φ.symm y).1 - S.r_sm p.1| < 1
  hR_a : a_low < 1 - R_ball ^ 2
  hR_b : 1 + d_arc ^ 2 < 5 / 2
  hv_norm : ‖v‖ = 1
  hδk_pos : 0 < δ_keep
  hδk_le : δ_keep ≤ min (d_arc / 2) (1 / 8)
  hτ_sm : ContDiffOn ℝ ∞ τ_arc (Set.Ioo (-2 * δ_keep) (2 * δ_keep))
  hτ_arc : ∀ s ∈ Set.Icc (-δ_keep) δ_keep,
    0 < τ_arc s ∧
    (γ s).1 = Φ (τ_arc s) (φ.symm (w2TradeCrossVec d_arc v s)) ∧
    (∀ t ∈ Set.Icc 0 (τ_arc s),
      |S.r_sm (Φ t (φ.symm (w2TradeCrossVec d_arc v s))).1 - S.r_sm p.1| ≤ 16 ∧
      a_low ≤ Dg.F_self (Φ t (φ.symm (w2TradeCrossVec d_arc v s))).1 ∧
      Dg.F_self (Φ t (φ.symm (w2TradeCrossVec d_arc v s))).1 ≤ 5 / 2)
  h0_lim : Tendsto (fun t : ℝ => Φ (-t) (γ 0).1) atTop (𝓝 p)
  h0_trap : ∀ t : ℝ, 0 ≤ t →
    |S.r_sm (Φ (-t) (γ 0).1).1 - S.r_sm p.1| ≤ 16 ∧
    a_low ≤ Dg.F_self (Φ (-t) (γ 0).1).1 ∧
    Dg.F_self (Φ (-t) (γ 0).1).1 ≤ 5 / 2
  hoff_esc : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), θ ≠ 0 →
    ∃ T < 0, a_low < Dg.F_self (Φ T (γ θ).1).1 ∧ Dg.F_self (Φ T (γ θ).1).1 < 1 ∧
      (∀ t ∈ Set.Icc T 0,
        |S.r_sm (Φ t (γ θ).1).1 - S.r_sm p.1| ≤ 16 ∧
        a_low ≤ Dg.F_self (Φ t (γ θ).1).1 ∧
        Dg.F_self (Φ t (γ θ).1).1 ≤ 5 / 2)

/-- Unified directed construction of a single smooth embedded belt-crossing circle in `M_{5/2}`
for a directed index-1 critical point `p`, avoiding any finite family `C_avoid` of smooth
`2π`-periodic circles in `M_{5/2}`. -/
theorem w2_swarm_single_belt_circle_directed_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Dg : W2DirectedMorseData5D S)
    (hDg_spread : ∀ (a b : ℝ), a ≤ b → ∀ (γ : ℝ → CappedInterior U),
      IsPosCollinearCurve Dg.X_self γ a b → |S.r_sm (γ b).1 - S.r_sm (γ a).1| ≤ 4)
    (hDg_mid : ∀ w : CappedInterior U,
      Dg.F_self w.1 = 5 / 2 ↔ S.F_self w.1 = ((2 : Fin 5).1 : ℝ) + 1 / 2)
    (hDg_reg_mid : ∀ w : CappedInterior U, Dg.F_self w.1 = 5 / 2 →
      ¬ IsCriticalPt 5 (Dg.F_self ∘ Subtype.val) w)
    (hDg_low : ∀ w : CappedInterior U, IsCriticalPt 5 (Dg.F_self ∘ Subtype.val) w →
      Dg.F_self w.1 ≤ 5 / 2 → (Dg.critIdx w).1 ≤ 2)
    (hDg_charts : ∀ q : CappedInterior U, IsCriticalPt 5 (Dg.F_self ∘ Subtype.val) q →
      ∃ (φ : OpenPartialHomeomorph (CappedInterior U) Euc5) (ρ : ℝ),
        φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U) ∧
        q ∈ φ.source ∧ φ q = 0 ∧ 0 < ρ ∧ Metric.closedBall (0 : Euc5) ρ ⊆ φ.target ∧
        (∀ y ∈ Metric.closedBall (0 : Euc5) ρ,
          Dg.F_self (φ.symm y).1 = Dg.F_self q.1 + morseQuad (Dg.critIdx q).1 5 y) ∧
        (∀ y ∈ Metric.closedBall (0 : Euc5) ρ,
          chartVec φ Dg.X_self.toFun y = morseGrad2 (Dg.critIdx q).1 y))
    (hDg_bridge : ∀ (K_fix : Set (CappedInterior U)), IsCompact K_fix → ∀ (r₀ : ℝ),
      (∀ z ∈ K_fix, |S.r_sm z.1 - r₀| < 1) →
      ∃ a : ℝ, -(1 / 2 : ℝ) < a ∧ a < 1 ∧
        (∀ z ∈ K_fix, a < Dg.F_self z.1) ∧
        (∀ z₁ z₂ : CappedInterior U, z₁ ∈ K_fix → z₂ ∈ K_fix →
          Dg.F_self z₁.1 < 1 → Dg.F_self z₂.1 < 1 →
          (∃ β : Path z₁.1 z₂.1, ∀ t, |S.r_sm (β t) - r₀| ≤ 1) →
          ∃ α : Path z₁ z₂, ∀ t,
            |S.r_sm (α t).1 - r₀| < 7 ∧ a < Dg.F_self (α t).1 ∧ Dg.F_self (α t).1 < 1))
    (p : CappedInterior U)
    (hp_crit : IsCriticalPt 5 (Dg.F_self ∘ Subtype.val) p)
    (hp_idx : (Dg.critIdx p).1 = 1)
    (hp_F : Dg.F_self p.1 = 1)
    {m : ℕ} (C_avoid : Fin m → ℝ → S.toBoundedSpread.intermediateLevel 2)
    (hC_sm : let _ := S.toBoundedSpread.intermediateLevelChartedSpace 2
      ∀ k : Fin m, ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ (C_avoid k))
    (hC_per : ∀ (k : Fin m) (θ : ℝ), C_avoid k (θ + 2 * Real.pi) = C_avoid k θ) :
    ∃ bd : W2SwarmBeltCircleData5D S Dg p,
      ∀ (k : Fin m) (θ₁ θ₂ : ℝ), bd.γ θ₁ ≠ C_avoid k θ₂ := by
  classical
  let M := CappedInterior U
  let M4 := S.toBoundedSpread.intermediateLevel 2
  letI : ChartedSpace Euc4 M4 := S.toBoundedSpread.intermediateLevelChartedSpace 2
  letI : IsManifold (𝓘(ℝ, Euc4)) ∞ M4 := S.toBoundedSpread.intermediateLevel_isManifold 2
  have hval4_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) ∞ (Subtype.val : M4 → M) :=
    (regular_level_is_smooth_4manifold (g := S.F_self ∘ Subtype.val) S.F_self_smooth_int
      (S.toBoundedSpread.regular_five_levels 2)).2
  let F : M → ℝ := Dg.F_self ∘ Subtype.val
  let r : M → ℝ := S.r_sm ∘ Subtype.val
  let r₀ : ℝ := S.r_sm p.1
  -- Step 1: Exact `morseGrad2` ball around `p` with `|r_sm - r₀| < 1` and `R_ball < 1/4`.
  obtain ⟨φ, ρ, hφ_ma, hp_src, hp_zero, hρ_pos, hρ_cb, hρ_F, hρ_model⟩ := hDg_charts p hp_crit
  have hp_symm0 : φ.symm 0 = p := by rw [← hp_zero, φ.left_inv hp_src]
  have hcont_rφ : ContinuousOn (fun y : Euc5 => |S.r_sm (φ.symm y).1 - r₀|) (Metric.closedBall (0 : Euc5) ρ) :=
    ((S.r_sm_smooth_int.continuous.comp_continuousOn (φ.continuousOn_symm.mono hρ_cb)).sub
      continuousOn_const).abs
  have hopen_rφ : IsOpen (φ.target ∩ (fun y : Euc5 => |S.r_sm (φ.symm y).1 - r₀|) ⁻¹' Set.Iio 1) :=
    ((S.r_sm_smooth_int.continuous.comp_continuousOn φ.continuousOn_symm).sub continuousOn_const).abs.isOpen_inter_preimage
      φ.open_target isOpen_Iio
  have h0_rφ : (0 : Euc5) ∈ φ.target ∩ (fun y : Euc5 => |S.r_sm (φ.symm y).1 - r₀|) ⁻¹' Set.Iio 1 :=
    ⟨hρ_cb (Metric.mem_closedBall_self hρ_pos.le), by
      change |S.r_sm (φ.symm 0).1 - r₀| < 1; rw [hp_symm0, sub_self, abs_zero]; norm_num⟩
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := Metric.isOpen_iff.mp hopen_rφ 0 h0_rφ
  let R_ball : ℝ := min (min ρ (ρ₁ / 2)) (1 / 8)
  have hR_pos : 0 < R_ball := lt_min (lt_min hρ_pos (half_pos hρ₁_pos)) (by norm_num)
  have hR_le_ρ : R_ball ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hR_lt_ρ₁ : R_ball < ρ₁ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hρ₁_pos)
  have hR_le8 : R_ball ≤ 1 / 8 := min_le_right _ _
  have hR_cb : Metric.closedBall (0 : Euc5) R_ball ⊆ φ.target :=
    (Metric.closedBall_subset_closedBall hR_le_ρ).trans hρ_cb
  have hR_F : ∀ y ∈ Metric.closedBall (0 : Euc5) R_ball, Dg.F_self (φ.symm y).1 = 1 + morseQuad 1 5 y := by
    intro y hy
    have h1 := hρ_F y (Metric.closedBall_subset_closedBall hR_le_ρ hy)
    rwa [hp_F, hp_idx] at h1
  have hR_model : ∀ y ∈ Metric.closedBall (0 : Euc5) R_ball, chartVec φ Dg.X_self.toFun y = morseGrad2 1 y := by
    intro y hy
    have h1 := hρ_model y (Metric.closedBall_subset_closedBall hR_le_ρ hy)
    rwa [hp_idx] at h1
  have hR_rad : ∀ y ∈ Metric.closedBall (0 : Euc5) R_ball, |S.r_sm (φ.symm y).1 - r₀| < 1 := fun y hy =>
    (hρ₁_sub (Metric.closedBall_subset_ball hR_lt_ρ₁ hy)).2
  let K_fix : Set M := φ.symm '' Metric.closedBall (0 : Euc5) R_ball
  have hKfix_cpt : IsCompact K_fix :=
    (isCompact_closedBall (0 : Euc5) R_ball).image_of_continuousOn (φ.continuousOn_symm.mono hR_cb)
  have hKfix_rad : ∀ z ∈ K_fix, |S.r_sm z.1 - r₀| < 1 := by
    rintro _ ⟨y, hy, rfl⟩; exact hR_rad y hy
  -- Step 2: Uniform lower level `a_low ∈ (-1/2, 1)` and directed bridge below `1`.
  obtain ⟨a_low, ha_gt, ha_lt, ha_Kfix, hbridge⟩ := hDg_bridge K_fix hKfix_cpt r₀ hKfix_rad
  have hR_a : a_low < 1 - R_ball ^ 2 := by
    let y0 : Euc5 := insertCoord (0 : Fin 5) ((0 : Euc4), R_ball)
    have hy0_norm : ‖y0‖ = R_ball := by
      have hsq : ‖y0‖ ^ 2 = R_ball ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
        have h0 : y0 0 = R_ball := insertCoord_apply_same (0 : Fin 5) (0 : Euc4) R_ball
        have hs : ∀ j : Fin 4, y0 (Fin.succ j) = 0 := fun j => by
          rw [← Fin.succAbove_zero, insertCoord_apply_succAbove]; rfl
        simp [h0, hs, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg y0]
    have hy0_mem : y0 ∈ Metric.closedBall (0 : Euc5) R_ball := by
      rw [Metric.mem_closedBall, dist_zero_right, hy0_norm]
    have h1 := ha_Kfix (φ.symm y0) ⟨y0, hy0_mem, rfl⟩
    rw [hR_F y0 hy0_mem] at h1
    have hq : morseQuad 1 5 y0 = -R_ball ^ 2 := by
      rw [w2_morseQuad_one_eq_drop, dropCoord_insertCoord, insertCoord_apply_same]
      simp
    linarith
  let d_arc : ℝ := R_ball / 4
  have hd_pos : 0 < d_arc := by dsimp [d_arc]; linarith
  have hdR : 4 * d_arc ≤ R_ball := by dsimp [d_arc]; linarith
  have hR_b : 1 + d_arc ^ 2 < 5 / 2 := by
    have : d_arc ≤ 1 / 32 := by dsimp [d_arc]; linarith
    nlinarith
  -- Step 3: Smooth directed projection from `B = {|r - r₀| ≤ 12, a_low ≤ F ≤ 5/2}` to `F = 5/2`.
  have hgerm : ∀ q : M, IsCriticalPt 5 F q → |S.r_sm q.1 - r₀| ≤ 12 + 4 →
      a_low ≤ Dg.F_self q.1 → Dg.F_self q.1 ≤ 5 / 2 →
      ∃ (φq : OpenPartialHomeomorph M Euc5) (ρq : ℝ),
        φq ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M ∧
        φq.symm 0 = q ∧ 0 < ρq ∧ Metric.closedBall (0 : Euc5) ρq ⊆ φq.target ∧
        (∀ y ∈ Metric.closedBall (0 : Euc5) ρq,
          chartVec φq Dg.X_self.toFun y = morseGrad2 (Dg.critIdx q).1 y) := by
    intro q hq _ _ _
    obtain ⟨φq, ρq, hφq, hq_src, hq_0, hρq, hcbq, _, hmodq⟩ := hDg_charts q hq
    exact ⟨φq, ρq, hφq, by rw [← hq_0, φq.left_inv hq_src], hρq, hcbq, hmodq⟩
  obtain ⟨Y, Φ, G, Z, τ, hG_open, hZ_closed, hZ_trace, hZ_eq, hG_iff, hYX_K,
    hΦ0, hΦadd, hΦsm, hΦcurve, hF_mono, hr_disp, hτ_sm, hτ_hit, hτ_uniq, hτ_shift, hB_hit⟩ :=
    w2_swarm_directed_projection_smooth_5d S Dg hDg_spread r₀ 12 a_low (5 / 2)
      ha_gt (by norm_num) hDg_reg_mid (fun w hw _ hle => hDg_low w hw hle) hgerm
  -- Step 4: Flow-saturation `Z_C` of the finite family `C_avoid` is an `IsSmooth2DTrace5D`!
  let Z_C : Set M := ⋃ k : Fin m, (fun u : Euc 2 => Φ (u 0) (C_avoid k (u 1)).1) '' Set.univ
  have hZC_trace : IsSmooth2DTrace5D Z_C := by
    refine isSmooth2DTrace5D_iUnion fun k => isSmooth2DTrace5D_of_le_two le_rfl ?_
    have hsm_k : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc5)) ∞ (fun u : Euc 2 => Φ (u 0) (C_avoid k (u 1)).1) := by
      have h0 : ContMDiff (𝓘(ℝ, Euc 2)) 𝓘(ℝ, ℝ) ∞ (fun u : Euc 2 => u 0) :=
        (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.contMDiff
      have h1 : ContMDiff (𝓘(ℝ, Euc 2)) 𝓘(ℝ, ℝ) ∞ (fun u : Euc 2 => u 1) :=
        (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.contMDiff
      exact hΦsm.comp (h0.prodMk ((hval4_sm.comp (hC_sm k)).comp h1))
    exact hsm_k.mdifferentiable (by simp) |>.mdifferentiableOn
  -- Choose unit direction `v ∈ Euc4` avoiding `Z ∪ Z_C`!
  obtain ⟨v, hv_norm, hv_avoid⟩ :=
    w2_trade_exists_direction_avoiding_2d_trace_5d (isSmooth2DTrace5D_union hZ_trace hZC_trace) φ hφ_ma
  -- Step 5: Exact crossing arc `γ_chart` in `φ` and its smooth immersed flow-projection `γ_arc` in `M4`.
  let γ_chart : ℝ → M := fun s => φ.symm (w2TradeCrossVec d_arc v s)
  have hY_on_Kfix : ∀ x ∈ K_fix, Y.toFun x = Dg.X_self.toFun x := by
    rintro _ ⟨y, hy, rfl⟩
    refine hYX_K (φ.symm y) ⟨(hR_rad y hy).le.trans (by norm_num), (ha_Kfix _ ⟨y, hy, rfl⟩).le, ?_⟩
    change Dg.F_self (φ.symm y).1 ≤ 5 / 2
    rw [hR_F y hy]
    have hq := (abs_le.mp (w2_abs_morseQuad_le_norm_sq 1 y)).2
    have hny : ‖y‖ ≤ R_ball := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hsq : ‖y‖ ^ 2 ≤ R_ball ^ 2 := by nlinarith [norm_nonneg y]
    nlinarith
  obtain ⟨hγc_sm_Icc, hγc_inj, hγc_prop, hγc_lim0, hγc_esc⟩ :=
    w2_trade_crossing_arc_5d Dg.X_self Y Φ hΦ0 hΦadd hΦsm.continuous hΦcurve F p φ hφ_ma hp_symm0
      hd_pos hdR hR_cb
      (fun y hy => by change Dg.F_self (φ.symm y).1 = Dg.F_self p.1 + morseQuad 1 5 y; rw [hp_F]; exact hR_F y hy)
      hR_model hY_on_Kfix v hv_norm
  have hγc_in_B : ∀ s ∈ Set.Icc (-d_arc) d_arc, γ_chart s ∈ {x : M | |r x - r₀| ≤ 12 ∧ a_low ≤ F x ∧ F x ≤ 5 / 2} := by
    intro s hs
    have hn : w2TradeCrossVec d_arc v s ∈ Metric.closedBall (0 : Euc5) R_ball := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (w2_trade_cross_vec_norm d_arc hd_pos v hv_norm s (abs_le.mpr hs)).trans (by linarith)
    refine ⟨(hR_rad _ hn).le.trans (by norm_num), ?_, ?_⟩
    · exact (ha_Kfix _ ⟨_, hn, rfl⟩).le
    · change Dg.F_self (γ_chart s).1 ≤ 5 / 2
      have hF1 := (hγc_prop s hs).1
      change Dg.F_self (γ_chart s).1 = Dg.F_self p.1 + d_arc ^ 2 at hF1
      rw [hF1, hp_F]; exact hR_b.le
  have hγc_not_Ztot : ∀ s ∈ Set.Icc (-d_arc) d_arc, γ_chart s ∉ Z ∪ Z_C := by
    intro s hs hmem
    have hn : w2TradeCrossVec d_arc v s ∈ Metric.closedBall (0 : Euc5) R_ball := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (w2_trade_cross_vec_norm d_arc hd_pos v hv_norm s (abs_le.mpr hs)).trans (by linarith)
    have hsrc : γ_chart s ∈ φ.source := φ.map_target (hR_cb hn)
    have hφγ : φ (γ_chart s) = w2TradeCrossVec d_arc v s := φ.right_inv (hR_cb hn)
    have hdrop : dropCoord (0 : Fin 5) (φ (γ_chart s)) = Real.sqrt (d_arc ^ 2 + s ^ 2) • v := by
      rw [hφγ, w2TradeCrossVec, dropCoord_insertCoord]
    have hpos : Real.sqrt (d_arc ^ 2 + s ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    exact hv_avoid (γ_chart s) hmem hsrc (Real.sqrt (d_arc ^ 2 + s ^ 2)) hpos hdrop
  have hγc_in_G : ∀ s ∈ Set.Icc (-d_arc) d_arc, γ_chart s ∈ G := fun s hs => by
    by_contra hn
    exact hγc_not_Ztot s hs (Or.inl (by rw [hZ_eq]; exact ⟨hγc_in_B s hs, hn⟩))
  -- Smoothness of `γ_chart` on `Ioo (-d_arc) d_arc`.
  have hγc_sm_open : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc5)) ∞ γ_chart (Set.Ioo (-d_arc) d_arc) := by
    have hcd : ContDiff ℝ ∞ (fun s : ℝ => Real.sqrt (d_arc ^ 2 + s ^ 2)) :=
      ContDiff.sqrt (contDiff_const.add (contDiff_id.pow 2)) fun s => (by positivity : 0 < d_arc ^ 2 + s ^ 2).ne'
    have hvec : ContDiff ℝ ∞ (fun s : ℝ => w2TradeCrossVec d_arc v s) :=
      (insertCoord (0 : Fin 5)).contDiff.comp ((hcd.smul contDiff_const).prodMk contDiff_id)
    exact (contMDiffOn_symm_of_mem_maximalAtlas hφ_ma).comp hvec.contMDiff.contMDiffOn fun s hs =>
      hR_cb (by rw [Metric.mem_closedBall, dist_zero_right]
                exact (w2_trade_cross_vec_norm d_arc hd_pos v hv_norm s (abs_le.mpr ⟨hs.1.le, hs.2.le⟩)).trans (by linarith))
  -- Define `δ₀ := min (d_arc / 2) (1 / 8)` so `Ioo (-2*δ₀) (2*δ₀) ⊆ Ioo (-d_arc) d_arc` and `δ₀ < 1/4`.
  let δ₀ : ℝ := min (d_arc / 2) (1 / 8)
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hd_pos) (by norm_num)
  have hδ₀_lt : δ₀ < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h2δ₀_le : 2 * δ₀ ≤ d_arc := by have : δ₀ ≤ d_arc / 2 := min_le_left _ _; linarith
  -- Define `γ_arc : ℝ → M4` via `Φ (τ (γ_chart s)) (γ_chart s)` (defaulting outside `[-d_arc, d_arc]`).
  let x_ref : M4 := ⟨Φ (τ (γ_chart 0)) (γ_chart 0),
    (hDg_mid _).mp (hτ_hit (γ_chart 0) (hγc_in_G 0 ⟨by linarith, by linarith⟩)).1⟩
  let γ_arc : ℝ → M4 := fun s =>
    if hs : s ∈ Set.Icc (-d_arc) d_arc then
      ⟨Φ (τ (γ_chart s)) (γ_chart s), (hDg_mid _).mp (hτ_hit (γ_chart s) (hγc_in_G s hs)).1⟩
    else x_ref
  have hγarc_val : ∀ s ∈ Set.Icc (-d_arc) d_arc, (γ_arc s).1 = Φ (τ (γ_chart s)) (γ_chart s) := fun s hs => by
    dsimp only [γ_arc]; simp only [hs, ↓reduceDIte]
  have hγarc_sm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ γ_arc (Set.Ioo (-2 * δ₀) (2 * δ₀)) := by
    intro s₀ hs₀
    have hs₀_open : s₀ ∈ Set.Ioo (-d_arc) d_arc := ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
    have hsm_amb : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc5)) ∞ (fun s => (γ_arc s).1) s₀ := by
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc5)) ∞ γ_chart s₀ :=
        hγc_sm_open.contMDiffAt (isOpen_Ioo.mem_nhds hs₀_open)
      have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s => τ (γ_chart s)) s₀ :=
        (hτ_sm.contMDiffAt (hG_open.mem_nhds (hγc_in_G s₀ ⟨hs₀_open.1.le, hs₀_open.2.le⟩))).comp s₀ h1
      have h3 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc5)) ∞ (fun s => Φ (τ (γ_chart s)) (γ_chart s)) s₀ :=
        (hΦsm (τ (γ_chart s₀), γ_chart s₀)).comp s₀ (h2.prodMk h1)
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hs₀_open] with s hs
      exact hγarc_val s ⟨hs.1.le, hs.2.le⟩
    have h4 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ γ_arc s₀ :=
      contMDiffAt_regularLevel_subtype_mk_real S.F_self_smooth_int
        (S.toBoundedSpread.regular_five_levels 2) hsm_amb
    exact h4.contMDiffWithinAt
  -- Helper: `0 < Y.lieDeriv F (γ_chart s)` for every `s ∈ Icc (-d_arc) d_arc` (via 1D radial ray in chart `φ`)!
  have hYpos_chart : ∀ s ∈ Set.Icc (-d_arc) d_arc, 0 < Y.lieDeriv F (γ_chart s) := by
    intro s hs
    have hn0 : w2TradeCrossVec d_arc v s ∈ Metric.closedBall (0 : Euc5) R_ball := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (w2_trade_cross_vec_norm d_arc hd_pos v hv_norm s (abs_le.mpr hs)).trans (by linarith)
    have hXpos : 0 < Dg.X_self.lieDeriv F (γ_chart s) := (Dg.X_self_pos (γ_chart s)).mpr (by
      intro hcrit
      let y := w2TradeCrossVec d_arc v s
      have hnorm_lt : ‖y‖ < R_ball := by
        have := w2_trade_cross_vec_norm d_arc hd_pos v hv_norm s (abs_le.mpr hs); linarith
      have hray_src : ∀ᶠ t : ℝ in 𝓝 (1 : ℝ), t • y ∈ Metric.ball (0 : Euc5) R_ball := by
        have hcont : Continuous (fun t : ℝ => t • y) := continuous_id.smul continuous_const
        exact hcont.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hnorm_lt))
      have hray_F : (fun t : ℝ => F (φ.symm (t • y))) =ᶠ[𝓝 (1 : ℝ)] fun t : ℝ => 1 + t ^ 2 * d_arc ^ 2 := by
        filter_upwards [hray_src] with t ht
        have hcb : t • y ∈ Metric.closedBall (0 : Euc5) R_ball := Metric.ball_subset_closedBall ht
        change Dg.F_self (φ.symm (t • y)).1 = 1 + t ^ 2 * d_arc ^ 2
        rw [hR_F (t • y) hcb]
        have hmq : morseQuad 1 5 (t • y) = t ^ 2 * morseQuad 1 5 y := by
          rw [w2_morseQuad_one_eq_drop, w2_morseQuad_one_eq_drop, map_smul, norm_smul,
            Real.norm_eq_abs, mul_pow, sq_abs, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hmq, w2_trade_cross_vec_quad d_arc v hv_norm s]
      have hd1 : deriv (fun t : ℝ => F (φ.symm (t • y))) 1 = 2 * d_arc ^ 2 := by
        rw [hray_F.deriv_eq]
        have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + t ^ 2 * d_arc ^ 2) (0 + (2 * (1 : ℝ) ^ (2 - 1)) * d_arc ^ 2) 1 :=
          (hasDerivAt_const (1 : ℝ) (1 : ℝ)).add ((hasDerivAt_pow 2 (1 : ℝ)).mul_const (d_arc ^ 2))
        simpa using h1.deriv
      have hmf0 : mfderivReal 5 F (φ.symm y) = 0 := (mfderivReal_eq_zero_iff 5 F (φ.symm y)).mpr hcrit
      have hray_sm : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc5)) ∞ (fun t : ℝ => φ.symm (t • y)) 1 :=
        ((contMDiffOn_symm_of_mem_maximalAtlas hφ_ma).contMDiffAt
          (φ.open_target.mem_nhds (by simpa using hR_cb hn0))).comp 1
          ((contDiff_id.smul contDiff_const).contMDiff 1)
      have hF_at1 : HasMFDerivAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) F (φ.symm ((1 : ℝ) • y)) 0 := by
        rw [one_smul]
        have h1 := ((Dg.F_self_smooth_int (φ.symm y)).mdifferentiableAt (by simp)).hasMFDerivAt
        rwa [show mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) F (φ.symm y) = 0 from hmf0] at h1
      have hmd_comp := hF_at1.comp (1 : ℝ) (hray_sm.mdifferentiableAt (by simp)).hasMFDerivAt
      rw [ContinuousLinearMap.zero_comp] at hmd_comp
      have hfd0 : HasFDerivAt (fun t : ℝ => F (φ.symm (t • y))) (0 : ℝ →L[ℝ] ℝ) 1 :=
        hasMFDerivAt_iff_hasFDerivAt.mp hmd_comp
      have hd0 : deriv (fun t : ℝ => F (φ.symm (t • y))) 1 = 0 := by
        simpa using hfd0.hasDerivAt.deriv
      nlinarith)
    have hYeq : Y.toFun (γ_chart s) = Dg.X_self.toFun (γ_chart s) := hY_on_Kfix _ ⟨_, hn0, rfl⟩
    change 0 < mfderivReal 5 F (γ_chart s) (Y.toFun (γ_chart s))
    rw [hYeq]; exact hXpos
  -- `γ_arc` is immersed on `Icc (-δ₀) δ₀`!
  have hγarc_imm : ∀ s ∈ Set.Icc (-δ₀) δ₀,
      ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4, γ_arc s ∈ e.source → deriv (e ∘ γ_arc) s ≠ 0 := by
    intro s₀ hs₀
    have hs₀_open : s₀ ∈ Set.Ioo (-d_arc) d_arc := ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
    have hs₀_Icc : s₀ ∈ Set.Icc (-d_arc) d_arc := ⟨hs₀_open.1.le, hs₀_open.2.le⟩
    have hγc_at : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc5)) ∞ γ_chart s₀ :=
      hγc_sm_open.contMDiffAt (isOpen_Ioo.mem_nhds hs₀_open)
    have hγc_imm_at : ∀ e5 ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M,
        γ_chart s₀ ∈ e5.source → deriv (e5 ∘ γ_chart) s₀ ≠ 0 := by
      intro e5 he5 hsrc5
      have hn0 : w2TradeCrossVec d_arc v s₀ ∈ Metric.closedBall (0 : Euc5) R_ball := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (w2_trade_cross_vec_norm d_arc hd_pos v hv_norm s₀ (abs_le.mpr hs₀_Icc)).trans (by linarith)
      have hφ_src0 : γ_chart s₀ ∈ φ.source := φ.map_target (hR_cb hn0)
      have hne_φ : deriv (φ ∘ γ_chart) s₀ ≠ 0 := by
        intro hzero
        have hev0 : (fun s => (φ (γ_chart s)) (0 : Fin 5)) =ᶠ[𝓝 s₀] id := by
          filter_upwards [isOpen_Ioo.mem_nhds hs₀_open] with s hs
          exact (hγc_prop s ⟨hs.1.le, hs.2.le⟩).2
        have hproj0 : HasDerivAt ((EuclideanSpace.proj (0 : Fin 5) : Euc5 →L[ℝ] ℝ) ∘ (φ ∘ γ_chart))
            ((EuclideanSpace.proj (0 : Fin 5) : Euc5 →L[ℝ] ℝ) (deriv (φ ∘ γ_chart) s₀)) s₀ := by
          have hd : DifferentiableAt ℝ (φ ∘ γ_chart) s₀ :=
            (contMDiffAt_iff_contDiffAt.mp
              (((contMDiffOn_of_mem_maximalAtlas hφ_ma).contMDiffAt
                (φ.open_source.mem_nhds hφ_src0)).comp s₀ hγc_at)).differentiableAt (by simp)
          exact (EuclideanSpace.proj (0 : Fin 5) : Euc5 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s₀ hd.hasDerivAt
        have hEqf : (fun s => (φ (γ_chart s)) (0 : Fin 5)) = (EuclideanSpace.proj (0 : Fin 5) : Euc5 →L[ℝ] ℝ) ∘ (φ ∘ γ_chart) := rfl
        have h1 : deriv (fun s => (φ (γ_chart s)) (0 : Fin 5)) s₀ = 0 := by
          rw [hEqf, hproj0.deriv, hzero, map_zero]
        have h2 : deriv (fun s => (φ (γ_chart s)) (0 : Fin 5)) s₀ = 1 := by
          rw [hev0.deriv_eq]; exact congrFun deriv_id'' s₀
        linarith
      exact deriv_chart_ne_zero_5d hγc_at hφ_ma he5 hφ_src0 hsrc5 hne_φ
    have hYpos_s₀ : 0 < Y.lieDeriv F (γ_chart s₀) := hYpos_chart s₀ hs₀_Icc
    have hF_const : (fun s => F (γ_chart s)) =ᶠ[𝓝 s₀] fun _ => F (γ_chart s₀) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs₀_open] with s hs
      rw [(hγc_prop s ⟨hs.1.le, hs.2.le⟩).1, (hγc_prop s₀ hs₀_Icc).1]
    have hamb : ∀ e5 ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M,
        (γ_arc s₀).1 ∈ e5.source → deriv (fun s => e5 (γ_arc s).1) s₀ ≠ 0 := by
      intro e5 he5 hsrc5
      have hev5 : (fun s => e5 (γ_arc s).1) =ᶠ[𝓝 s₀] fun s => e5 (Φ (τ (γ_chart s)) (γ_chart s)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs₀_open] with s hs
        rw [hγarc_val s ⟨hs.1.le, hs.2.le⟩]
      rw [hev5.deriv_eq]
      rw [hγarc_val s₀ hs₀_Icc] at hsrc5
      exact w2_swarm_hit_proj_immersion_5d Y Φ hΦ0 hΦadd hΦsm hΦcurve F Dg.F_self_smooth_int
        hG_open hτ_sm hγc_at (hγc_in_G s₀ hs₀_Icc) hYpos_s₀ hF_const hγc_imm_at e5 he5 hsrc5
    exact deriv_regularLevel_ne_zero_of_ambient S.F_self_smooth_int (S.toBoundedSpread.regular_five_levels 2)
      (hγarc_sm.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩)) hamb
  -- `γ_arc` avoids every `C_avoid k` on `Icc (-δ₀) δ₀`!
  have hγarc_C : ∀ (k : Fin m), ∀ s ∈ Set.Icc (-δ₀) δ₀, ∀ φ_ang : ℝ, γ_arc s ≠ C_avoid k φ_ang := by
    intro k s hs φ_ang hEq
    have hs_d : s ∈ Set.Icc (-d_arc) d_arc := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    apply hγc_not_Ztot s hs_d
    refine Or.inr (Set.mem_iUnion.mpr ⟨k, WithLp.toLp 2 ![-τ (γ_chart s), φ_ang], trivial, ?_⟩)
    change Φ (-τ (γ_chart s)) (C_avoid k φ_ang).1 = γ_chart s
    rw [← hEq, hγarc_val s hs_d, hΦadd, neg_add_cancel, hΦ0]
  -- Step 6: Open escape set `O ⊆ M4` and continuous return path `β : Path (γ_arc δ₀) (γ_arc (-δ₀))` in `O`!
  let O : Set M4 :=
    {y : M4 | |S.r_sm y.1.1 - r₀| < 12 ∧ ∃ T < 0, a_low < Dg.F_self (Φ T y.1).1 ∧ Dg.F_self (Φ T y.1).1 < 1}
  have hO_open : IsOpen O := by
    have h1 : IsOpen {y : M4 | |S.r_sm y.1.1 - r₀| < 12} :=
      isOpen_lt (((S.r_sm_smooth_int.continuous.comp continuous_subtype_val).sub continuous_const).abs) continuous_const
    have h2 : IsOpen {y : M4 | ∃ T < 0, a_low < Dg.F_self (Φ T y.1).1 ∧ Dg.F_self (Φ T y.1).1 < 1} := by
      have hEq : {y : M4 | ∃ T < 0, a_low < Dg.F_self (Φ T y.1).1 ∧ Dg.F_self (Φ T y.1).1 < 1} =
          ⋃ T : {t : ℝ // t < 0}, (fun y : M4 => Dg.F_self (Φ T.1 y.1).1) ⁻¹' Set.Ioo a_low 1 := by
        ext y
        simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_Ioo]
        constructor
        · rintro ⟨T, hT, h1, h2⟩; exact ⟨⟨T, hT⟩, h1, h2⟩
        · rintro ⟨⟨T, hT⟩, h1, h2⟩; exact ⟨T, hT, h1, h2⟩
      rw [hEq]
      refine isOpen_iUnion fun T => isOpen_Ioo.preimage ?_
      exact Dg.F_self_smooth_int.continuous.comp
        ((hΦsm.continuous.comp (continuous_const.prodMk continuous_id)).comp continuous_subtype_val)
    exact h1.inter h2
  -- Helper: any `s ∈ [-d_arc, d_arc] \ {0}` maps into `O`!
  have hγarc_O : ∀ s ∈ Set.Icc (-δ₀) δ₀, s ≠ 0 → γ_arc s ∈ O := by
    intro s hs hne
    have hs_d : s ∈ Set.Icc (-d_arc) d_arc := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hn : w2TradeCrossVec d_arc v s ∈ Metric.closedBall (0 : Euc5) R_ball := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (w2_trade_cross_vec_norm d_arc hd_pos v hv_norm s (abs_le.mpr hs_d)).trans (by linarith)
    have hrad_s : |S.r_sm (γ_arc s).1.1 - r₀| < 12 := by
      rw [hγarc_val s hs_d]
      have h1 : |S.r_sm (Φ (τ (γ_chart s)) (γ_chart s)).1 - S.r_sm (γ_chart s).1| ≤ 4 := hr_disp (γ_chart s) (τ (γ_chart s))
      have h2 := hR_rad _ hn
      have htri : |S.r_sm (Φ (τ (γ_chart s)) (γ_chart s)).1 - r₀| ≤
          |S.r_sm (Φ (τ (γ_chart s)) (γ_chart s)).1 - S.r_sm (γ_chart s).1| + |S.r_sm (γ_chart s).1 - r₀| := by
        have : S.r_sm (Φ (τ (γ_chart s)) (γ_chart s)).1 - r₀ =
            (S.r_sm (Φ (τ (γ_chart s)) (γ_chart s)).1 - S.r_sm (γ_chart s).1) + (S.r_sm (γ_chart s).1 - r₀) := by ring
        rw [this]; exact abs_add_le _ _
      linarith
    obtain ⟨T₁, hT₁_neg, hT₁_Kfix, hT₁_lt⟩ := hγc_esc s hs_d hne
    have hτ_nn : 0 ≤ τ (γ_chart s) := (hB_hit (γ_chart s) (hγc_in_G s hs_d) (hγc_in_B s hs_d)).1
    refine ⟨hrad_s, T₁ - τ (γ_chart s), by linarith, ?_, ?_⟩
    · rw [hγarc_val s hs_d, hΦadd, sub_add_cancel]; exact ha_Kfix _ hT₁_Kfix
    · rw [hγarc_val s hs_d, hΦadd, sub_add_cancel]; simpa [F, hp_F] using hT₁_lt
  -- Construct the return path `β : Path (γ_arc δ₀) (γ_arc (-δ₀))` inside `O`!
  have hδ₀_d : δ₀ ∈ Set.Icc (-d_arc) d_arc := ⟨by linarith, by linarith⟩
  have hnegδ₀_d : -δ₀ ∈ Set.Icc (-d_arc) d_arc := ⟨by linarith, by linarith⟩
  obtain ⟨Tp, hTp_neg, hTp_Kfix, hTp_lt⟩ := hγc_esc δ₀ hδ₀_d hδ₀_pos.ne'
  obtain ⟨Tm, hTm_neg, hTm_Kfix, hTm_lt⟩ := hγc_esc (-δ₀) hnegδ₀_d (neg_ne_zero.mpr hδ₀_pos.ne')
  let zp : M := Φ Tp (γ_chart δ₀)
  let zm : M := Φ Tm (γ_chart (-δ₀))
  have hzp_lt : Dg.F_self zp.1 < 1 := by simpa [F, hp_F] using hTp_lt
  have hzm_lt : Dg.F_self zm.1 < 1 := by simpa [F, hp_F] using hTm_lt
  -- Straight chart segment in `K_fix` connecting `zp` to `zm`.
  obtain ⟨yp, hyp_cb, hyp_eq⟩ := hTp_Kfix
  obtain ⟨ym, hym_cb, hym_eq⟩ := hTm_Kfix
  let β_ch : Path zp.1 zm.1 := {
    toFun := fun t => (φ.symm ((1 - (t : ℝ)) • yp + (t : ℝ) • ym)).1
    continuous_toFun := by
      have hseg : Continuous (fun t : unitInterval => (1 - (t : ℝ)) • yp + (t : ℝ) • ym) :=
        ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)
      have hmem : ∀ t : unitInterval, (1 - (t : ℝ)) • yp + (t : ℝ) • ym ∈ Metric.closedBall (0 : Euc5) R_ball := fun t =>
        (convex_closedBall (0 : Euc5) R_ball) hyp_cb hym_cb (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
      exact continuous_subtype_val.comp
        ((φ.continuousOn_symm.mono hR_cb).comp_continuous hseg hmem)
    source' := by
      change (φ.symm ((1 - (0 : ℝ)) • yp + (0 : ℝ) • ym)).1 = zp.1
      simp only [sub_zero, one_smul, zero_smul, add_zero, hyp_eq]; rfl
    target' := by
      change (φ.symm ((1 - (1 : ℝ)) • yp + (1 : ℝ) • ym)).1 = zm.1
      simp only [sub_self, zero_smul, one_smul, zero_add, hym_eq]; rfl }
  have hβch_rad : ∀ t : unitInterval, |S.r_sm (β_ch t) - r₀| ≤ 1 := fun t => by
    have hmem : (1 - (t : ℝ)) • yp + (t : ℝ) • ym ∈ Metric.closedBall (0 : Euc5) R_ball :=
      (convex_closedBall (0 : Euc5) R_ball) hyp_cb hym_cb (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
    exact (hR_rad _ hmem).le
  obtain ⟨α_br, hα_br⟩ := hbridge zp zm ⟨yp, hyp_cb, hyp_eq⟩ ⟨ym, hym_cb, hym_eq⟩ hzp_lt hzm_lt ⟨β_ch, hβch_rad⟩
  -- `zp ≠ zm`, `zp ∉ Z`, `zm ∉ Z`, and `α_br` lies in open `U_low ⊆ B`!
  have hzp_G : zp ∈ G := (hτ_shift (γ_chart δ₀) (hγc_in_G δ₀ hδ₀_d) Tp).1
  have hzm_G : zm ∈ G := (hτ_shift (γ_chart (-δ₀)) (hγc_in_G (-δ₀) hnegδ₀_d) Tm).1
  have hzp_notZ : zp ∉ Z := fun h => by rw [hZ_eq] at h; exact h.2 hzp_G
  have hzm_notZ : zm ∉ Z := fun h => by rw [hZ_eq] at h; exact h.2 hzm_G
  have hzp_ne_zm : zp ≠ zm := by
    intro hEq
    have hτp := (hτ_shift (γ_chart δ₀) (hγc_in_G δ₀ hδ₀_d) Tp).2
    have hτm := (hτ_shift (γ_chart (-δ₀)) (hγc_in_G (-δ₀) hnegδ₀_d) Tm).2
    have hhit_eq : Φ (τ zp) zp = Φ (τ zm) zm := by rw [hEq]
    change Φ (τ (Φ Tp (γ_chart δ₀))) (Φ Tp (γ_chart δ₀)) = Φ (τ (Φ Tm (γ_chart (-δ₀)))) (Φ Tm (γ_chart (-δ₀))) at hhit_eq
    rw [hτp, hτm, hΦadd, hΦadd, sub_add_cancel, sub_add_cancel] at hhit_eq
    -- Wait: `zp = zm` gives `γ_chart δ₀ = Φ (Tm - Tp) (γ_chart (-δ₀))`!
    have hflow_eq : γ_chart δ₀ = Φ (Tm - Tp) (γ_chart (-δ₀)) := by
      have h1 := congrArg (Φ (-Tp)) hEq
      dsimp only [zp, zm] at h1
      rw [hΦadd, hΦadd, neg_add_cancel, hΦ0, show -Tp + Tm = Tm - Tp by ring] at h1
      exact h1
    have hF_same : F (γ_chart δ₀) = F (γ_chart (-δ₀)) := by
      rw [(hγc_prop δ₀ hδ₀_d).1, (hγc_prop (-δ₀) hnegδ₀_d).1]
    have hTm_eq_Tp : Tm = Tp := by
      have hτ_same : τ (γ_chart δ₀) = τ (γ_chart (-δ₀)) - (Tm - Tp) := by
        rw [hflow_eq]; exact (hτ_shift (γ_chart (-δ₀)) (hγc_in_G (-δ₀) hnegδ₀_d) (Tm - Tp)).2
      -- Even simpler: `τ zp = τ zm` and `hτp, hτm` imply `τ(γ_chart δ₀) - Tp = τ(γ_chart (-δ₀)) - Tm`!
      -- No wait: if `Tm ≠ Tp`, then `F` strictly increases along `γ_chart (-δ₀)` near `0`!
      have hder_pos : 0 < Y.lieDeriv F (γ_chart (-δ₀)) := hYpos_chart (-δ₀) hnegδ₀_d
      have hder0 : HasDerivAt (fun t => F (Φ t (γ_chart (-δ₀)))) (Y.lieDeriv F (γ_chart (-δ₀))) 0 := by
        simpa [F, hΦ0] using (hΦcurve (γ_chart (-δ₀))).hasDerivAt_comp isOpen_univ Dg.F_self_smooth_int (Set.mem_univ 0)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hev : ∀ᶠ t in 𝓝[<] (0 : ℝ), F (Φ t (γ_chart (-δ₀))) < F (Φ 0 (γ_chart (-δ₀))) := by
          have h1 := hder0.tendsto_slope_zero_left.eventually (Ioi_mem_nhds hder_pos)
          filter_upwards [h1, self_mem_nhdsWithin] with t ht ht_neg
          simp only [smul_eq_mul, Set.mem_Iio, zero_add] at ht ht_neg
          have hmul := mul_neg_of_neg_of_pos ht_neg ht
          rw [← mul_assoc, mul_inv_cancel₀ ht_neg.ne, one_mul] at hmul
          linarith
        obtain ⟨t, ht_lt, ht_Ioo⟩ := (hev.and (Ioo_mem_nhdsLT (show Tm - Tp < 0 by linarith))).exists
        have hmono_le : F (Φ (Tm - Tp) (γ_chart (-δ₀))) ≤ F (Φ t (γ_chart (-δ₀))) := hF_mono _ ht_Ioo.1.le
        rw [hΦ0] at ht_lt; rw [← hflow_eq] at hmono_le; linarith
      · have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), F (Φ 0 (γ_chart (-δ₀))) < F (Φ t (γ_chart (-δ₀))) := by
          have h1 := hder0.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hder_pos)
          filter_upwards [h1, self_mem_nhdsWithin] with t ht ht_pos
          simp only [smul_eq_mul, Set.mem_Ioi, zero_add] at ht ht_pos
          have hmul := mul_pos ht_pos ht
          rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at hmul
          linarith
        obtain ⟨t, ht_gt, ht_Ioo⟩ := (hev.and (Ioo_mem_nhdsGT (show 0 < Tm - Tp by linarith))).exists
        have hmono_le : F (Φ t (γ_chart (-δ₀))) ≤ F (Φ (Tm - Tp) (γ_chart (-δ₀))) := hF_mono _ ht_Ioo.2.le
        rw [hΦ0] at ht_gt; rw [← hflow_eq] at hmono_le; linarith
    rw [hTm_eq_Tp, sub_self, hΦ0] at hflow_eq
    have heq_δ := hγc_inj hδ₀_d hnegδ₀_d hflow_eq
    linarith
  let U_low : Set M := {x : M | |r x - r₀| < 7 ∧ a_low < F x ∧ F x < 1}
  have hUlow_open : IsOpen U_low :=
    (isOpen_lt ((S.r_sm_smooth_int.continuous.sub continuous_const).abs) continuous_const).inter
      ((isOpen_lt continuous_const Dg.F_self_smooth_int.continuous).inter
        (isOpen_lt Dg.F_self_smooth_int.continuous continuous_const))
  obtain ⟨γ_low, hσ_sm, hσ0, hσ1, hσ_UZ, _, _⟩ :=
    w2_exists_smooth_embedded_arc_avoiding_2d_trace_5d hUlow_open hZ_closed hZ_trace
      hzp_ne_zm hzp_notZ hzm_notZ α_br (fun t => hα_br t)
  have hσ_G : ∀ t : unitInterval, γ_low t ∈ G := fun t => by
    have hUZ := hσ_UZ (t : ℝ) ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    by_contra hn
    exact hUZ.2 (by rw [hZ_eq]; exact ⟨⟨hUZ.1.1.le.trans (by norm_num), hUZ.1.2.1.le, hUZ.1.2.2.le.trans (by norm_num)⟩, hn⟩)
  let β_ret : Path (γ_arc δ₀) (γ_arc (-δ₀)) := {
    toFun := fun t => ⟨Φ (τ (γ_low t)) (γ_low t), (hDg_mid _).mp (hτ_hit (γ_low t) (hσ_G t)).1⟩
    continuous_toFun := by
      have hσ_cont : Continuous (fun t : unitInterval => γ_low (t : ℝ)) :=
        (hσ_sm.continuousOn).comp_continuous continuous_subtype_val fun t =>
          ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
      have hτσ_cont : Continuous (fun t : unitInterval => τ (γ_low (t : ℝ))) :=
        hτ_sm.continuousOn.comp_continuous hσ_cont hσ_G
      exact (hΦsm.continuous.comp (hτσ_cont.prodMk hσ_cont)).subtype_mk _
    source' := Subtype.ext (by
      change Φ (τ (γ_low 0)) (γ_low 0) = (γ_arc δ₀).1
      rw [hσ0, hγarc_val δ₀ hδ₀_d]
      have hsh := (hτ_shift (γ_chart δ₀) (hγc_in_G δ₀ hδ₀_d) Tp).2
      change Φ (τ (Φ Tp (γ_chart δ₀))) (Φ Tp (γ_chart δ₀)) = _
      rw [hsh, hΦadd, sub_add_cancel])
    target' := Subtype.ext (by
      change Φ (τ (γ_low 1)) (γ_low 1) = (γ_arc (-δ₀)).1
      rw [hσ1, hγarc_val (-δ₀) hnegδ₀_d]
      have hsh := (hτ_shift (γ_chart (-δ₀)) (hγc_in_G (-δ₀) hnegδ₀_d) Tm).2
      change Φ (τ (Φ Tm (γ_chart (-δ₀)))) (Φ Tm (γ_chart (-δ₀))) = _
      rw [hsh, hΦadd, sub_add_cancel]) }
  have hβ_O : ∀ t : unitInterval, β_ret t ∈ O := by
    intro t
    have hUZ := hσ_UZ (t : ℝ) ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    have h1 : |S.r_sm (Φ (τ (γ_low t)) (γ_low t)).1 - S.r_sm (γ_low t).1| ≤ 4 := hr_disp (γ_low t) (τ (γ_low t))
    have hrad : |S.r_sm (β_ret t).1.1 - r₀| < 12 := by
      have htri : |S.r_sm (Φ (τ (γ_low t)) (γ_low t)).1 - r₀| ≤
          |S.r_sm (Φ (τ (γ_low t)) (γ_low t)).1 - S.r_sm (γ_low t).1| + |S.r_sm (γ_low t).1 - r₀| := by
        have : S.r_sm (Φ (τ (γ_low t)) (γ_low t)).1 - r₀ =
            (S.r_sm (Φ (τ (γ_low t)) (γ_low t)).1 - S.r_sm (γ_low t).1) + (S.r_sm (γ_low t).1 - r₀) := by ring
        rw [this]; exact abs_add_le _ _
      change |S.r_sm (Φ (τ (γ_low t)) (γ_low t)).1 - r₀| < 12
      have h7 : |S.r_sm (γ_low t).1 - r₀| < 7 := hUZ.1.1
      linarith
    have hτ_pos : 0 < τ (γ_low t) := by
      by_contra hle
      have hmono : F (Φ (τ (γ_low t)) (γ_low t)) ≤ F (Φ 0 (γ_low t)) := hF_mono (γ_low t) (le_of_not_gt hle)
      have hhit : F (Φ (τ (γ_low t)) (γ_low t)) = 5 / 2 := (hτ_hit (γ_low t) (hσ_G t)).1
      rw [hhit, hΦ0] at hmono
      linarith [hUZ.1.2.2]
    refine ⟨hrad, -τ (γ_low t), neg_lt_zero.mpr hτ_pos, ?_, ?_⟩
    · change a_low < Dg.F_self (Φ (-τ (γ_low t)) (Φ (τ (γ_low t)) (γ_low t))).1
      rw [hΦadd, neg_add_cancel, hΦ0]; exact hUZ.1.2.1
    · change Dg.F_self (Φ (-τ (γ_low t)) (Φ (τ (γ_low t)) (γ_low t))).1 < 1
      rw [hΦadd, neg_add_cancel, hΦ0]; exact hUZ.1.2.2
  -- Step 7: Apply `w2_swarm_smooth_embedded_circle_of_arc_and_path_4d` in `M4`!
  obtain ⟨δ_keep, γ, hδk_pos, hδk_le_half, hγ_sm, hγ_per, hγ_arc, hγ_O, hγ_imm, hγ_inj, hγ_C⟩ :=
    w2_swarm_smooth_embedded_circle_of_arc_and_path_4d hO_open hδ₀_pos hδ₀_lt
      hγarc_sm hγarc_imm hγarc_O β_ret hβ_O C_avoid hC_sm hC_per hγarc_C
  have hδk_le : δ_keep ≤ min (d_arc / 2) (1 / 8) := hδk_le_half.trans (by linarith)
  -- Helper: any `y ∈ O` has its entire backward trajectory `[T, 0]` inside the `Dg.X_self`-exact trap `K`!
  have hO_trap : ∀ y ∈ O, ∃ T < 0, a_low < Dg.F_self (Φ T y.1).1 ∧ Dg.F_self (Φ T y.1).1 < 1 ∧
      ∀ t ∈ Set.Icc T 0, |S.r_sm (Φ t y.1).1 - r₀| ≤ 16 ∧
        a_low ≤ Dg.F_self (Φ t y.1).1 ∧ Dg.F_self (Φ t y.1).1 ≤ 5 / 2 := by
    intro y hy
    obtain ⟨hy_rad, T, hT_neg, hT_a, hT_1⟩ := hy
    refine ⟨T, hT_neg, hT_a, hT_1, fun t ht => ?_⟩
    have hdisp : |S.r_sm (Φ t y.1).1 - S.r_sm y.1.1| ≤ 4 := hr_disp y.1 t
    have htri : |S.r_sm (Φ t y.1).1 - r₀| ≤ |S.r_sm (Φ t y.1).1 - S.r_sm y.1.1| + |S.r_sm y.1.1 - r₀| := by
      have : S.r_sm (Φ t y.1).1 - r₀ = (S.r_sm (Φ t y.1).1 - S.r_sm y.1.1) + (S.r_sm y.1.1 - r₀) := by ring
      rw [this]; exact abs_add_le _ _
    have hF_lo : a_low ≤ Dg.F_self (Φ t y.1).1 := hT_a.le.trans (hF_mono y.1 ht.1)
    have hF_hi : Dg.F_self (Φ t y.1).1 ≤ 5 / 2 := by
      have h1 : Dg.F_self (Φ t y.1).1 ≤ Dg.F_self (Φ 0 y.1).1 := hF_mono y.1 ht.2
      rw [hΦ0] at h1
      exact h1.trans ((hDg_mid y.1).mpr y.2).le
    exact ⟨by linarith, hF_lo, hF_hi⟩
  -- Radial bound `|r_sm (γ θ) - r₀| < 12` for ALL `θ ∈ ℝ`!
  have hγ_rad : ∀ θ : ℝ, |S.r_sm (γ θ).1.1 - r₀| < 12 := by
    intro θ
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    let l : ℤ := ⌊(θ + δ_keep) / (2 * Real.pi)⌋
    let θ' : ℝ := θ - (l : ℝ) * (2 * Real.pi)
    have hθ'_eq : γ θ = γ θ' := by
      have h1 : γ (θ - (l : ℝ) * (2 * Real.pi)) = γ θ :=
        periodic_eq_of_cos_sin_eq hγ_per
          (by rw [show θ - (l : ℝ) * (2 * Real.pi) = θ + ((-l : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
                Real.cos_add_int_mul_two_pi])
          (by rw [show θ - (l : ℝ) * (2 * Real.pi) = θ + ((-l : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
                Real.sin_add_int_mul_two_pi])
      exact h1.symm
    have hθ'_bounds : -δ_keep ≤ θ' ∧ θ' < 2 * Real.pi - δ_keep := by
      have h1 := Int.floor_le ((θ + δ_keep) / (2 * Real.pi))
      have h2 := Int.lt_floor_add_one ((θ + δ_keep) / (2 * Real.pi))
      rw [le_div_iff₀ h2pi_pos] at h1; rw [div_lt_iff₀ h2pi_pos] at h2
      exact ⟨by dsimp [θ']; linarith, by dsimp [θ']; linarith⟩
    rw [hθ'_eq]
    by_cases hle : θ' ≤ δ_keep
    · rw [hγ_arc θ' ⟨hθ'_bounds.1, hle⟩]
      have hs_d : θ' ∈ Set.Icc (-d_arc) d_arc := ⟨by linarith [hθ'_bounds.1], by linarith⟩
      rw [hγarc_val θ' hs_d]
      have hn : w2TradeCrossVec d_arc v θ' ∈ Metric.closedBall (0 : Euc5) R_ball := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (w2_trade_cross_vec_norm d_arc hd_pos v hv_norm θ' (abs_le.mpr hs_d)).trans (by linarith)
      have h1 : |S.r_sm (Φ (τ (γ_chart θ')) (γ_chart θ')).1 - S.r_sm (γ_chart θ').1| ≤ 4 :=
        hr_disp (γ_chart θ') (τ (γ_chart θ'))
      have h2 := hR_rad _ hn
      have htri : |S.r_sm (Φ (τ (γ_chart θ')) (γ_chart θ')).1 - r₀| ≤
          |S.r_sm (Φ (τ (γ_chart θ')) (γ_chart θ')).1 - S.r_sm (γ_chart θ').1| + |S.r_sm (γ_chart θ').1 - r₀| := by
        have : S.r_sm (Φ (τ (γ_chart θ')) (γ_chart θ')).1 - r₀ =
            (S.r_sm (Φ (τ (γ_chart θ')) (γ_chart θ')).1 - S.r_sm (γ_chart θ').1) + (S.r_sm (γ_chart θ').1 - r₀) := by ring
        rw [this]; exact abs_add_le _ _
      linarith
    · exact (hγ_O θ' ⟨(not_le.mp hle).le, hθ'_bounds.2.le⟩).1
  -- Smoothness and properties of `τ_arc s := τ (γ_chart s)` on `Ioo (-2*δ_keep) (2*δ_keep)`.
  let τ_arc : ℝ → ℝ := fun s => τ (γ_chart s)
  have hτ_arc_sm : ContDiffOn ℝ ∞ τ_arc (Set.Ioo (-2 * δ_keep) (2 * δ_keep)) := by
    refine contMDiffOn_iff_contDiffOn.mp ?_
    intro s hs
    have hs_open : s ∈ Set.Ioo (-d_arc) d_arc := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 := hγc_sm_open.contMDiffAt (isOpen_Ioo.mem_nhds hs_open)
    have h2 := hτ_sm.contMDiffAt (hG_open.mem_nhds (hγc_in_G s ⟨hs_open.1.le, hs_open.2.le⟩))
    exact (h2.comp s h1).contMDiffWithinAt
  have hτ_arc_prop : ∀ s ∈ Set.Icc (-δ_keep) δ_keep,
      0 < τ_arc s ∧ (γ s).1 = Φ (τ_arc s) (φ.symm (w2TradeCrossVec d_arc v s)) ∧
      (∀ t ∈ Set.Icc 0 (τ_arc s),
        |S.r_sm (Φ t (φ.symm (w2TradeCrossVec d_arc v s))).1 - r₀| ≤ 16 ∧
        a_low ≤ Dg.F_self (Φ t (φ.symm (w2TradeCrossVec d_arc v s))).1 ∧
        Dg.F_self (Φ t (φ.symm (w2TradeCrossVec d_arc v s))).1 ≤ 5 / 2) := by
    intro s hs
    have hs_d : s ∈ Set.Icc (-d_arc) d_arc := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hB := hB_hit (γ_chart s) (hγc_in_G s hs_d) (hγc_in_B s hs_d)
    have hτ_pos : 0 < τ_arc s := by
      refine lt_of_le_of_ne hB.1 fun h0 => ?_
      have hhit := (hτ_hit (γ_chart s) (hγc_in_G s hs_d)).1
      change Dg.F_self (Φ (τ_arc s) (γ_chart s)).1 = 5 / 2 at hhit
      rw [← h0, hΦ0] at hhit
      have hF1 := (hγc_prop s hs_d).1
      change Dg.F_self (γ_chart s).1 = Dg.F_self p.1 + d_arc ^ 2 at hF1
      rw [hp_F] at hF1; linarith
    refine ⟨hτ_pos, ?_, fun t ht => ?_⟩
    · rw [hγ_arc s hs, hγarc_val s hs_d]
    · have hK := hB.2.1 t ht
      have hrK : |S.r_sm (Φ t (γ_chart s)).1 - r₀| ≤ 16 := by
        have h1 : |S.r_sm (Φ t (γ_chart s)).1 - r₀| ≤ 12 + 4 := hK.1
        linarith
      exact ⟨hrK, hK.2.1, hK.2.2⟩
  -- Backward limit and trap at `θ = 0`.
  have h0_eq : (γ 0).1 = Φ (τ_arc 0) (γ_chart 0) :=
    (hτ_arc_prop 0 ⟨by linarith, by linarith⟩).2.1
  have h0_lim : Tendsto (fun t : ℝ => Φ (-t) (γ 0).1) atTop (𝓝 p) := by
    have hshift : (fun t : ℝ => Φ (-t) (γ 0).1) = fun t => Φ (-(t - τ_arc 0)) (γ_chart 0) := funext fun t => by
      rw [h0_eq, hΦadd]; congr 1; ring
    rw [hshift]
    exact hγc_lim0.comp (tendsto_id.atTop_add tendsto_const_nhds)
  have h0_trap : ∀ t : ℝ, 0 ≤ t →
      |S.r_sm (Φ (-t) (γ 0).1).1 - r₀| ≤ 16 ∧
      a_low ≤ Dg.F_self (Φ (-t) (γ 0).1).1 ∧
      Dg.F_self (Φ (-t) (γ 0).1).1 ≤ 5 / 2 := by
    intro t ht
    have hdisp : |S.r_sm (Φ (-t) (γ 0).1).1 - S.r_sm (γ 0).1.1| ≤ 4 := hr_disp (γ 0).1 (-t)
    have hrad0 := hγ_rad 0
    have htri : |S.r_sm (Φ (-t) (γ 0).1).1 - r₀| ≤
        |S.r_sm (Φ (-t) (γ 0).1).1 - S.r_sm (γ 0).1.1| + |S.r_sm (γ 0).1.1 - r₀| := by
      have : S.r_sm (Φ (-t) (γ 0).1).1 - r₀ =
          (S.r_sm (Φ (-t) (γ 0).1).1 - S.r_sm (γ 0).1.1) + (S.r_sm (γ 0).1.1 - r₀) := by ring
      rw [this]; exact abs_add_le _ _
    have hF_hi : Dg.F_self (Φ (-t) (γ 0).1).1 ≤ 5 / 2 := by
      have h1 : Dg.F_self (Φ (-t) (γ 0).1).1 ≤ Dg.F_self (Φ 0 (γ 0).1).1 := hF_mono (γ 0).1 (neg_nonpos.mpr ht)
      rw [hΦ0] at h1
      exact h1.trans ((hDg_mid (γ 0).1).mpr (γ 0).2).le
    have hF_ge1 : 1 ≤ Dg.F_self (Φ (-t) (γ 0).1).1 := by
      have hlim_F : Tendsto (fun s : ℝ => (Dg.F_self ∘ Subtype.val) (Φ (-s) (γ 0).1)) atTop (𝓝 (Dg.F_self p.1)) :=
        (Dg.F_self_smooth_int.continuous.tendsto p).comp h0_lim
      rw [hp_F] at hlim_F
      exact le_of_tendsto hlim_F (Filter.eventually_atTop.mpr ⟨t, fun s hs =>
        hF_mono (γ 0).1 (neg_le_neg hs)⟩)
    exact ⟨by linarith, ha_lt.le.trans hF_ge1, hF_hi⟩
  -- Off-zero backward escape for ALL `θ ∈ Ico 0 (2*π) \ {0}`.
  have hoff_esc : ∀ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), θ ≠ 0 →
      ∃ T < 0, a_low < Dg.F_self (Φ T (γ θ).1).1 ∧ Dg.F_self (Φ T (γ θ).1).1 < 1 ∧
        ∀ t ∈ Set.Icc T 0, |S.r_sm (Φ t (γ θ).1).1 - r₀| ≤ 16 ∧
          a_low ≤ Dg.F_self (Φ t (γ θ).1).1 ∧ Dg.F_self (Φ t (γ θ).1).1 ≤ 5 / 2 := by
    intro θ hθ hne
    have hyO : γ θ ∈ O := by
      by_cases h1 : θ ≤ δ_keep
      · rw [hγ_arc θ ⟨by linarith [hθ.1], h1⟩]
        exact hγarc_O θ ⟨by linarith [hθ.1], by linarith⟩ hne
      · by_cases h2 : 2 * Real.pi - δ_keep ≤ θ
        · have hEq : γ θ = γ (θ - 2 * Real.pi) := by
            rw [← hγ_per (θ - 2 * Real.pi), sub_add_cancel]
          rw [hEq, hγ_arc (θ - 2 * Real.pi) ⟨by linarith, by linarith [hθ.2]⟩]
          exact hγarc_O (θ - 2 * Real.pi) ⟨by linarith, by linarith [hθ.2]⟩ (by linarith [hθ.2])
        · exact hγ_O θ ⟨(not_le.mp h1).le, (not_le.mp h2).le⟩
    exact hO_trap (γ θ) hyO
  refine ⟨{
    γ := γ
    hγ_sm := hγ_sm
    hγ_per := hγ_per
    hγ_imm := hγ_imm
    hγ_inj := hγ_inj
    hγ_rad := hγ_rad
    Y := Y
    Φ := Φ
    a_low := a_low
    ha_gt := ha_gt
    ha_lt := ha_lt
    hYX := fun x hr ha hb => hYX_K x ⟨by change |S.r_sm x.1 - r₀| ≤ 12 + 4; linarith, ha, hb⟩
    hΦ0 := hΦ0
    hΦadd := hΦadd
    hΦsm := hΦsm
    hΦcurve := hΦcurve
    hF_mono := hF_mono
    hr_disp := hr_disp
    φ := φ
    R_ball := R_ball
    d_arc := d_arc
    δ_keep := δ_keep
    v := v
    τ_arc := τ_arc
    hφ_ma := hφ_ma
    hφ_src := hp_src
    hφ_zero := hp_zero
    hφ_symm0 := hp_symm0
    hd_pos := hd_pos
    hdR := hdR
    hR_cb := hR_cb
    hR_F := hR_F
    hR_model := hR_model
    hR_rad := hR_rad
    hR_a := hR_a
    hR_b := hR_b
    hv_norm := hv_norm
    hδk_pos := hδk_pos
    hδk_le := hδk_le
    hτ_sm := hτ_arc_sm
    hτ_arc := hτ_arc_prop
    h0_lim := h0_lim
    h0_trap := h0_trap
    hoff_esc := hoff_esc }, hγ_C⟩

end BeltCircleSingle

/-! ## Countable Pairwise-Disjoint Family Across All Index-1 & Index-4 Critical Points -/

section BeltCircleFamily

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- Construct pairwise-disjoint smooth embedded belt-crossing circles in `M_{5/2}` simultaneously
for ALL index-1 critical points (forward) and ALL index-4 critical points (reverse) of an
exact-leveled `morseGrad2`-adapted `WallTrappedSelfIndexedStructure`! -/
theorem w2_swarm_belt_circle_family_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C_col : CappedBoundaryCollarData5D S)
    (hNo05 : W2No05 S.toBoundedSpread)
    (hEnd : HasControlledEndPaths5D S.toBoundedSpread 1)
    (hSame : W2SameLevel S.toBoundedSpread)
    (φ_p : {p : CappedInterior U // IsCriticalPt 5 (S.F_self ∘ Subtype.val) p} →
      OpenPartialHomeomorph (CappedInterior U) Euc5)
    (R_p : {p : CappedInterior U // IsCriticalPt 5 (S.F_self ∘ Subtype.val) p} → ℝ)
    (hφ_src : ∀ p, p.1 ∈ (φ_p p).source)
    (hφ_zero : ∀ p, φ_p p p.1 = 0)
    (hφ_sm : ∀ p, ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (φ_p p) (φ_p p).source)
    (hφs_sm : ∀ p, ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (φ_p p).symm (φ_p p).target)
    (hφ_quad : ∀ p, ∀ y ∈ (φ_p p).target,
      S.F_self ((φ_p p).symm y).1 = S.F_self p.1.1 + morseQuad (S.critIdx p.1).1 5 y)
    (hR_pos : ∀ p, 0 < R_p p)
    (hR_cb : ∀ p, Metric.closedBall (0 : Euc5) (R_p p) ⊆ (φ_p p).target)
    (hR_model : ∀ p, ∀ y ∈ Metric.closedBall (0 : Euc5) (R_p p / 2),
      chartVec (φ_p p) S.X_self.toFun y = morseGrad2 (S.critIdx p.1).1 y) :
    let I₁ := {p : CappedInterior U // IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧ (S.critIdx p).1 = 1}
    let I₄ := {p : CappedInterior U // IsCriticalPt 5 (S.F_self ∘ Subtype.val) p ∧ (S.critIdx p).1 = 4}
    ∃ (dataLo : ∀ i : I₁, W2SwarmBeltCircleData5D S (W2DirectedMorseData5D.forward S) i.1)
      (dataHi : ∀ j : I₄, W2SwarmBeltCircleData5D S (W2DirectedMorseData5D.reverse S) j.1),
      (∀ i₁ i₂ : I₁, i₁ ≠ i₂ → ∀ θ₁ θ₂ : ℝ, (dataLo i₁).γ θ₁ ≠ (dataLo i₂).γ θ₂) ∧
      (∀ j₁ j₂ : I₄, j₁ ≠ j₂ → ∀ θ₁ θ₂ : ℝ, (dataHi j₁).γ θ₁ ≠ (dataHi j₂).γ θ₂) ∧
      (∀ (i : I₁) (j : I₄) (θ₁ θ₂ : ℝ), (dataLo i).γ θ₁ ≠ (dataHi j).γ θ₂) := by
  classical
  intro I₁ I₄
  let M := CappedInterior U
  let M4 := S.toBoundedSpread.intermediateLevel 2
  letI : ChartedSpace Euc4 M4 := S.toBoundedSpread.intermediateLevelChartedSpace 2
  letI : IsManifold (𝓘(ℝ, Euc4)) ∞ M4 := S.toBoundedSpread.intermediateLevel_isManifold 2
  let Df := W2DirectedMorseData5D.forward S
  let Dr := W2DirectedMorseData5D.reverse S
  have hφ_ma : ∀ p, φ_p p ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M := fun p =>
    mem_maximalAtlas_of_contMDiffOn (φ_p p) (hφ_sm p) (hφs_sm p)
  -- Forward hypotheses:
  have hf_mid : ∀ w : M, Df.F_self w.1 = 5 / 2 ↔ S.F_self w.1 = ((2 : Fin 5).1 : ℝ) + 1 / 2 :=
    fun w => by change S.F_self w.1 = 5 / 2 ↔ S.F_self w.1 = (2 : ℝ) + 1 / 2; norm_num
  have hf_reg : ∀ w : M, Df.F_self w.1 = 5 / 2 → ¬ IsCriticalPt 5 (Df.F_self ∘ Subtype.val) w :=
    fun w hw => S.toBoundedSpread.regular_five_levels 2 w ((hf_mid w).mp hw)
  have hf_low : ∀ w : M, IsCriticalPt 5 (Df.F_self ∘ Subtype.val) w → Df.F_self w.1 ≤ 5 / 2 → (Df.critIdx w).1 ≤ 2 := by
    intro w hw hle
    have hF : S.F_self w.1 = ((S.critIdx w).1 : ℝ) := hSame w hw
    change S.F_self w.1 ≤ 5 / 2 at hle
    rw [hF] at hle
    have : ((S.critIdx w).1 : ℝ) < 3 := by linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have hf_charts : ∀ q : M, IsCriticalPt 5 (Df.F_self ∘ Subtype.val) q →
      ∃ (φ : OpenPartialHomeomorph M Euc5) (ρ : ℝ),
        φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M ∧
        q ∈ φ.source ∧ φ q = 0 ∧ 0 < ρ ∧ Metric.closedBall (0 : Euc5) ρ ⊆ φ.target ∧
        (∀ y ∈ Metric.closedBall (0 : Euc5) ρ,
          Df.F_self (φ.symm y).1 = Df.F_self q.1 + morseQuad (Df.critIdx q).1 5 y) ∧
        (∀ y ∈ Metric.closedBall (0 : Euc5) ρ,
          chartVec φ Df.X_self.toFun y = morseGrad2 (Df.critIdx q).1 y) := by
    intro q hq
    let qp : {p : M // IsCriticalPt 5 (S.F_self ∘ Subtype.val) p} := ⟨q, hq⟩
    have hsub : Metric.closedBall (0 : Euc5) (R_p qp / 2) ⊆ (φ_p qp).target :=
      (Metric.closedBall_subset_closedBall (half_le_self (hR_pos qp).le)).trans (hR_cb qp)
    exact ⟨φ_p qp, R_p qp / 2, hφ_ma qp, hφ_src qp, hφ_zero qp, half_pos (hR_pos qp), hsub,
      fun y hy => hφ_quad qp y (hsub hy), hR_model qp⟩
  have hf_no_below1 : ∀ x : M, S.F_self x.1 < 1 → ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) x := by
    intro x hx hcrit
    have h0 := (hNo05 x hcrit).1
    have hF : S.F_self x.1 = ((S.critIdx x).1 : ℝ) := hSame x hcrit
    rw [hF] at hx
    have h1 : (1 : ℝ) ≤ ((S.critIdx x).1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    linarith
  have hf_bridge : ∀ (K_fix : Set M), IsCompact K_fix → ∀ (r₀ : ℝ),
      (∀ z ∈ K_fix, |S.r_sm z.1 - r₀| < 1) →
      ∃ a : ℝ, -(1 / 2 : ℝ) < a ∧ a < 1 ∧
        (∀ z ∈ K_fix, a < Df.F_self z.1) ∧
        (∀ z₁ z₂ : M, z₁ ∈ K_fix → z₂ ∈ K_fix →
          Df.F_self z₁.1 < 1 → Df.F_self z₂.1 < 1 →
          (∃ β : Path z₁.1 z₂.1, ∀ t, |S.r_sm (β t) - r₀| ≤ 1) →
          ∃ α : Path z₁ z₂, ∀ t,
            |S.r_sm (α t).1 - r₀| < 7 ∧ a < Df.F_self (α t).1 ∧ Df.F_self (α t).1 < 1) := by
    intro K_fix hKfix r₀ hKrad
    obtain ⟨a, clamp, ha1, ha2, hcl_cont, _, hcl_int, hcl_fix, hcl_r, hcl_a, hcl_lt⟩ :=
      w2_swarm_uniform_bottom_clamp_5d S C_col (r₀ + 8) 1 (by norm_num) K_fix hKfix
    refine ⟨a, ha1, ha2, fun z hz => ?_, fun z₁ z₂ hz₁ hz₂ hF₁ hF₂ ⟨β, hβ⟩ => ?_⟩
    · have hr8 : S.r_sm z.1 ≤ r₀ + 8 := by linarith [(abs_lt.mp (hKrad z hz)).2]
      have h1 := hcl_a z.1 hr8
      rwa [hcl_fix z hz] at h1
    · obtain ⟨x₁, μ₁, hμ₁⟩ := w2_exists_trade_descend_to_bottom_5d S C_col r₀ 1 1 (by norm_num) (by norm_num)
        (fun x _ hlt => hf_no_below1 x hlt) z₁ (hKrad z₁ hz₁).le hF₁
      obtain ⟨x₂, μ₂, hμ₂⟩ := w2_exists_trade_descend_to_bottom_5d S C_col r₀ 1 1 (by norm_num) (by norm_num)
        (fun x _ hlt => hf_no_below1 x hlt) z₂ (hKrad z₂ hz₂).le hF₂
      obtain ⟨α₀, hα₀⟩ := w2_exists_trade_lower_bridge_5d S hEnd z₁ z₂ x₁ x₂ μ₁ μ₂ β r₀ 5 1 (by norm_num)
        (fun t => ⟨by linarith [(hμ₁ t).1], (hμ₁ t).2⟩)
        (fun t => ⟨by linarith [(hμ₂ t).1], (hμ₂ t).2⟩)
        (fun t => (hβ t).trans (by norm_num))
      let α : Path z₁ z₂ := {
        toFun := fun t => ⟨clamp (α₀ t).1, hcl_int (α₀ t)⟩
        continuous_toFun := (hcl_cont.comp (continuous_subtype_val.comp α₀.continuous)).subtype_mk _
        source' := Subtype.ext (by change clamp (α₀ 0).1 = z₁.1; rw [α₀.source]; exact hcl_fix z₁ hz₁)
        target' := Subtype.ext (by change clamp (α₀ 1).1 = z₂.1; rw [α₀.target]; exact hcl_fix z₂ hz₂) }
      refine ⟨α, fun t => ?_⟩
      have hr7 : |S.r_sm (α₀ t).1 - r₀| < 7 := by linarith [(hα₀ t).1]
      have hr8 : S.r_sm (α₀ t).1 ≤ r₀ + 8 := by linarith [(abs_lt.mp hr7).2]
      exact ⟨by change |S.r_sm (clamp (α₀ t).1) - r₀| < 7; rw [hcl_r (α₀ t).1 hr8]; exact hr7,
        hcl_a (α₀ t).1 hr8, hcl_lt (α₀ t).1 hr8 (hα₀ t).2⟩
  -- Reverse hypotheses:
  have hr_mid : ∀ w : M, Dr.F_self w.1 = 5 / 2 ↔ S.F_self w.1 = ((2 : Fin 5).1 : ℝ) + 1 / 2 := fun w => by
    change 5 - S.F_self w.1 = 5 / 2 ↔ S.F_self w.1 = (2 : ℝ) + 1 / 2
    constructor <;> intro h <;> linarith
  have hr_reg : ∀ w : M, Dr.F_self w.1 = 5 / 2 → ¬ IsCriticalPt 5 (Dr.F_self ∘ Subtype.val) w := fun w hw hc =>
    S.toBoundedSpread.regular_five_levels 2 w ((hr_mid w).mp hw) ((w2_reverse_crit_iff S w).mp hc)
  have hr_low : ∀ w : M, IsCriticalPt 5 (Dr.F_self ∘ Subtype.val) w → Dr.F_self w.1 ≤ 5 / 2 → (Dr.critIdx w).1 ≤ 2 := by
    intro w hw hle
    have hc := (w2_reverse_crit_iff S w).mp hw
    have hF : S.F_self w.1 = ((S.critIdx w).1 : ℝ) := hSame w hc
    change 5 - S.F_self w.1 ≤ 5 / 2 at hle
    rw [hF] at hle
    have hge3 : (3 : ℕ) ≤ (S.critIdx w).1 := by
      have : (2 : ℝ) < ((S.critIdx w).1 : ℝ) := by linarith
      exact Nat.succ_le_of_lt (by exact_mod_cast this)
    change 5 - (S.critIdx w).1 ≤ 2; omega
  have hr_charts : ∀ q : M, IsCriticalPt 5 (Dr.F_self ∘ Subtype.val) q →
      ∃ (φ : OpenPartialHomeomorph M Euc5) (ρ : ℝ),
        φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M ∧
        q ∈ φ.source ∧ φ q = 0 ∧ 0 < ρ ∧ Metric.closedBall (0 : Euc5) ρ ⊆ φ.target ∧
        (∀ y ∈ Metric.closedBall (0 : Euc5) ρ,
          Dr.F_self (φ.symm y).1 = Dr.F_self q.1 + morseQuad (Dr.critIdx q).1 5 y) ∧
        (∀ y ∈ Metric.closedBall (0 : Euc5) ρ,
          chartVec φ Dr.X_self.toFun y = morseGrad2 (Dr.critIdx q).1 y) := by
    intro q hq
    have hqc : IsCriticalPt 5 (S.F_self ∘ Subtype.val) q := (w2_reverse_crit_iff S q).mp hq
    let qp : {p : M // IsCriticalPt 5 (S.F_self ∘ Subtype.val) p} := ⟨q, hqc⟩
    have hsub : Metric.closedBall (0 : Euc5) (R_p qp / 2) ⊆ (φ_p qp).target :=
      (Metric.closedBall_subset_closedBall (half_le_self (hR_pos qp).le)).trans (hR_cb qp)
    obtain ⟨ψ, hψ_ma, hq_src, hq_0, _, hψ_cb, _, hψ_F, hψ_mod⟩ :=
      w2_reverse_exact_morse_ball_5d (S.F_self ∘ Subtype.val) S.X_self q (Nat.le_of_lt_succ (S.critIdx q).2)
        (φ_p qp) (hφ_ma qp) (hφ_src qp) (hφ_zero qp) (half_pos (hR_pos qp)) hsub
        (fun y hy => hφ_quad qp y (hsub hy)) (hR_model qp)
    exact ⟨ψ, R_p qp / 2, hψ_ma, hq_src, hq_0, half_pos (hR_pos qp), hψ_cb, hψ_F, hψ_mod⟩
  have hr_no_above4 : ∀ x : M, 4 < S.F_self x.1 → ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) x := by
    intro x hx hcrit
    have h5 : (S.critIdx x).1 ≠ 5 := (hNo05 x hcrit).2
    have hF : S.F_self x.1 = ((S.critIdx x).1 : ℝ) := hSame x hcrit
    rw [hF] at hx
    have hle4 : (S.critIdx x).1 ≤ 4 := by have := (S.critIdx x).2; omega
    have hle4' : ((S.critIdx x).1 : ℝ) ≤ 4 := by exact_mod_cast hle4
    linarith
  have hr_bridge : ∀ (K_fix : Set M), IsCompact K_fix → ∀ (r₀ : ℝ),
      (∀ z ∈ K_fix, |S.r_sm z.1 - r₀| < 1) →
      ∃ a : ℝ, -(1 / 2 : ℝ) < a ∧ a < 1 ∧
        (∀ z ∈ K_fix, a < Dr.F_self z.1) ∧
        (∀ z₁ z₂ : M, z₁ ∈ K_fix → z₂ ∈ K_fix →
          Dr.F_self z₁.1 < 1 → Dr.F_self z₂.1 < 1 →
          (∃ β : Path z₁.1 z₂.1, ∀ t, |S.r_sm (β t) - r₀| ≤ 1) →
          ∃ α : Path z₁ z₂, ∀ t,
            |S.r_sm (α t).1 - r₀| < 7 ∧ a < Dr.F_self (α t).1 ∧ Dr.F_self (α t).1 < 1) := by
    intro K_fix hKfix r₀ hKrad
    obtain ⟨b, clamp, hb1, hb2, hcl_cont, _, hcl_int, hcl_fix, hcl_r, hcl_b, hcl_gt⟩ :=
      w2_swarm_uniform_top_clamp_5d S C_col (r₀ + 8) 4 (by norm_num) K_fix hKfix
    refine ⟨5 - b, by linarith, by linarith, fun z hz => ?_, fun z₁ z₂ hz₁ hz₂ hF₁ hF₂ ⟨β, hβ⟩ => ?_⟩
    · have hr8 : S.r_sm z.1 ≤ r₀ + 8 := by linarith [(abs_lt.mp (hKrad z hz)).2]
      have h1 := hcl_b z.1 hr8
      rw [hcl_fix z hz] at h1
      change 5 - b < 5 - S.F_self z.1; linarith
    · have hF₁' : 4 < S.F_self z₁.1 := by change 5 - S.F_self z₁.1 < 1 at hF₁; linarith
      have hF₂' : 4 < S.F_self z₂.1 := by change 5 - S.F_self z₂.1 < 1 at hF₂; linarith
      obtain ⟨x₁, μ₁, hμ₁⟩ := w2_swarm_ascend_to_top_5d S C_col r₀ 1 4 (by norm_num) (by norm_num)
        (fun x _ hgt => hr_no_above4 x hgt) z₁ (hKrad z₁ hz₁).le hF₁'
      obtain ⟨x₂, μ₂, hμ₂⟩ := w2_swarm_ascend_to_top_5d S C_col r₀ 1 4 (by norm_num) (by norm_num)
        (fun x _ hgt => hr_no_above4 x hgt) z₂ (hKrad z₂ hz₂).le hF₂'
      obtain ⟨α₀, hα₀⟩ := w2_swarm_upper_bridge_5d S hEnd z₁ z₂ x₁ x₂ μ₁ μ₂ β r₀ 5 4 (by norm_num)
        (fun t => ⟨by linarith [(hμ₁ t).1], (hμ₁ t).2⟩)
        (fun t => ⟨by linarith [(hμ₂ t).1], (hμ₂ t).2⟩)
        (fun t => (hβ t).trans (by norm_num))
      let α : Path z₁ z₂ := {
        toFun := fun t => ⟨clamp (α₀ t).1, hcl_int (α₀ t)⟩
        continuous_toFun := (hcl_cont.comp (continuous_subtype_val.comp α₀.continuous)).subtype_mk _
        source' := Subtype.ext (by change clamp (α₀ 0).1 = z₁.1; rw [α₀.source]; exact hcl_fix z₁ hz₁)
        target' := Subtype.ext (by change clamp (α₀ 1).1 = z₂.1; rw [α₀.target]; exact hcl_fix z₂ hz₂) }
      refine ⟨α, fun t => ?_⟩
      have hr7 : |S.r_sm (α₀ t).1 - r₀| < 7 := by linarith [(hα₀ t).1]
      have hr8 : S.r_sm (α₀ t).1 ≤ r₀ + 8 := by linarith [(abs_lt.mp hr7).2]
      refine ⟨by change |S.r_sm (clamp (α₀ t).1) - r₀| < 7; rw [hcl_r (α₀ t).1 hr8]; exact hr7, ?_, ?_⟩
      · change 5 - b < 5 - S.F_self (clamp (α₀ t).1); linarith [hcl_b (α₀ t).1 hr8]
      · change 5 - S.F_self (clamp (α₀ t).1) < 1; linarith [hcl_gt (α₀ t).1 hr8 (hα₀ t).2]
  -- Countable enumeration of `I_all := I₁ ⊕ I₄` into `ℕ`:
  let I_all := I₁ ⊕ I₄
  have hI₁_cnt : Countable I₁ :=
    (S.toBoundedSpread.crit_countable.mono fun w hw => hw.1).to_subtype
  have hI₄_cnt : Countable I₄ :=
    (S.toBoundedSpread.crit_countable.mono fun w hw => hw.1).to_subtype
  haveI : Countable I_all := instCountableSum
  obtain ⟨enc, henc_inj⟩ := Countable.exists_injective_nat I_all
  let invEnc (n : ℕ) : Option I_all :=
    if h : ∃ x : I_all, enc x = n then some h.choose else none
  have hinvEnc_eq : ∀ x : I_all, invEnc (enc x) = some x := fun x => by
    dsimp only [invEnc]
    have h : ∃ y : I_all, enc y = enc x := ⟨x, rfl⟩
    simp only [h, ↓reduceDIte, henc_inj h.choose_spec]
  let SlotOpt : Option I_all → Type
    | none => PUnit
    | some (Sum.inl i) => W2SwarmBeltCircleData5D S Df i.1
    | some (Sum.inr j) => W2SwarmBeltCircleData5D S Dr j.1
  let slotCircleOpt : ∀ o : Option I_all, SlotOpt o → Option (ℝ → M4)
    | none, _ => none
    | some (Sum.inl _), d => some d.γ
    | some (Sum.inr _), d => some d.γ
  have hslot_props : ∀ (o : Option I_all) (s : SlotOpt o) (γ : ℝ → M4),
      slotCircleOpt o s = some γ →
      ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ γ ∧ (∀ θ, γ (θ + 2 * Real.pi) = γ θ) := by
    intro o s γ hγ
    cases o with
    | none => cases hγ
    | some x =>
      cases x with
      | inl i => cases hγ; exact ⟨s.hγ_sm, s.hγ_per⟩
      | inr j => cases hγ; exact ⟨s.hγ_sm, s.hγ_per⟩
  let Slot (n : ℕ) : Type := SlotOpt (invEnc n)
  let slotCircle (n : ℕ) (s : Slot n) : Option (ℝ → M4) := slotCircleOpt (invEnc n) s
  let GoodPrefix (N : ℕ) : Type :=
    { f : ∀ k : Fin N, Slot k.1 //
      ∀ (k₁ k₂ : Fin N), k₁ ≠ k₂ → ∀ (γ₁ γ₂ : ℝ → M4),
        slotCircle k₁.1 (f k₁) = some γ₁ → slotCircle k₂.1 (f k₂) = some γ₂ →
        ∀ θ₁ θ₂ : ℝ, γ₁ θ₁ ≠ γ₂ θ₂ }
  -- Step function: extend `GoodPrefix N` to `GoodPrefix (N + 1)`!
  have hslot_cast : ∀ {a b : ℕ} (hab : a = b) (s : Slot a),
      slotCircle b (cast (congrArg Slot hab) s) = slotCircle a s := by
    intro a b hab s; subst hab; rfl
  let hstep : ∀ N : ℕ, GoodPrefix N → GoodPrefix (N + 1) := fun N ⟨f, hf_disj⟩ => by
    let active : Finset (Fin N) := Finset.univ.filter fun k => (slotCircle k.1 (f k)).isSome
    let e_act : Fin active.card ≃ active := (Fintype.equivFinOfCardEq (Fintype.card_coe active)).symm
    let C_prev : Fin active.card → ℝ → M4 := fun idx =>
      (slotCircle (e_act idx).1.1 (f (e_act idx).1)).get (Finset.mem_filter.mp (e_act idx).2).2
    have hCprev_eq : ∀ idx, slotCircle (e_act idx).1.1 (f (e_act idx).1) = some (C_prev idx) := fun idx =>
      (Option.some_get _).symm
    have hCprev_sm : ∀ idx, ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ (C_prev idx) := fun idx =>
      (hslot_props _ _ _ (hCprev_eq idx)).1
    have hCprev_per : ∀ idx θ, C_prev idx (θ + 2 * Real.pi) = C_prev idx θ := fun idx =>
      (hslot_props _ _ _ (hCprev_eq idx)).2
    have hex_opt : ∀ o : Option I_all, ∃ s : SlotOpt o, ∀ (γN : ℝ → M4), slotCircleOpt o s = some γN →
        ∀ (idx : Fin active.card) (θ₁ θ₂ : ℝ), γN θ₁ ≠ C_prev idx θ₂ := by
      intro o
      cases o with
      | none => exact ⟨PUnit.unit, fun _ h => by cases h⟩
      | some x =>
        cases x with
        | inl i =>
          have hiF : Df.F_self i.1.1 = 1 := by
            have hF : S.F_self i.1.1 = ((S.critIdx i.1).1 : ℝ) := hSame i.1 i.2.1
            change S.F_self i.1.1 = 1; rw [hF, i.2.2]; norm_num
          obtain ⟨bd, hbd_C⟩ := w2_swarm_single_belt_circle_directed_5d S Df (w2_directed_forward_spread S)
            hf_mid hf_reg hf_low hf_charts hf_bridge i.1 i.2.1 i.2.2 hiF C_prev hCprev_sm hCprev_per
          exact ⟨bd, fun γN hγN => by cases hγN; exact hbd_C⟩
        | inr j =>
          have hj_crit : IsCriticalPt 5 (Dr.F_self ∘ Subtype.val) j.1 :=
            (w2_reverse_crit_iff S j.1).mpr j.2.1
          have hj_idx : (Dr.critIdx j.1).1 = 1 := by
            change 5 - (S.critIdx j.1).1 = 1; rw [j.2.2]
          have hjF : Dr.F_self j.1.1 = 1 := by
            have hF : S.F_self j.1.1 = ((S.critIdx j.1).1 : ℝ) := hSame j.1 j.2.1
            change 5 - S.F_self j.1.1 = 1; rw [hF, j.2.2]; norm_num
          obtain ⟨bd, hbd_C⟩ := w2_swarm_single_belt_circle_directed_5d S Dr (w2_directed_reverse_spread S)
            hr_mid hr_reg hr_low hr_charts hr_bridge j.1 hj_crit hj_idx hjF C_prev hCprev_sm hCprev_per
          exact ⟨bd, fun γN hγN => by cases hγN; exact hbd_C⟩
    let sN : Slot N := (hex_opt (invEnc N)).choose
    have hsN_avoid := (hex_opt (invEnc N)).choose_spec
    let f' : ∀ k : Fin (N + 1), Slot k.1 := fun k =>
      if hk : k.1 < N then f ⟨k.1, hk⟩
      else cast (congrArg Slot (by omega : N = k.1)) sN
    refine ⟨f', fun k₁ k₂ hne γ₁ γ₂ hγ₁ hγ₂ θ₁ θ₂ => ?_⟩
    by_cases h1 : k₁.1 < N <;> by_cases h2 : k₂.1 < N
    · dsimp only [f'] at hγ₁ hγ₂
      simp only [h1, h2, ↓reduceDIte] at hγ₁ hγ₂
      exact hf_disj ⟨k₁.1, h1⟩ ⟨k₂.1, h2⟩ (fun h => hne (Fin.ext (congrArg (Fin.val : Fin N → ℕ) h))) γ₁ γ₂ hγ₁ hγ₂ θ₁ θ₂
    · dsimp only [f'] at hγ₁ hγ₂
      simp only [h1, h2, ↓reduceDIte] at hγ₁ hγ₂
      have hγ₂' : slotCircle N sN = some γ₂ := by
        rwa [hslot_cast (by omega : N = k₂.1)] at hγ₂
      have hmem : (⟨k₁.1, h1⟩ : Fin N) ∈ active := by
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [hγ₁]; rfl⟩
      let idx : Fin active.card := e_act.symm ⟨⟨k₁.1, h1⟩, hmem⟩
      have hC_eq : C_prev idx = γ₁ := by
        have h1' := hCprev_eq idx
        rw [Equiv.apply_symm_apply] at h1'
        exact Option.some.inj (h1'.symm.trans hγ₁)
      intro hEq
      exact hsN_avoid γ₂ hγ₂' idx θ₂ θ₁ (by rw [hC_eq, hEq])
    · dsimp only [f'] at hγ₁ hγ₂
      simp only [h1, h2, ↓reduceDIte] at hγ₁ hγ₂
      have hγ₁' : slotCircle N sN = some γ₁ := by
        rwa [hslot_cast (by omega : N = k₁.1)] at hγ₁
      have hmem : (⟨k₂.1, h2⟩ : Fin N) ∈ active := by
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by rw [hγ₂]; rfl⟩
      let idx : Fin active.card := e_act.symm ⟨⟨k₂.1, h2⟩, hmem⟩
      have hC_eq : C_prev idx = γ₂ := by
        have h1' := hCprev_eq idx
        rw [Equiv.apply_symm_apply] at h1'
        exact Option.some.inj (h1'.symm.trans hγ₂)
      intro hEq
      exact hsN_avoid γ₁ hγ₁' idx θ₁ θ₂ (by rw [hC_eq, hEq])
    · exfalso; exact hne (Fin.ext (by omega))
  -- Build coherent tower `tower : ∀ N, GoodPrefix N` by `Nat.rec`!
  let tower : ∀ N : ℕ, GoodPrefix N := Nat.rec
    ⟨fun k => k.elim0, fun k => k.elim0⟩
    (fun N prev => hstep N prev)
  have hcoh : ∀ (N : ℕ) (k : Fin N), (tower (N + 1)).1 ⟨k.1, Nat.lt_succ_of_lt k.2⟩ = (tower N).1 k := by
    intro N k
    change (if hk : k.1 < N then (tower N).1 ⟨k.1, hk⟩ else _) = (tower N).1 k
    simp only [k.2, ↓reduceDIte]
  have hcoh_le : ∀ (M_n N : ℕ) (hMN : M_n ≤ N) (k : Fin M_n),
      (tower N).1 ⟨k.1, lt_of_lt_of_le k.2 hMN⟩ = (tower M_n).1 k := by
    intro M_n N hMN
    induction hMN with
    | refl => intro k; rfl
    | @step N hle ih =>
      intro k
      exact (hcoh N ⟨k.1, lt_of_lt_of_le k.2 hle⟩).trans (ih k)
  let glob (n : ℕ) : Slot n := (tower (n + 1)).1 ⟨n, Nat.lt_succ_self n⟩
  have hglob_disj : ∀ n₁ n₂ : ℕ, n₁ ≠ n₂ → ∀ γ₁ γ₂ : ℝ → M4,
      slotCircle n₁ (glob n₁) = some γ₁ → slotCircle n₂ (glob n₂) = some γ₂ →
      ∀ θ₁ θ₂ : ℝ, γ₁ θ₁ ≠ γ₂ θ₂ := by
    intro n₁ n₂ hne γ₁ γ₂ hγ₁ hγ₂ θ₁ θ₂
    let N := max n₁ n₂ + 1
    have h1 : n₁ < N := Nat.lt_succ_of_le (le_max_left _ _)
    have h2 : n₂ < N := Nat.lt_succ_of_le (le_max_right _ _)
    have hg1 : (tower N).1 ⟨n₁, h1⟩ = glob n₁ := hcoh_le (n₁ + 1) N (Nat.succ_le_succ (le_max_left _ _)) ⟨n₁, Nat.lt_succ_self n₁⟩
    have hg2 : (tower N).1 ⟨n₂, h2⟩ = glob n₂ := hcoh_le (n₂ + 1) N (Nat.succ_le_succ (le_max_right _ _)) ⟨n₂, Nat.lt_succ_self n₂⟩
    exact (tower N).2 ⟨n₁, h1⟩ ⟨n₂, h2⟩ (fun h => hne (congrArg Fin.val h)) γ₁ γ₂
      (by rw [hg1]; exact hγ₁) (by rw [hg2]; exact hγ₂) θ₁ θ₂
  -- Helper: transport `SlotOpt o₁` along `h : o₁ = o₂` preserving `slotCircleOpt`!
  have hcast_opt : ∀ {o₁ o₂ : Option I_all} (h : o₁ = o₂) (s : SlotOpt o₁),
      slotCircleOpt o₁ s = slotCircleOpt o₂ (cast (congrArg SlotOpt h) s) := by
    intro o₁ o₂ h s; subst h; rfl
  let dataLo : ∀ i : I₁, W2SwarmBeltCircleData5D S Df i.1 := fun i =>
    cast (congrArg SlotOpt (hinvEnc_eq (Sum.inl i))) (glob (enc (Sum.inl i)))
  let dataHi : ∀ j : I₄, W2SwarmBeltCircleData5D S Dr j.1 := fun j =>
    cast (congrArg SlotOpt (hinvEnc_eq (Sum.inr j))) (glob (enc (Sum.inr j)))
  have hlo_circ : ∀ i : I₁, slotCircle (enc (Sum.inl i)) (glob (enc (Sum.inl i))) = some (dataLo i).γ := fun i =>
    hcast_opt (hinvEnc_eq (Sum.inl i)) (glob (enc (Sum.inl i)))
  have hhi_circ : ∀ j : I₄, slotCircle (enc (Sum.inr j)) (glob (enc (Sum.inr j))) = some (dataHi j).γ := fun j =>
    hcast_opt (hinvEnc_eq (Sum.inr j)) (glob (enc (Sum.inr j)))
  refine ⟨dataLo, dataHi, ?_, ?_, ?_⟩
  · intro i₁ i₂ hne θ₁ θ₂
    exact hglob_disj (enc (Sum.inl i₁)) (enc (Sum.inl i₂))
      (fun h => hne (Sum.inl.inj (henc_inj h))) _ _ (hlo_circ i₁) (hlo_circ i₂) θ₁ θ₂
  · intro j₁ j₂ hne θ₁ θ₂
    exact hglob_disj (enc (Sum.inr j₁)) (enc (Sum.inr j₂))
      (fun h => hne (Sum.inr.inj (henc_inj h))) _ _ (hhi_circ j₁) (hhi_circ j₂) θ₁ θ₂
  · intro i j θ₁ θ₂
    exact hglob_disj (enc (Sum.inl i)) (enc (Sum.inr j))
      (fun h => by cases henc_inj h) _ _ (hlo_circ i) (hhi_circ j) θ₁ θ₂

end BeltCircleFamily

#print axioms w2_swarm_single_belt_circle_directed_5d
#print axioms w2_swarm_belt_circle_family_5d

end Poincare4DModern.Outer.Close6
