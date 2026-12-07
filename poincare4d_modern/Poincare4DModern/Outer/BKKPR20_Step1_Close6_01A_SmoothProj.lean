-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade01A_SmoothProj.lean (sha256 92f1d9fca35f87eb496fe85f47f261d3970e5f46ab7ef005b18c35b3a0242b1d), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeDiscLowerDescent5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeDiscDirection5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2UpperGrounded5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeLeveledStatement5D
import Poincare4DModern.Outer.WallTrappedMorseSmaleUnconditional5D
import Batteries.Tactic.OpenPrivate

/-!
# Step 1B Swarm Trade 01A — Smooth Regular Hitting Time, Directed Projection & Uniform Collar Clamps

Provides the analytic foundations for constructing smooth embedded belt-crossing circles
on the middle level `M_{5/2}` for BOTH `1 → 3` (forward) and `4 → 2` (reverse) trades:

1. `w2_swarm_regular_hit_time_smooth_5d`: upgrades `w2_regular_hit_time_continuous_5d`
   to `ContMDiffOn ∞` via the inverse function theorem (`ContDiffAt.to_localInverse`),
   exporting shift equivariance `τ (Φ s x) = τ x - s`.
2. `w2_swarm_hit_proj_immersion_5d`: proves that flow-projecting a level-contained smooth
   immersed curve `γ` in `G` yields an immersed curve on the target regular 4-manifold `M_c`.
3. `w2_swarm_directed_projection_smooth_5d`: strengthened smooth forward/backward projection
   working symmetrically for ANY `Dg : W2DirectedMorseData5D S` (`forward` or `reverse`).
4. `w2_swarm_uniform_bottom_clamp_5d` & `w2_swarm_uniform_top_clamp_5d`: uniform vertical
   collar clamps on absolute compact radial sublevels `{r_sm ≤ R}`, fixing any compact interior
   set `K_fix` and conserving `r_sm`.
5. `w2_swarm_top_collar_paths_5d`, `w2_swarm_ascend_to_top_5d`, `w2_swarm_upper_bridge_5d`:
   top-end mirrors of `W2TradeDiscBottomCollar5D` / `LowerDescent5D` / `BottomBridge5D`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer.Close6

open Set Metric Topology Filter Function unitInterval
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

open private w2_eq_top_of_height_one from Poincare4DModern.Outer.BKKPR20_Step1_W2SlabColorEnds5D

/-! ## Part 1 — Smoothness of Regular Hitting Time & Immersion Preservation -/

section SmoothHitTime

variable {M : Type*} [MetricSpace M] [ChartedSpace Euc5 M]
  [IsManifold (𝓘(ℝ, Euc5)) ∞ M]

/-- On the open regular hitting set `G = {x | ∃ t, F (Φ t x) = c ∧ 0 < X.lieDeriv F (Φ t x)}`,
the unique hitting time `τ` is `C^∞` (`ContMDiffOn ∞`) and shift-equivariant `τ (Φ s x) = τ x - s`. -/
theorem w2_swarm_regular_hit_time_smooth_5d
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    (F : M → ℝ) (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    (hmono : ∀ x, Monotone (fun t => F (Φ t x))) (c : ℝ) :
    let G := {x : M | ∃ t : ℝ, F (Φ t x) = c ∧ 0 < X.lieDeriv F (Φ t x)}
    IsOpen G ∧
    ∃ τ : M → ℝ,
      ContMDiffOn (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ τ G ∧
      (∀ x ∈ G, F (Φ (τ x) x) = c ∧ 0 < X.lieDeriv F (Φ (τ x) x)) ∧
      (∀ x ∈ G, ∀ t : ℝ, F (Φ t x) = c → t = τ x) ∧
      (∀ x ∈ G, ∀ s : ℝ, Φ s x ∈ G ∧ τ (Φ s x) = τ x - s) := by
  intro G
  obtain ⟨hG, τ_sub, hτ_cont, hτ_prop, hτ_uniq⟩ :=
    w2_regular_hit_time_continuous_5d X Φ hΦsm hΦcurve F hF hmono c
  let τ : M → ℝ := fun x => if hx : x ∈ G then τ_sub ⟨x, hx⟩ else 0
  have hτ_eq : ∀ x (hx : x ∈ G), τ x = τ_sub ⟨x, hx⟩ := fun x hx => dif_pos hx
  have hτ_hit : ∀ x ∈ G, F (Φ (τ x) x) = c ∧ 0 < X.lieDeriv F (Φ (τ x) x) := fun x hx => by
    rw [hτ_eq x hx]; exact hτ_prop ⟨x, hx⟩
  have hτ_u : ∀ x ∈ G, ∀ t : ℝ, F (Φ t x) = c → t = τ x := fun x hx t ht => by
    rw [hτ_eq x hx]; exact hτ_uniq ⟨x, hx⟩ t ht
  have hτ_shift : ∀ x ∈ G, ∀ s : ℝ, Φ s x ∈ G ∧ τ (Φ s x) = τ x - s := by
    intro x hx s
    have hhit := hτ_hit x hx
    have hmem : Φ s x ∈ G := by
      refine ⟨τ x - s, ?_, ?_⟩
      · rw [hΦadd, sub_add_cancel]; exact hhit.1
      · rw [hΦadd, sub_add_cancel]; exact hhit.2
    refine ⟨hmem, (hτ_u (Φ s x) hmem (τ x - s) ?_).symm⟩
    rw [hΦadd, sub_add_cancel]; exact hhit.1
  have hτ_contAt : ∀ x ∈ G, ContinuousAt τ x := by
    intro x hx
    have h1 : ContinuousAt (fun z : G => τ_sub z) ⟨x, hx⟩ := hτ_cont.continuousAt
    rw [Metric.continuousAt_iff] at h1 ⊢
    intro ε hε
    obtain ⟨δ₁, hδ₁, hsub₁⟩ := h1 ε hε
    obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.isOpen_iff.mp hG x hx
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy => ?_⟩
    have hyG : y ∈ G := hsub₂ (lt_of_lt_of_le hy (min_le_right _ _))
    rw [hτ_eq y hyG, hτ_eq x hx]
    exact hsub₁ (lt_of_lt_of_le hy (min_le_left _ _))
  have hτ_sm : ContMDiffOn (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ τ G := by
    intro x₀ hx₀
    have hhit := hτ_hit x₀ hx₀
    let t₀ : ℝ := τ x₀
    let e := chartAt Euc5 x₀
    have he_ma : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M := IsManifold.chart_mem_maximalAtlas x₀
    have hx₀_src : x₀ ∈ e.source := mem_chart_source Euc5 x₀
    let y₀ : Euc5 := e x₀
    have hy₀_tgt : y₀ ∈ e.target := e.map_source hx₀_src
    let g_loc : Euc5 × ℝ → ℝ := fun p => F (Φ p.2 (e.symm p.1))
    let Ψ : Euc5 × ℝ → Euc5 × ℝ := fun p => (p.1, g_loc p)
    have hgloc_cd : ContDiffAt ℝ ∞ g_loc (y₀, t₀) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc5 × ℝ)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) ∞
          (fun p : Euc5 × ℝ => (p.2, e.symm p.1)) (y₀, t₀) :=
        contDiffAt_snd.contMDiffAt.prodMk
          (((contMDiffOn_symm_of_mem_maximalAtlas he_ma).contMDiffAt
            (e.open_target.mem_nhds hy₀_tgt)).comp (y₀, t₀) contDiffAt_fst.contMDiffAt)
      exact contMDiffAt_iff_contDiffAt.mp ((hF _).comp (y₀, t₀) ((hΦsm _).comp (y₀, t₀) h1))
    have hΨ_cd : ContDiffAt ℝ ∞ Ψ (y₀, t₀) := contDiffAt_fst.prodMk hgloc_cd
    have hΨ_0 : Ψ (y₀, t₀) = (y₀, c) := by
      dsimp only [Ψ, g_loc]
      rw [e.left_inv hx₀_src]
      exact Prod.ext rfl hhit.1
    have hΨ_fd_raw : HasFDerivAt Ψ (fderiv ℝ Ψ (y₀, t₀)) (y₀, t₀) :=
      (hΨ_cd.differentiableAt (by simp)).hasFDerivAt
    have hder_t : HasDerivAt (fun t : ℝ => g_loc (y₀, t)) (X.lieDeriv F (Φ t₀ x₀)) t₀ := by
      have hEq : (fun t : ℝ => g_loc (y₀, t)) = fun t => F (Φ t x₀) := funext fun t => by
        dsimp only [g_loc]; rw [e.left_inv hx₀_src]
      rw [hEq]
      exact (hΦcurve x₀).hasDerivAt_comp isOpen_univ hF (Set.mem_univ t₀)
    have hΨ_inj : Function.Injective (fderiv ℝ Ψ (y₀, t₀)) := by
      intro v₁ v₂ hEq
      have h0 : fderiv ℝ Ψ (y₀, t₀) (v₁ - v₂) = 0 := by rw [map_sub, hEq, sub_self]
      have hfst : (fderiv ℝ Ψ (y₀, t₀) (v₁ - v₂)).1 = (v₁ - v₂).1 := by
        have hd1 : HasFDerivAt (Prod.fst ∘ Ψ) (ContinuousLinearMap.fst ℝ Euc5 ℝ) (y₀, t₀) := hasFDerivAt_fst
        have hd2 : HasFDerivAt (Prod.fst ∘ Ψ) ((ContinuousLinearMap.fst ℝ Euc5 ℝ).comp (fderiv ℝ Ψ (y₀, t₀))) (y₀, t₀) :=
          hasFDerivAt_fst.comp (y₀, t₀) hΨ_fd_raw
        exact congrArg (fun L : Euc5 × ℝ →L[ℝ] Euc5 => L (v₁ - v₂)) (hd2.unique hd1)
      have hv1 : (v₁ - v₂).1 = 0 := by rw [← hfst, h0]; rfl
      have hsnd : (fderiv ℝ Ψ (y₀, t₀) ((0 : Euc5), (v₁ - v₂).2)).2 = X.lieDeriv F (Φ t₀ x₀) * (v₁ - v₂).2 := by
        have hcomp : HasDerivAt (fun t : ℝ => (Ψ (y₀, t)).2) ((fderiv ℝ Ψ (y₀, t₀) ((0 : Euc5), 1)).2) t₀ := by
          have h1 : HasDerivAt (fun t : ℝ => (y₀, t)) ((0 : Euc5), (1 : ℝ)) t₀ :=
            (hasDerivAt_const t₀ y₀).prodMk (hasDerivAt_id t₀)
          exact hasFDerivAt_snd.comp_hasDerivAt t₀ (hΨ_fd_raw.comp_hasDerivAt t₀ h1)
        have hval : (fderiv ℝ Ψ (y₀, t₀) ((0 : Euc5), 1)).2 = X.lieDeriv F (Φ t₀ x₀) := hcomp.unique hder_t
        have hsmul : ((0 : Euc5), (v₁ - v₂).2) = (v₁ - v₂).2 • ((0 : Euc5), (1 : ℝ)) := by ext <;> simp
        rw [hsmul, map_smul]; change (v₁ - v₂).2 * (fderiv ℝ Ψ (y₀, t₀) (0, 1)).2 = _
        rw [hval, mul_comm]
      have hv_eq : v₁ - v₂ = ((0 : Euc5), (v₁ - v₂).2) := Prod.ext hv1 rfl
      rw [hv_eq] at h0
      have hmul0 : X.lieDeriv F (Φ t₀ x₀) * (v₁ - v₂).2 = 0 := by rw [← hsnd, h0]; rfl
      have hv2 : (v₁ - v₂).2 = 0 := (mul_eq_zero.mp hmul0).resolve_left hhit.2.ne'
      exact sub_eq_zero.mp (Prod.ext hv1 hv2)
    let L_Ψ : (Euc5 × ℝ) ≃L[ℝ] (Euc5 × ℝ) :=
      (LinearEquiv.ofBijective (fderiv ℝ Ψ (y₀, t₀)).toLinearMap
        ⟨hΨ_inj, LinearMap.injective_iff_surjective.mp hΨ_inj⟩).toContinuousLinearEquiv
    have hΨ_fd : HasFDerivAt Ψ L_Ψ.toContinuousLinearMap (y₀, t₀) := hΨ_fd_raw
    have hΨ_strict := hΨ_cd.hasStrictFDerivAt' hΨ_fd (by simp)
    let Ψinv := hΨ_cd.localInverse hΨ_fd (by simp)
    have hΨinv_cd : ContDiffAt ℝ ∞ Ψinv (y₀, c) := by
      have := hΨ_cd.to_localInverse hΨ_fd (by simp); rwa [hΨ_0] at this
    have hΨ_left : ∀ᶠ p in 𝓝 (y₀, t₀), Ψinv (Ψ p) = p := hΨ_strict.eventually_left_inverse
    have hloc_cd : ContDiffAt ℝ ∞ (fun y : Euc5 => (Ψinv (y, c)).2) y₀ :=
      contDiffAt_snd.comp y₀ (hΨinv_cd.comp y₀ (contDiffAt_id.prodMk contDiffAt_const))
    have hpair_cont : ContinuousAt (fun x : M => (e x, τ x)) x₀ :=
      (e.continuousAt hx₀_src).prodMk (hτ_contAt x₀ hx₀)
    have hev_eq : τ =ᶠ[𝓝 x₀] fun x => (Ψinv (e x, c)).2 := by
      have h1 : ∀ᶠ x in 𝓝 x₀, Ψinv (Ψ (e x, τ x)) = (e x, τ x) :=
        hpair_cont.eventually hΨ_left
      filter_upwards [h1, e.open_source.mem_nhds hx₀_src, hG.mem_nhds hx₀] with x hx1 hxsrc hxG
      have hΨx : Ψ (e x, τ x) = (e x, c) := by
        dsimp only [Ψ, g_loc]
        rw [e.left_inv hxsrc]
        exact Prod.ext rfl (hτ_hit x hxG).1
      rw [hΨx] at hx1
      exact (congrArg Prod.snd hx1).symm
    have hchart_sm : ContMDiffAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ (fun x => (Ψinv (e x, c)).2) x₀ :=
      hloc_cd.contMDiffAt.comp x₀ ((contMDiffOn_of_mem_maximalAtlas he_ma).contMDiffAt (e.open_source.mem_nhds hx₀_src))
    exact (hchart_sm.congr_of_eventuallyEq hev_eq).contMDiffWithinAt
  exact ⟨hG, τ, hτ_sm, hτ_hit, hτ_u, hτ_shift⟩

/-- Projecting a level-contained smooth immersed curve `γ` in `G` by the flow hitting map
`s ↦ Φ (τ (γ s)) (γ s)` produces an immersed curve in `M` (and therefore in the target regular
4-manifold `{x // F x = c}`)! -/
theorem w2_swarm_hit_proj_immersion_5d
    (X : SmoothVectorField 5 M) (Φ : ℝ → M → M)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦadd : ∀ s t x, Φ s (Φ t x) = Φ (s + t) x)
    (hΦsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ))
    (hΦcurve : ∀ x, X.IsIntegralCurve (fun t => Φ t x) Set.univ)
    (F : M → ℝ) (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {G : Set M} (hG : IsOpen G) {τ : M → ℝ}
    (hτ_sm : ContMDiffOn (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ τ G)
    {γ : ℝ → M} {s₀ : ℝ}
    (hγ_sm : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc5)) ∞ γ s₀)
    (hγG : γ s₀ ∈ G)
    (hXpos : 0 < X.lieDeriv F (γ s₀))
    (hF_const : (fun s => F (γ s)) =ᶠ[𝓝 s₀] fun _ => F (γ s₀))
    (hγ_imm : ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M, γ s₀ ∈ e.source →
      deriv (e ∘ γ) s₀ ≠ 0) :
    ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M,
      Φ (τ (γ s₀)) (γ s₀) ∈ e.source →
      deriv (fun s => e (Φ (τ (γ s)) (γ s))) s₀ ≠ 0 := by
  intro e he hsrc hzero
  let t₀ : ℝ := τ (γ s₀)
  let x₀ : M := γ s₀
  let y₀ : M := Φ t₀ x₀
  let e₀ := chartAt Euc5 x₀
  have he₀_ma : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M := IsManifold.chart_mem_maximalAtlas x₀
  have hx₀_src : x₀ ∈ e₀.source := mem_chart_source Euc5 x₀
  -- Define `ψ s := Φ (-t₀) (Φ (τ (γ s)) (γ s)) = Φ (τ (γ s) - t₀) (γ s)`.
  let g_proj : ℝ → M := fun s => Φ (τ (γ s)) (γ s)
  let ψ : ℝ → M := fun s => Φ (-t₀) (g_proj s)
  have hτγ_sm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s => τ (γ s)) s₀ :=
    (hτ_sm.contMDiffAt (hG.mem_nhds hγG)).comp s₀ hγ_sm
  have hgproj_sm : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc5)) ∞ g_proj s₀ :=
    (hΦsm (t₀, x₀)).comp s₀ (hτγ_sm.prodMk hγ_sm)
  -- First, `deriv (e₀ ∘ ψ) s₀ = 0` because `ψ = Φ (-t₀) ∘ g_proj` and `deriv (e ∘ g_proj) s₀ = 0`!
  have hψ_deriv0 : deriv (e₀ ∘ ψ) s₀ = 0 := by
    have hmap_sm : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (e₀ ∘ Φ (-t₀) ∘ e.symm) (e y₀) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e.symm (e y₀) :=
        (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds (e.map_source hsrc))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ (Φ (-t₀)) y₀ :=
        (hΦsm.comp (contMDiff_const.prodMk contMDiff_id)) y₀
      have h3 : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e₀ x₀ :=
        (contMDiffOn_of_mem_maximalAtlas he₀_ma).contMDiffAt (e₀.open_source.mem_nhds hx₀_src)
      have hΦinv : Φ (-t₀) y₀ = x₀ := by dsimp [y₀]; rw [hΦadd, neg_add_cancel, hΦ0]
      have h3' : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e₀ (Φ (-t₀) y₀) := hΦinv ▸ h3
      have hcomp := h3'.comp y₀ h2
      have h4 : e.symm (e y₀) = y₀ := e.left_inv hsrc
      exact (h4 ▸ hcomp).comp (e y₀) h1
    have hmap_diff : DifferentiableAt ℝ (e₀ ∘ Φ (-t₀) ∘ e.symm) (e y₀) :=
      (contMDiffAt_iff_contDiffAt.mp hmap_sm).differentiableAt (by simp)
    have heg_sm : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc5)) ∞ (e ∘ g_proj) s₀ :=
      ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hsrc)).comp s₀ hgproj_sm
    have heg_diff : DifferentiableAt ℝ (e ∘ g_proj) s₀ :=
      (contMDiffAt_iff_contDiffAt.mp heg_sm).differentiableAt (by simp)
    have hchain := hmap_diff.hasFDerivAt.comp_hasDerivAt s₀ heg_diff.hasDerivAt
    have hev : (e₀ ∘ Φ (-t₀) ∘ e.symm) ∘ (e ∘ g_proj) =ᶠ[𝓝 s₀] e₀ ∘ ψ := by
      filter_upwards [hgproj_sm.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc)] with s hs
      change e₀ (Φ (-t₀) (e.symm (e (g_proj s)))) = e₀ (Φ (-t₀) (g_proj s))
      rw [e.left_inv hs]
    have hzero' : deriv (e ∘ g_proj) s₀ = 0 := hzero
    rw [← hev.deriv_eq, hchain.deriv, hzero', map_zero]
  -- Second, compute `deriv (e₀ ∘ ψ) s₀` from `ψ s = Φ (τ (γ s) - t₀) (γ s)`!
  have hψ_eq : ψ = fun s => Φ (τ (γ s) - t₀) (γ s) := funext fun s => by
    dsimp only [ψ, g_proj]; rw [hΦadd]; ring_nf
  let Ψ_loc : ℝ × Euc5 → Euc5 := fun p => e₀ (Φ p.1 (e₀.symm p.2))
  have hΨloc_sm : ContDiffAt ℝ ∞ Ψ_loc (0, e₀ x₀) := by
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ × Euc5)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) ∞
        (fun p : ℝ × Euc5 => (p.1, e₀.symm p.2)) (0, e₀ x₀) :=
      contDiffAt_fst.contMDiffAt.prodMk
        (((contMDiffOn_symm_of_mem_maximalAtlas he₀_ma).contMDiffAt
          (e₀.open_target.mem_nhds (e₀.map_source hx₀_src))).comp (0, e₀ x₀) contDiffAt_snd.contMDiffAt)
    have hΦ0' : Φ 0 (e₀.symm (e₀ x₀)) = x₀ := by rw [e₀.left_inv hx₀_src, hΦ0]
    have he0_at : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e₀ (Φ 0 (e₀.symm (e₀ x₀))) := by
      rw [hΦ0']; exact (contMDiffOn_of_mem_maximalAtlas he₀_ma).contMDiffAt (e₀.open_source.mem_nhds hx₀_src)
    exact contMDiffAt_iff_contDiffAt.mp (he0_at.comp (0, e₀ x₀) ((hΦsm _).comp (0, e₀ x₀) h1))
  have hΨloc_diff : DifferentiableAt ℝ Ψ_loc (0, e₀ x₀) := hΨloc_sm.differentiableAt (by simp)
  have hdt : fderiv ℝ Ψ_loc (0, e₀ x₀) (1, (0 : Euc5)) = chartVec e₀ X.toFun (e₀ x₀) := by
    have h1 : HasDerivAt (fun t : ℝ => Ψ_loc (t, e₀ x₀)) (fderiv ℝ Ψ_loc (0, e₀ x₀) (1, (0 : Euc5))) 0 := by
      simpa [Function.comp_def] using
        hΨloc_diff.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 (e₀ x₀)))
    have h2 : HasDerivAt (fun t : ℝ => e₀ (Φ t x₀)) (chartVec e₀ X.toFun (e₀ x₀)) 0 := by
      have hc := (hΦcurve x₀).2 0 (Set.mem_univ 0) e₀ he₀_ma (by change Φ 0 x₀ ∈ e₀.source; rw [hΦ0]; exact hx₀_src)
      simpa only [hΦ0] using hc
    have hEq : (fun t : ℝ => Ψ_loc (t, e₀ x₀)) = fun t => e₀ (Φ t x₀) := funext fun t => by
      dsimp only [Ψ_loc]; rw [e₀.left_inv hx₀_src]
    rw [hEq] at h1
    exact h1.unique h2
  have hdx : ∀ v : Euc5, fderiv ℝ Ψ_loc (0, e₀ x₀) ((0 : ℝ), v) = v := by
    intro v
    have hEq : (fun z : Euc5 => Ψ_loc (0, z)) =ᶠ[𝓝 (e₀ x₀)] id := by
      filter_upwards [e₀.open_target.mem_nhds (e₀.map_source hx₀_src)] with z hz
      dsimp only [Ψ_loc]; rw [hΦ0, e₀.right_inv hz]; rfl
    have h1 : HasFDerivAt (fun z : Euc5 => Ψ_loc (0, z))
        ((fderiv ℝ Ψ_loc (0, e₀ x₀)).comp (ContinuousLinearMap.inr ℝ ℝ Euc5)) (e₀ x₀) := by
      have hinr : HasFDerivAt (fun z : Euc5 => ((0 : ℝ), z)) (ContinuousLinearMap.inr ℝ ℝ Euc5) (e₀ x₀) := by
        have h := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (e₀ x₀)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (e₀ x₀))
        have heq : (0 : Euc5 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Euc5) = ContinuousLinearMap.inr ℝ ℝ Euc5 := by
          ext u <;> simp
        rwa [heq] at h
      exact hΨloc_diff.hasFDerivAt.comp (e₀ x₀) hinr
    have h2 : HasFDerivAt (fun z : Euc5 => Ψ_loc (0, z)) (ContinuousLinearMap.id ℝ Euc5) (e₀ x₀) :=
      (hasFDerivAt_id (𝕜 := ℝ) (e₀ x₀)).congr_of_eventuallyEq hEq
    exact congrArg (fun L : Euc5 →L[ℝ] Euc5 => L v) (h1.unique h2)
  have hτ_diff : DifferentiableAt ℝ (fun s => τ (γ s) - t₀) s₀ :=
    ((contMDiffAt_iff_contDiffAt.mp hτγ_sm).differentiableAt (by simp)).sub_const t₀
  have heγ_sm : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc5)) ∞ (e₀ ∘ γ) s₀ :=
    ((contMDiffOn_of_mem_maximalAtlas he₀_ma).contMDiffAt (e₀.open_source.mem_nhds hx₀_src)).comp s₀ hγ_sm
  have heγ_diff : DifferentiableAt ℝ (e₀ ∘ γ) s₀ :=
    (contMDiffAt_iff_contDiffAt.mp heγ_sm).differentiableAt (by simp)
  have hpair_at0 : (τ (γ s₀) - t₀, (e₀ ∘ γ) s₀) = (0, e₀ x₀) := by simp [t₀, x₀]
  have hcomp_ψ : HasDerivAt (fun s => Ψ_loc (τ (γ s) - t₀, e₀ (γ s)))
      (fderiv ℝ Ψ_loc (0, e₀ x₀) (deriv (fun s => τ (γ s) - t₀) s₀, deriv (e₀ ∘ γ) s₀)) s₀ := by
    have h1 := hτ_diff.hasDerivAt.prodMk heγ_diff.hasDerivAt
    have h2 : HasFDerivAt Ψ_loc (fderiv ℝ Ψ_loc (0, e₀ x₀)) (τ (γ s₀) - t₀, (e₀ ∘ γ) s₀) := by
      rw [hpair_at0]; exact hΨloc_diff.hasFDerivAt
    exact h2.comp_hasDerivAt s₀ h1
  have hev_ψ : (fun s => Ψ_loc (τ (γ s) - t₀, e₀ (γ s))) =ᶠ[𝓝 s₀] (e₀ ∘ ψ) := by
    filter_upwards [hγ_sm.continuousAt.preimage_mem_nhds (e₀.open_source.mem_nhds hx₀_src)] with s hs
    change e₀ (Φ (τ (γ s) - t₀) (e₀.symm (e₀ (γ s)))) = e₀ (ψ s)
    rw [e₀.left_inv hs, hψ_eq]
  have hsum0 : deriv (fun s => τ (γ s) - t₀) s₀ • chartVec e₀ X.toFun (e₀ x₀) + deriv (e₀ ∘ γ) s₀ = 0 := by
    have h1 := (hcomp_ψ.congr_of_eventuallyEq hev_ψ.symm).deriv
    rw [hψ_deriv0] at h1
    have hsplit : (deriv (fun s => τ (γ s) - t₀) s₀, deriv (e₀ ∘ γ) s₀) =
        deriv (fun s => τ (γ s) - t₀) s₀ • ((1 : ℝ), (0 : Euc5)) + ((0 : ℝ), deriv (e₀ ∘ γ) s₀) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, hdt, hdx] at h1
    exact h1.symm
  -- Apply `fderiv (F ∘ e₀.symm) (e₀ x₀)` to `hsum0` to show `deriv (τ ∘ γ - t₀) s₀ = 0`!
  have hFe0_diff : DifferentiableAt ℝ (F ∘ e₀.symm) (e₀ x₀) :=
    ((contDiffOn_comp_chart_symm le_rfl he₀_ma hF).contDiffAt
      (e₀.open_target.mem_nhds (e₀.map_source hx₀_src))).differentiableAt (by simp)
  have hFγ_d0 : fderiv ℝ (F ∘ e₀.symm) (e₀ x₀) (deriv (e₀ ∘ γ) s₀) = 0 := by
    have h1 := hFe0_diff.hasFDerivAt.comp_hasDerivAt s₀ heγ_diff.hasDerivAt
    have hevF : (F ∘ e₀.symm) ∘ (e₀ ∘ γ) =ᶠ[𝓝 s₀] fun _ => F (γ s₀) := by
      filter_upwards [hγ_sm.continuousAt.preimage_mem_nhds (e₀.open_source.mem_nhds hx₀_src), hF_const] with s hs hFs
      change F (e₀.symm (e₀ (γ s))) = F (γ s₀)
      rw [e₀.left_inv hs]; exact hFs
    rw [← h1.deriv, hevF.deriv_eq, deriv_const]
  have hlie_eq : fderiv ℝ (F ∘ e₀.symm) (e₀ x₀) (chartVec e₀ X.toFun (e₀ x₀)) = X.lieDeriv F x₀ := by
    have h := X.lieDeriv_chart hF he₀_ma (e₀.map_source hx₀_src)
    rw [e₀.left_inv hx₀_src] at h
    exact h.symm
  have hmul0 : deriv (fun s => τ (γ s) - t₀) s₀ * X.lieDeriv F x₀ = 0 := by
    have h := congrArg (fderiv ℝ (F ∘ e₀.symm) (e₀ x₀)) hsum0
    rw [map_add, map_smul, smul_eq_mul, hlie_eq, hFγ_d0, add_zero, map_zero] at h
    exact h
  have hτ_d0 : deriv (fun s => τ (γ s) - t₀) s₀ = 0 :=
    (mul_eq_zero.mp hmul0).resolve_right hXpos.ne'
  rw [hτ_d0, zero_smul, zero_add] at hsum0
  exact hγ_imm e₀ he₀_ma hx₀_src hsum0

end SmoothHitTime

/-! ## Part 2 — Directed Strengthened Smooth Projection (`forward` and `reverse`) -/

section DirectedSmoothProjection

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- Strengthened smooth directed projection for BOTH `W2DirectedMorseData5D.forward S` and
`W2DirectedMorseData5D.reverse S`: exports exact hit domain `G`, global `F_dir`-monotonicity,
global radial displacement `≤ 4`, AND `C^∞` smoothness of the hitting time `τ` on `G`. -/
theorem w2_swarm_directed_projection_smooth_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (Dg : W2DirectedMorseData5D S)
    (hDg_spread : ∀ (a b : ℝ), a ≤ b → ∀ (γ : ℝ → CappedInterior U),
      IsPosCollinearCurve Dg.X_self γ a b → |S.r_sm (γ b).1 - S.r_sm (γ a).1| ≤ 4)
    (r₀ R a b : ℝ) (ha : -(1 / 2 : ℝ) < a) (hb : b < 11 / 2)
    (hb_reg : ∀ x : CappedInterior U, Dg.F_self x.1 = b →
      ¬ IsCriticalPt 5 (Dg.F_self ∘ Subtype.val) x)
    (hlow : ∀ x : CappedInterior U, IsCriticalPt 5 (Dg.F_self ∘ Subtype.val) x →
      a ≤ Dg.F_self x.1 → Dg.F_self x.1 ≤ b → (Dg.critIdx x).1 ≤ 2)
    (hgerm : ∀ p : CappedInterior U, IsCriticalPt 5 (Dg.F_self ∘ Subtype.val) p →
      |S.r_sm p.1 - r₀| ≤ R + 4 → a ≤ Dg.F_self p.1 → Dg.F_self p.1 ≤ b →
      ∃ (φ : OpenPartialHomeomorph (CappedInterior U) Euc5) (ρ : ℝ),
        φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U) ∧
        φ.symm 0 = p ∧ 0 < ρ ∧ Metric.closedBall (0 : Euc5) ρ ⊆ φ.target ∧
        (∀ y ∈ Metric.closedBall (0 : Euc5) ρ,
          chartVec φ Dg.X_self.toFun y = morseGrad2 (Dg.critIdx p).1 y)) :
    let M := CappedInterior U
    let F : M → ℝ := Dg.F_self ∘ Subtype.val
    let r : M → ℝ := S.r_sm ∘ Subtype.val
    let B := {x : M | |r x - r₀| ≤ R ∧ a ≤ F x ∧ F x ≤ b}
    let K := {x : M | |r x - r₀| ≤ R + 4 ∧ a ≤ F x ∧ F x ≤ b}
    ∃ (Y : SmoothVectorField 5 M) (Φ : ℝ → M → M) (G Z : Set M)
      (τ : M → ℝ),
      IsOpen G ∧ IsClosed Z ∧ IsSmooth2DTrace5D Z ∧ Z = B \ G ∧
      (∀ x : M, x ∈ G ↔ ∃ t : ℝ, F (Φ t x) = b ∧ 0 < Y.lieDeriv F (Φ t x)) ∧
      (∀ x ∈ K, Y.toFun x = Dg.X_self.toFun x) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ s t x, Φ s (Φ t x) = Φ (s + t) x) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry Φ) ∧
      (∀ x, Y.IsIntegralCurve (fun t => Φ t x) Set.univ) ∧
      (∀ x, Monotone (fun t => F (Φ t x))) ∧
      (∀ x t, |r (Φ t x) - r x| ≤ 4) ∧
      ContMDiffOn (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ τ G ∧
      (∀ x ∈ G, F (Φ (τ x) x) = b ∧ 0 < Y.lieDeriv F (Φ (τ x) x)) ∧
      (∀ x ∈ G, ∀ t : ℝ, F (Φ t x) = b → t = τ x) ∧
      (∀ x ∈ G, ∀ s : ℝ, Φ s x ∈ G ∧ τ (Φ s x) = τ x - s) ∧
      (∀ x ∈ G, x ∈ B → 0 ≤ τ x ∧
        (∀ t ∈ Set.Icc 0 (τ x), Φ t x ∈ K) ∧
        |r (Φ (τ x) x) - r x| ≤ 4) := by
  intro M F r B K
  obtain ⟨Y, W, Kcut, Φ, hK, hW, hKW, hWK, hKcut, hKcutV, hYX, hYzero,
    ⟨η, hη, hηrng, hYη⟩, hΦ0, hΦadd, hΦsm, hΦcurve, hnn, hpos, hspread, htrap⟩ :=
    exists_w2_directed_annular_band_cutoff_flow_5d S Dg hDg_spread
      r₀ R a b (a - 1) (b + 1) 1 (by norm_num) ha hb (by linarith) (by linarith)
  have hFK : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F := Dg.F_self_smooth_int
  have hr : Continuous r := S.r_sm_smooth_int.continuous
  have hΦcont (t : ℝ) : Continuous (Φ t) :=
    hΦsm.continuous.comp (continuous_const.prodMk continuous_id)
  have htimecont (x : M) : Continuous (fun t => Φ t x) :=
    hΦsm.continuous.comp (continuous_id.prodMk continuous_const)
  have hder (x : M) (t : ℝ) : HasDerivAt (fun s => F (Φ s x)) (Y.lieDeriv F (Φ t x)) t :=
    (hΦcurve x).hasDerivAt_comp isOpen_univ hFK (Set.mem_univ t)
  have hmono (x : M) : Monotone (fun t => F (Φ t x)) := by
    apply monotone_of_deriv_nonneg (fun t => (hder x t).differentiableAt)
    intro t; rw [(hder x t).deriv]; exact hnn _
  let G : Set M := {x | ∃ t : ℝ, F (Φ t x) = b ∧ 0 < Y.lieDeriv F (Φ t x)}
  obtain ⟨hG, τ, hτ_sm, hτ_hit, hτ_uniq, hτ_shift⟩ :=
    w2_swarm_regular_hit_time_smooth_5d Y Φ hΦ0 hΦadd hΦsm hΦcurve F hFK hmono b
  let Z := B \ G
  have hB : IsClosed B := (isClosed_le (hr.sub continuous_const).abs continuous_const).inter
    ((isClosed_le continuous_const hFK.continuous).inter (isClosed_le hFK.continuous continuous_const))
  have hZ : IsClosed Z := hB.sdiff hG
  let Idx := {x : M // x ∈ K ∧ IsCriticalPt 5 F x}
  have hIfin : ({x : M | x ∈ K ∧ IsCriticalPt 5 F x}).Finite := by
    obtain ⟨k, hk⟩ := exists_nat_gt (r₀ + R + 4)
    have hcut_gt : r₀ + R + 4 < S.slabCut k := by
      have h1 := (S.slabCut_Ioo k).1
      linarith
    refine (Dg.crit_in_sublevel_finite k).subset fun x hx => ?_
    refine ⟨hx.2, ?_⟩
    have hh := (abs_le.mp hx.1.1).2
    change S.r_sm x.1 - r₀ ≤ R + 4 at hh
    linarith
  haveI : Countable Idx := hIfin.countable.to_subtype
  have hLocal (i : Idx) :
      ∃ (φ : OpenPartialHomeomorph M Euc5) (ρ : ℝ),
        φ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M ∧
        φ.symm 0 = i.1 ∧ 0 < ρ ∧ Metric.closedBall (0 : Euc5) ρ ⊆ φ.target ∧
        (∀ y ∈ Metric.closedBall (0 : Euc5) ρ,
          chartVec φ Y.toFun y = morseGrad2 (Dg.critIdx i.1).1 y) := by
    obtain ⟨φ, ρ, hφma, hφzero, hρ, hcb, hmodel⟩ :=
      hgerm i.1 i.2.2 i.2.1.1 i.2.1.2.1 i.2.1.2.2
    have hO : IsOpen (φ.target ∩ φ.symm ⁻¹' W) :=
      φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hW
    have h0 : (0 : Euc5) ∈ φ.target ∩ φ.symm ⁻¹' W := ⟨hcb (Metric.mem_closedBall_self hρ.le),
      by change φ.symm 0 ∈ W; rw [hφzero]; exact hKW i.2.1⟩
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.mp hO _ h0
    let d := min ρ (ε / 2)
    have hd : 0 < d := lt_min hρ (half_pos hε)
    have hdρ : d ≤ ρ := min_le_left _ _
    have hdε : d < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
    refine ⟨φ, d, hφma, hφzero, hd, fun y hy => (hεO (Metric.closedBall_subset_ball hdε hy)).1, ?_⟩
    intro y hy
    have hyW : φ.symm y ∈ W := (hεO (Metric.closedBall_subset_ball hdε hy)).2
    unfold chartVec
    rw [hYX _ hyW]
    exact hmodel y (Metric.closedBall_subset_closedBall hdρ hy)
  choose φ ρ hφma hφzero hρ hcb hmodel using hLocal
  have hlow' (i : Idx) : (Dg.critIdx i.1).1 ≤ 2 := hlow i.1 i.2.2 i.2.1.2.1 i.2.1.2.2
  have hTrace := w2_forward_trade_basin_trace_5d Y Φ hΦ0 hΦadd hΦsm hΦcurve
    (fun i : Idx => i.1) (fun i : Idx => (Dg.critIdx i.1).1) ρ φ hlow' hρ hφma hφzero hcb hmodel
  have hBadTrace : IsSmooth2DTrace5D Z := by
    apply isSmooth2DTrace5D_mono _ hTrace
    intro x hx
    have hxB := hx.1
    have hlimit : ∀ t ≥ 0, F (Φ t x) ≤ b := by
      intro t ht
      by_contra hn
      have h0 : F (Φ 0 x) ≤ b := by rw [hΦ0]; exact hxB.2.2
      obtain ⟨s, hs, hse⟩ := intermediate_value_Icc ht
        (hFK.continuous.comp (htimecont x)).continuousOn ⟨h0, (lt_of_not_ge hn).le⟩
      change F (Φ s x) = b at hse
      have hlowS : a ≤ F (Φ s x) := by rw [hse]; exact hxB.2.1.trans hxB.2.2
      have hmem := htrap x hxB.1 s hlowS hse.le
      have hderpos := hpos _ (hKW hmem) (hb_reg _ hse)
      exact hx.2 ⟨s, hse, hderpos⟩
    have hKtrap (t : ℝ) (ht : 0 ≤ t) : Φ t x ∈ K := by
      have hl := hmono x ht
      change F (Φ 0 x) ≤ F (Φ t x) at hl
      rw [hΦ0] at hl
      exact htrap x hxB.1 t (hxB.2.1.trans hl) (hlimit t ht)
    obtain ⟨p, hpK, hpcrit, hplim⟩ :=
      w2_tendsto_critical_of_finite_compact_trap_5d Y F hFK hnn Φ hΦ0 hΦadd
        hΦcont hΦcurve x b hlimit hK hKtrap (fun p hp => hpos p (hKW hp)) hIfin
    exact ⟨⟨p, hpK, hpcrit⟩, hplim⟩
  refine ⟨Y, Φ, G, Z, τ, hG, hZ, hBadTrace, rfl, fun _ => Iff.rfl, fun x hx => hYX x (hKW hx),
    hΦ0, hΦadd, hΦsm, hΦcurve, hmono, hspread, hτ_sm, hτ_hit, hτ_uniq, hτ_shift, ?_⟩
  intro x hxG hxB
  have ht : 0 ≤ τ x := by
    by_contra hn
    have he := hmono x (lt_of_not_ge hn).le
    change F (Φ (τ x) x) ≤ F (Φ 0 x) at he
    rw [(hτ_hit x hxG).1, hΦ0] at he
    have hf : F x = b := le_antisymm hxB.2.2 he
    have hzero : F (Φ 0 x) = b := by rw [hΦ0]; exact hf
    have := hτ_uniq x hxG 0 hzero
    linarith
  refine ⟨ht, fun t htime => ?_, hspread _ _⟩
  have hlo := hmono x htime.1
  have hhi := hmono x htime.2
  change F (Φ 0 x) ≤ F (Φ t x) at hlo
  change F (Φ t x) ≤ F (Φ (τ x) x) at hhi
  rw [hΦ0] at hlo
  rw [(hτ_hit x hxG).1] at hhi
  exact htrap x hxB.1 t (hxB.2.1.trans hlo) hhi

end DirectedSmoothProjection

/-! ## Part 3 — Uniform Bottom & Top Vertical Collar Clamps on Compact Radial Sublevels -/

section UniformCollarClamps

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- Uniform upward vertical clamp inside the bottom collar on `{r_sm ≤ R}`, fixing a compact
interior set `K_fix`, preserving `r_sm`, preserving `F < c`, and raising all points of
`{r_sm ≤ R}` strictly above some uniform regular level `a ∈ (-1/2, c)`. -/
theorem w2_swarm_uniform_bottom_clamp_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S)
    (R c : ℝ) (hc : -(1 / 2 : ℝ) < c)
    (K_fix : Set (CappedInterior U)) (hKfix : IsCompact K_fix) :
    ∃ (a : ℝ) (clamp : CappedCylinder U → CappedCylinder U),
      -(1 / 2 : ℝ) < a ∧ a < c ∧
      Continuous clamp ∧
      (∀ w : CappedCylinder U, 0 < ((clamp w).1.2 : ℝ)) ∧
      (∀ w : CappedInterior U, clamp w.1 ∈ CappedInterior U) ∧
      (∀ w ∈ K_fix, clamp w.1 = w.1) ∧
      (∀ w : CappedCylinder U, S.r_sm w ≤ R → S.r_sm (clamp w) = S.r_sm w) ∧
      (∀ w : CappedCylinder U, S.r_sm w ≤ R → a < S.F_self (clamp w)) ∧
      (∀ w : CappedCylinder U, S.r_sm w ≤ R → S.F_self w < c → S.F_self (clamp w) < c) := by
  let K : Set (CappedCylinder U) := S.r_sm ⁻¹' Set.Iic R
  have hK : IsCompact K := S.toBoundedSpread.sublevel_compact R
  let botK : Set (CappedCylinder U) := K ∩ {w | w.1.2 = 0}
  have hbotK : IsCompact botK :=
    hK.inter_right (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const)
  let Bbot : Set P := (fun w : CappedCylinder U => w.1.1) '' botK
  have hBbot : IsCompact Bbot := hbotK.image (continuous_fst.comp continuous_subtype_val)
  let V : Set (P × unitInterval) := Subtype.val '' (C.V₀ ∩ {w | S.F_self w < c})
  have hV : IsOpen V := (isOpen_cappedCylinder hU).isOpenMap_subtype_val _
    (C.hV₀_open.inter (isOpen_lt S.F_self_continuous continuous_const))
  have hprod : Bbot ×ˢ ({0} : Set unitInterval) ⊆ V := by
    intro q hq
    obtain ⟨w, hw, heq⟩ := hq.1
    have he : w = cappedBottom U w.1.1 := Subtype.ext (Prod.ext rfl hw.2)
    refine ⟨w, ⟨C.hM₀_V₀ ⟨w.1.1, he.symm⟩, ?_⟩, Prod.ext heq ?_⟩
    · change S.F_self w < c; rw [he, S.F_self_bot]; exact hc
    · exact hw.2.trans (Set.mem_singleton_iff.mp hq.2).symm
  obtain ⟨O, J, hO, hJ, hBO, h0J, hOJ⟩ := generalized_tube_lemma hBbot isCompact_singleton hV hprod
  obtain ⟨η, hη, hηJ⟩ := Metric.isOpen_iff.mp hJ 0 (h0J (mem_singleton 0))
  let Bad : Set (CappedCylinder U) := K ∩ (fun w => w.1.1) ⁻¹' Oᶜ
  have hBad : IsCompact Bad := hK.inter_right
    (hO.isClosed_compl.preimage (continuous_fst.comp continuous_subtype_val))
  have hBadbound : ∃ z > (0 : ℝ), ∀ w ∈ Bad, z ≤ (w.1.2 : ℝ) := by
    by_cases hn : Bad.Nonempty
    · obtain ⟨w, hw, hmin⟩ := hBad.exists_isMinOn hn
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).continuousOn
      refine ⟨(w.1.2 : ℝ), lt_of_le_of_ne w.1.2.2.1 ?_, fun y hy => hmin hy⟩
      intro heq
      exact hw.2 (hBO ⟨w, ⟨hw.1, Subtype.ext heq.symm⟩, rfl⟩)
    · exact ⟨1, by norm_num, fun w hw => (hn ⟨w, hw⟩).elim⟩
  obtain ⟨z, hz, hzBad⟩ := hBadbound
  have hKfix_min : ∃ z₁ > (0 : ℝ), ∀ w ∈ K_fix, z₁ ≤ (w.1.1.2 : ℝ) := by
    by_cases hn : K_fix.Nonempty
    · obtain ⟨w, hw, hmin⟩ := hKfix.exists_isMinOn hn
        (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).continuousOn
      exact ⟨(w.1.1.2 : ℝ), w.2.1, fun y hy => hmin hy⟩
    · exact ⟨1, by norm_num, fun w hw => (hn ⟨w, hw⟩).elim⟩
  obtain ⟨z₁, hz₁, hz₁K⟩ := hKfix_min
  let t₀ : ℝ := min (min (z / 2) (z₁ / 2)) (min (η / 2) (1 / 2))
  have ht₀ : 0 < t₀ := lt_min (lt_min (half_pos hz) (half_pos hz₁)) (lt_min (half_pos hη) (by norm_num))
  have htz : t₀ < z := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hz))
  have htz₁ : t₀ ≤ z₁ := (min_le_left _ _).trans ((min_le_right _ _).trans (half_le_self hz₁.le))
  have htη : t₀ < η := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hη))
  have ht1 : t₀ < 1 := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  have hJstrip (t : unitInterval) (h : (t : ℝ) ≤ t₀) : t ∈ J := by
    apply hηJ; rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |(t : ℝ) - 0| < η; rw [sub_zero, abs_of_nonneg t.2.1]; exact h.trans_lt htη
  let clamp : CappedCylinder U → CappedCylinder U := fun w =>
    ⟨(w.1.1, ⟨max (w.1.2 : ℝ) t₀, w.1.2.2.1.trans (le_max_left _ _), max_le w.1.2.2.2 ht1.le⟩),
      w.2.imp (fun h => max_lt h ht1) id⟩
  have hclamp_cont : Continuous clamp :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).max
        continuous_const).subtype_mk _)).subtype_mk _
  have hclamp_tpos (w : CappedCylinder U) : 0 < ((clamp w).1.2 : ℝ) := ht₀.trans_le (le_max_right _ _)
  have hclamp_int (w : CappedInterior U) : clamp w.1 ∈ CappedInterior U :=
    ⟨hclamp_tpos w.1, max_lt w.2.2 ht1⟩
  have hclamp_fix (w : CappedInterior U) (hw : w ∈ K_fix) : clamp w.1 = w.1 :=
    Subtype.ext (Prod.ext rfl (Subtype.ext (max_eq_left (htz₁.trans (hz₁K w hw)))))
  have hclamp_in_V₀ : ∀ w ∈ K, (w.1.2 : ℝ) < t₀ →
      w ∈ C.V₀ ∧ clamp w ∈ C.V₀ ∧ S.F_self (clamp w) < c := by
    intro w hw htw
    have hxO : w.1.1 ∈ O := by
      by_contra hno
      exact (not_le_of_gt (htw.trans htz)) (hzBad w ⟨hw, hno⟩)
    obtain ⟨w₁, hw₁, heq₁⟩ := hOJ ⟨hxO, hJstrip w.1.2 htw.le⟩
    have hwV : w ∈ C.V₀ := ((Subtype.ext heq₁ : w₁ = w) ▸ hw₁).1
    have hstrip : ((clamp w).1.2 : ℝ) ≤ t₀ := max_le htw.le le_rfl
    obtain ⟨w₂, hw₂, heq₂⟩ := hOJ (show (clamp w).1 ∈ O ×ˢ J from ⟨hxO, hJstrip (clamp w).1.2 hstrip⟩)
    have hcV := (Subtype.ext heq₂ : w₂ = clamp w) ▸ hw₂
    exact ⟨hwV, hcV.1, hcV.2⟩
  have hclamp_r : ∀ w ∈ K, S.r_sm (clamp w) = S.r_sm w := by
    intro w hw
    by_cases hwt : t₀ ≤ (w.1.2 : ℝ)
    · have : clamp w = w := Subtype.ext (Prod.ext rfl (Subtype.ext (max_eq_left hwt)))
      rw [this]
    · obtain ⟨hwV, hcV, _⟩ := hclamp_in_V₀ w hw (lt_of_not_ge hwt)
      rw [C.hr_bot_indep (clamp w) hcV, C.hr_bot_indep w hwV]
  have hclamp_Flt : ∀ w ∈ K, S.F_self w < c → S.F_self (clamp w) < c := by
    intro w hw hFw
    by_cases hwt : t₀ ≤ (w.1.2 : ℝ)
    · have : clamp w = w := Subtype.ext (Prod.ext rfl (Subtype.ext (max_eq_left hwt)))
      rwa [this]
    · exact (hclamp_in_V₀ w hw (lt_of_not_ge hwt)).2.2
  have hImg_gt : ∀ w ∈ clamp '' K, -(1 / 2 : ℝ) < S.F_self w := by
    rintro _ ⟨w, _, rfl⟩
    have htpos := hclamp_tpos w
    by_cases h1 : (clamp w).1.2 = 1
    · obtain ⟨u, hu⟩ := w2_eq_top_of_height_one h1
      rw [hu, S.F_self_top]; norm_num
    · have hlt : ((clamp w).1.2 : ℝ) < 1 := lt_of_le_of_ne (clamp w).1.2.2.2 (fun h => h1 (Subtype.ext h))
      exact (S.F_self_int_bounds ⟨clamp w, ⟨htpos, hlt⟩⟩).1
  have ha_ex : ∃ a : ℝ, -(1 / 2 : ℝ) < a ∧ a < c ∧ ∀ w ∈ K, a < S.F_self (clamp w) := by
    by_cases hn : (clamp '' K).Nonempty
    · obtain ⟨z, hz, hmin⟩ := (hK.image hclamp_cont).exists_isMinOn hn S.F_self_continuous.continuousOn
      obtain ⟨a, ha1, ha2⟩ := exists_between (lt_min (hImg_gt z hz) hc)
      exact ⟨a, ha1, ha2.trans_le (min_le_right _ _), fun w hw =>
        (ha2.trans_le (min_le_left _ _)).trans_le (hmin ⟨w, hw, rfl⟩)⟩
    · obtain ⟨a, ha1, ha2⟩ := exists_between hc
      exact ⟨a, ha1, ha2, fun w hw => (hn ⟨clamp w, w, hw, rfl⟩).elim⟩
  obtain ⟨a, ha1, ha2, haF⟩ := ha_ex
  exact ⟨a, clamp, ha1, ha2, hclamp_cont, hclamp_tpos, hclamp_int, hclamp_fix,
    fun w hw => hclamp_r w hw, fun w hw => haF w hw, fun w hw hFw => hclamp_Flt w hw hFw⟩

/-- Uniform downward vertical clamp inside the top collar on `{r_sm ≤ R}`, fixing a compact
interior set `K_fix`, preserving `r_sm`, preserving `F > c`, and lowering all points of
`{r_sm ≤ R}` strictly below some uniform regular level `b ∈ (c, 11/2)`. -/
theorem w2_swarm_uniform_top_clamp_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S)
    (R c : ℝ) (hc : c < 11 / 2)
    (K_fix : Set (CappedInterior U)) (hKfix : IsCompact K_fix) :
    ∃ (b : ℝ) (clamp : CappedCylinder U → CappedCylinder U),
      c < b ∧ b < 11 / 2 ∧
      Continuous clamp ∧
      (∀ w : CappedCylinder U, ((clamp w).1.2 : ℝ) < 1) ∧
      (∀ w : CappedInterior U, clamp w.1 ∈ CappedInterior U) ∧
      (∀ w ∈ K_fix, clamp w.1 = w.1) ∧
      (∀ w : CappedCylinder U, S.r_sm w ≤ R → S.r_sm (clamp w) = S.r_sm w) ∧
      (∀ w : CappedCylinder U, S.r_sm w ≤ R → S.F_self (clamp w) < b) ∧
      (∀ w : CappedCylinder U, S.r_sm w ≤ R → c < S.F_self w → c < S.F_self (clamp w)) := by
  let K : Set (CappedCylinder U) := S.r_sm ⁻¹' Set.Iic R
  have hK : IsCompact K := S.toBoundedSpread.sublevel_compact R
  let topK : Set (CappedCylinder U) := K ∩ {w | w.1.2 = 1}
  have htopK : IsCompact topK :=
    hK.inter_right (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const)
  let Btop : Set P := (fun w : CappedCylinder U => w.1.1) '' topK
  have hBtop : IsCompact Btop := htopK.image (continuous_fst.comp continuous_subtype_val)
  let V : Set (P × unitInterval) := Subtype.val '' (C.V₁ ∩ {w | c < S.F_self w})
  have hV : IsOpen V := (isOpen_cappedCylinder hU).isOpenMap_subtype_val _
    (C.hV₁_open.inter (isOpen_lt continuous_const S.F_self_continuous))
  have hprod : Btop ×ˢ ({1} : Set unitInterval) ⊆ V := by
    intro q hq
    obtain ⟨w, hw, heq⟩ := hq.1
    obtain ⟨u, hu⟩ := w2_eq_top_of_height_one hw.2
    refine ⟨w, ⟨C.hM₁_V₁ ⟨u, hu.symm⟩, ?_⟩, Prod.ext heq ?_⟩
    · change c < S.F_self w; rw [hu, S.F_self_top]; exact hc
    · exact hw.2.trans (Set.mem_singleton_iff.mp hq.2).symm
  obtain ⟨O, J, hO, hJ, hBO, h1J, hOJ⟩ := generalized_tube_lemma hBtop isCompact_singleton hV hprod
  obtain ⟨η, hη, hηJ⟩ := Metric.isOpen_iff.mp hJ 1 (h1J (mem_singleton 1))
  let Bad : Set (CappedCylinder U) := K ∩ (fun w => w.1.1) ⁻¹' Oᶜ
  have hBad : IsCompact Bad := hK.inter_right
    (hO.isClosed_compl.preimage (continuous_fst.comp continuous_subtype_val))
  have hBadbound : ∃ z < (1 : ℝ), ∀ w ∈ Bad, (w.1.2 : ℝ) ≤ z := by
    by_cases hn : Bad.Nonempty
    · obtain ⟨w, hw, hmax⟩ := hBad.exists_isMaxOn hn
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).continuousOn
      refine ⟨(w.1.2 : ℝ), lt_of_le_of_ne w.1.2.2.2 ?_, fun y hy => hmax hy⟩
      intro heq
      exact hw.2 (hBO ⟨w, ⟨hw.1, Subtype.ext heq⟩, rfl⟩)
    · exact ⟨0, by norm_num, fun w hw => (hn ⟨w, hw⟩).elim⟩
  obtain ⟨z, hz, hzBad⟩ := hBadbound
  have hKfix_max : ∃ z₁ < (1 : ℝ), ∀ w ∈ K_fix, (w.1.1.2 : ℝ) ≤ z₁ := by
    by_cases hn : K_fix.Nonempty
    · obtain ⟨w, hw, hmax⟩ := hKfix.exists_isMaxOn hn
        (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).continuousOn
      exact ⟨(w.1.1.2 : ℝ), w.2.2, fun y hy => hmax hy⟩
    · exact ⟨0, by norm_num, fun w hw => (hn ⟨w, hw⟩).elim⟩
  obtain ⟨z₁, hz₁, hz₁K⟩ := hKfix_max
  let gap : ℝ := min (min ((1 - z) / 2) ((1 - z₁) / 2)) (min (η / 2) (1 / 2))
  have hgap : 0 < gap := lt_min (lt_min (by linarith) (by linarith)) (lt_min (half_pos hη) (by norm_num))
  let t₁ : ℝ := 1 - gap
  have ht₁_pos : 0 < t₁ := by
    have : gap ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    dsimp [t₁]; linarith
  have ht₁_lt1 : t₁ < 1 := by dsimp [t₁]; linarith
  have hzt₁ : z < t₁ := by
    have : gap ≤ (1 - z) / 2 := (min_le_left _ _).trans (min_le_left _ _)
    dsimp [t₁]; linarith
  have hz₁t₁ : z₁ ≤ t₁ := by
    have : gap ≤ (1 - z₁) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    dsimp [t₁]; linarith
  have ht₁η : 1 - t₁ < η := by
    have : gap ≤ η / 2 := (min_le_right _ _).trans (min_le_left _ _)
    dsimp [t₁]; linarith
  have hJstrip (t : unitInterval) (h : t₁ ≤ (t : ℝ)) : t ∈ J := by
    apply hηJ; rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |(t : ℝ) - 1| < η
    rw [abs_of_nonpos (by linarith [t.2.2])]; linarith
  let clamp : CappedCylinder U → CappedCylinder U := fun w =>
    ⟨(w.1.1, ⟨min (w.1.2 : ℝ) t₁, le_min w.1.2.2.1 ht₁_pos.le, (min_le_right _ _).trans ht₁_lt1.le⟩),
      Or.inl ((min_le_right _ _).trans_lt ht₁_lt1)⟩
  have hclamp_cont : Continuous clamp :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).min
        continuous_const).subtype_mk _)).subtype_mk _
  have hclamp_tlt (w : CappedCylinder U) : ((clamp w).1.2 : ℝ) < 1 := (min_le_right _ _).trans_lt ht₁_lt1
  have hclamp_int (w : CappedInterior U) : clamp w.1 ∈ CappedInterior U :=
    ⟨lt_min w.2.1 ht₁_pos, hclamp_tlt w.1⟩
  have hclamp_fix (w : CappedInterior U) (hw : w ∈ K_fix) : clamp w.1 = w.1 :=
    Subtype.ext (Prod.ext rfl (Subtype.ext (min_eq_left ((hz₁K w hw).trans hz₁t₁))))
  have hclamp_in_V₁ : ∀ w ∈ K, t₁ < (w.1.2 : ℝ) →
      w ∈ C.V₁ ∧ clamp w ∈ C.V₁ ∧ c < S.F_self (clamp w) := by
    intro w hw htw
    have hxO : w.1.1 ∈ O := by
      by_contra hno
      exact (not_le_of_gt (hzt₁.trans htw)) (hzBad w ⟨hw, hno⟩)
    obtain ⟨w₁, hw₁, heq₁⟩ := hOJ ⟨hxO, hJstrip w.1.2 htw.le⟩
    have hwV : w ∈ C.V₁ := ((Subtype.ext heq₁ : w₁ = w) ▸ hw₁).1
    have hstrip : t₁ ≤ ((clamp w).1.2 : ℝ) := le_min htw.le le_rfl
    obtain ⟨w₂, hw₂, heq₂⟩ := hOJ (show (clamp w).1 ∈ O ×ˢ J from ⟨hxO, hJstrip (clamp w).1.2 hstrip⟩)
    have hcV := (Subtype.ext heq₂ : w₂ = clamp w) ▸ hw₂
    exact ⟨hwV, hcV.1, hcV.2⟩
  have hclamp_r : ∀ w ∈ K, S.r_sm (clamp w) = S.r_sm w := by
    intro w hw
    by_cases hwt : (w.1.2 : ℝ) ≤ t₁
    · have : clamp w = w := Subtype.ext (Prod.ext rfl (Subtype.ext (min_eq_left hwt)))
      rw [this]
    · obtain ⟨hwV, hcV, _⟩ := hclamp_in_V₁ w hw (lt_of_not_ge hwt)
      have hwU : w.1.1 ∈ U := (C.hV₁_sub hwV).2
      rw [C.hr_top_indep (clamp w) hcV hwU, C.hr_top_indep w hwV hwU]
  have hclamp_Fgt : ∀ w ∈ K, c < S.F_self w → c < S.F_self (clamp w) := by
    intro w hw hFw
    by_cases hwt : (w.1.2 : ℝ) ≤ t₁
    · have : clamp w = w := Subtype.ext (Prod.ext rfl (Subtype.ext (min_eq_left hwt)))
      rwa [this]
    · exact (hclamp_in_V₁ w hw (lt_of_not_ge hwt)).2.2
  have hImg_lt : ∀ w ∈ clamp '' K, S.F_self w < 11 / 2 := by
    rintro _ ⟨w, _, rfl⟩
    have htlt := hclamp_tlt w
    by_cases h0 : (clamp w).1.2 = 0
    · have he : clamp w = cappedBottom U (clamp w).1.1 := Subtype.ext (Prod.ext rfl h0)
      rw [he, S.F_self_bot]; norm_num
    · have hgt : 0 < ((clamp w).1.2 : ℝ) := lt_of_le_of_ne (clamp w).1.2.2.1 (fun h => h0 (Subtype.ext h.symm))
      exact (S.F_self_int_bounds ⟨clamp w, ⟨hgt, htlt⟩⟩).2
  have hb_ex : ∃ b : ℝ, c < b ∧ b < 11 / 2 ∧ ∀ w ∈ K, S.F_self (clamp w) < b := by
    by_cases hn : (clamp '' K).Nonempty
    · obtain ⟨z, hz, hmax⟩ := (hK.image hclamp_cont).exists_isMaxOn hn S.F_self_continuous.continuousOn
      obtain ⟨b, hb1, hb2⟩ := exists_between (max_lt hc (hImg_lt z hz))
      exact ⟨b, (le_max_left _ _).trans_lt hb1, hb2, fun w hw =>
        (hmax ⟨w, hw, rfl⟩).trans_lt ((le_max_right _ _).trans_lt hb1)⟩
    · obtain ⟨b, hb1, hb2⟩ := exists_between hc
      exact ⟨b, hb1, hb2, fun w hw => (hn ⟨clamp w, w, hw, rfl⟩).elim⟩
  obtain ⟨b, hb1, hb2, hbF⟩ := hb_ex
  exact ⟨b, clamp, hb1, hb2, hclamp_cont, hclamp_tlt, hclamp_int, hclamp_fix,
    fun w hw => hclamp_r w hw, fun w hw => hbF w hw, fun w hw hFw => hclamp_Fgt w hw hFw⟩

end UniformCollarClamps

/-! ## Part 4 — Top-Collar Paths, Ascent to Top, and Upper Bridge (Mirrors for `4 → 2`) -/

section TopBridge

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- Top-collar vertical paths on any compact radial sublevel `{r_sm ≤ R}` (mirror of
`w2_exists_trade_bottom_collar_paths_5d`). -/
theorem w2_swarm_top_collar_paths_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S) (R c : ℝ) (hc : c < 11 / 2) :
    ∃ b : ℝ, c < b ∧ b < 11 / 2 ∧
      ∀ w : CappedCylinder U, S.r_sm w ≤ R → b ≤ S.F_self w →
        ∃ (u : U) (γ : Path w (cappedTop U u)),
          ∀ t, S.r_sm (γ t) = S.r_sm w ∧ c < S.F_self (γ t) := by
  let K := S.r_sm ⁻¹' Set.Iic R
  have hK : IsCompact K := S.toBoundedSpread.sublevel_compact R
  let topK : Set (CappedCylinder U) := K ∩ {w | w.1.2 = 1}
  have htopK : IsCompact topK := hK.inter_right
    (isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const)
  let Btop : Set P := (fun w : CappedCylinder U => w.1.1) '' topK
  have hBtop : IsCompact Btop := htopK.image (continuous_fst.comp continuous_subtype_val)
  let V : Set (P × unitInterval) := Subtype.val '' (C.V₁ ∩ {w | c < S.F_self w})
  have hV : IsOpen V := (isOpen_cappedCylinder hU).isOpenMap_subtype_val _
    (C.hV₁_open.inter (isOpen_lt continuous_const S.F_self_continuous))
  have hprod : Btop ×ˢ ({1} : Set unitInterval) ⊆ V := by
    intro q hq
    obtain ⟨w, hw, heq⟩ := hq.1
    obtain ⟨u, hu⟩ := w2_eq_top_of_height_one hw.2
    refine ⟨w, ⟨C.hM₁_V₁ ⟨u, hu.symm⟩, ?_⟩, Prod.ext heq ?_⟩
    · change c < S.F_self w; rw [hu, S.F_self_top]; exact hc
    · exact hw.2.trans (Set.mem_singleton_iff.mp hq.2).symm
  obtain ⟨O, J, hO, hJ, hBO, h1J, hOJ⟩ := generalized_tube_lemma hBtop isCompact_singleton hV hprod
  obtain ⟨η, hη, hηJ⟩ := Metric.isOpen_iff.mp hJ 1 (h1J (mem_singleton 1))
  let t₁ : ℝ := 1 - min (η / 2) (1 / 2)
  have ht₁_pos : 0 < t₁ := by have : min (η / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _; dsimp [t₁]; linarith
  have ht₁_lt1 : t₁ < 1 := by have : 0 < min (η / 2) (1 / 2) := lt_min (half_pos hη) (by norm_num); dsimp [t₁]; linarith
  have hJstrip (t : unitInterval) (ht : t₁ ≤ (t : ℝ)) : t ∈ J := by
    apply hηJ; rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |(t : ℝ) - 1| < η
    rw [abs_of_nonpos (by linarith [t.2.2])]
    have : min (η / 2) (1 / 2) ≤ η / 2 := min_le_left _ _
    dsimp [t₁] at ht; linarith
  let O' : Set (CappedCylinder U) := {w | w.1.1 ∈ O ∧ t₁ < (w.1.2 : ℝ)}
  have hO' : IsOpen O' := (hO.preimage (continuous_fst.comp continuous_subtype_val)).inter
    (isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
  have hTopO (w : CappedCylinder U) (hw : w ∈ K) (ht : w.1.2 = 1) : w ∈ O' :=
    ⟨hBO ⟨w, ⟨hw, ht⟩, rfl⟩, by rw [show (w.1.2 : ℝ) = 1 from congrArg Subtype.val ht]; exact ht₁_lt1⟩
  let Bad := K \ O'
  have hBad : IsCompact Bad := hK.diff hO'
  have hBad_lt (w : CappedCylinder U) (hw : w ∈ Bad) : S.F_self w < 11 / 2 := by
    have ht : w.1.2 ≠ 1 := fun h => hw.2 (hTopO w hw.1 h)
    by_cases ht0 : w.1.2 = 0
    · have he : w = cappedBottom U w.1.1 := Subtype.ext (Prod.ext rfl ht0)
      rw [he, S.F_self_bot]; norm_num
    · have h0 : 0 < (w.1.2 : ℝ) := lt_of_le_of_ne w.1.2.2.1 (fun h => ht0 (Subtype.ext h.symm))
      have h1 : (w.1.2 : ℝ) < 1 := lt_of_le_of_ne w.1.2.2.2 (fun h => ht (Subtype.ext h))
      exact (S.F_self_int_bounds ⟨w, ⟨h0, h1⟩⟩).2
  have hηF : ∃ d : ℝ, d < 11 / 2 ∧ ∀ w ∈ Bad, S.F_self w ≤ d := by
    by_cases hn : Bad.Nonempty
    · obtain ⟨w, hw, hmax⟩ := hBad.exists_isMaxOn hn S.F_self_continuous.continuousOn
      exact ⟨S.F_self w, hBad_lt w hw, fun _ hx => hmax hx⟩
    · exact ⟨5, by norm_num, fun w hw => (hn ⟨w, hw⟩).elim⟩
  obtain ⟨d, hd, hdBad⟩ := hηF
  obtain ⟨b, hcb, hb1⟩ := exists_between (max_lt hc hd)
  refine ⟨b, (le_max_left _ _).trans_lt hcb, hb1, ?_⟩
  intro w hw hFw
  have hwO : w ∈ O' := by
    by_contra hn
    exact (not_le_of_gt ((le_max_right _ _).trans_lt hcb)) (hFw.trans (hdBad w ⟨hw, hn⟩))
  obtain ⟨w0, hw0V, heq0⟩ := hOJ ⟨hwO.1, hJstrip w.1.2 hwO.2.le⟩
  have hwV₁ : w ∈ C.V₁ := ((Subtype.ext heq0 : w0 = w) ▸ hw0V).1
  have hwU : w.1.1 ∈ U := (C.hV₁_sub hwV₁).2
  let u : U := ⟨w.1.1, hwU⟩
  let T : unitInterval → unitInterval := fun s =>
    ⟨(1 - (s : ℝ)) * (w.1.2 : ℝ) + (s : ℝ),
      by nlinarith [sub_nonneg.mpr s.2.2, w.1.2.2.1, s.2.1],
      by nlinarith [sub_nonneg.mpr s.2.2, sub_nonneg.mpr w.1.2.2.2]⟩
  have hTcont : Continuous T :=
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add continuous_subtype_val).subtype_mk _
  have hT (s : unitInterval) : (w.1.2 : ℝ) ≤ (T s : ℝ) := by
    change (w.1.2 : ℝ) ≤ (1 - (s : ℝ)) * (w.1.2 : ℝ) + (s : ℝ)
    nlinarith [mul_nonneg s.2.1 (sub_nonneg.mpr w.1.2.2.2)]
  let γ : Path w (cappedTop U u) := {
    toFun := fun s => ⟨(w.1.1, T s), Or.inr hwU⟩
    continuous_toFun := (continuous_const.prodMk hTcont).subtype_mk _
    source' := Subtype.ext (Prod.ext rfl (Subtype.ext (by norm_num [T])))
    target' := Subtype.ext (Prod.ext rfl (Subtype.ext (by norm_num [T, cappedTop]))) }
  have hγV (s : unitInterval) : γ s ∈ C.V₁ ∩ {z | c < S.F_self z} := by
    have hm : (γ s).1 ∈ O ×ˢ J := ⟨hwO.1, hJstrip (T s) (hwO.2.le.trans (hT s))⟩
    obtain ⟨w', hw', heq⟩ := hOJ hm
    exact (Subtype.ext heq : w' = γ s) ▸ hw'
  refine ⟨u, γ, fun s => ⟨?_, (hγV s).2⟩⟩
  rw [C.hr_top_indep (γ s) (hγV s).1 hwU, C.hr_top_indep w hwV₁ hwU]
  rfl

/-- Ascending path to the top boundary when there are no critical points above `c` in `{|r_sm - r₀| ≤ R + 4}`
(mirror of `w2_exists_trade_descend_to_bottom_5d`). -/
theorem w2_swarm_ascend_to_top_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (C : CappedBoundaryCollarData5D S)
    (r₀ R c : ℝ) (hc₀ : -(1 / 2 : ℝ) < c) (hc₁ : c < 11 / 2)
    (hNo : ∀ x : CappedInterior U, |S.r_sm x.1 - r₀| ≤ R + 4 →
      c < S.F_self x.1 → ¬ IsCriticalPt 5 (S.F_self ∘ Subtype.val) x)
    (z : CappedInterior U) (hzr : |S.r_sm z.1 - r₀| ≤ R) (hzF : c < S.F_self z.1) :
    ∃ (u : U) (μ : Path z.1 (cappedTop U u)),
      ∀ t, |S.r_sm (μ t) - r₀| ≤ R + 4 ∧ c < S.F_self (μ t) := by
  obtain ⟨b, hcb, hb1, hTop⟩ := w2_swarm_top_collar_paths_5d S C (r₀ + R + 4) c hc₁
  have hzr' : S.r_sm z.1 ≤ r₀ + R + 4 := by linarith [(abs_le.mp hzr).2]
  by_cases hzhigh : b ≤ S.F_self z.1
  · obtain ⟨u, μ, hμ⟩ := hTop z.1 hzr' hzhigh
    exact ⟨u, μ, fun t => ⟨by rw [(hμ t).1]; exact hzr.trans (by linarith), (hμ t).2⟩⟩
  let M := CappedInterior U
  let A := W2DirectedMorseData5D.forward S
  let F : M → ℝ := A.F_self ∘ Subtype.val
  let r : M → ℝ := S.r_sm ∘ Subtype.val
  let A₀ : ℝ := S.F_self z.1
  let B₀ : ℝ := b
  have hA₀ : -(1 / 2 : ℝ) < A₀ := hc₀.trans hzF
  have hB₀ : B₀ < 11 / 2 := hb1
  have hAB : A₀ < B₀ := lt_of_not_ge hzhigh
  obtain ⟨Y, W, Kcut, Φ, hK, hW, hKW, hWK, hKcut, hKcutV, hYX, hYzero,
    ⟨η, hη, hηrng, hYη⟩, hΦ0, hΦadd, hΦsm, hΦcurve, hnn, hpos, hspread, htrap⟩ :=
    exists_w2_directed_annular_band_cutoff_flow_5d S A (w2_directed_forward_spread S)
      r₀ R A₀ B₀ (A₀ - 1) (B₀ + 1) 1 (by norm_num) hA₀ hB₀ (by linarith) (by linarith)
  let K : Set M := {u | |r u - r₀| ≤ R + 4 ∧ A₀ ≤ F u ∧ F u ≤ B₀}
  have hNoK (u : M) (hu : u ∈ K) : ¬ IsCriticalPt 5 F u :=
    hNo u hu.1 (hzF.trans_le hu.2.1)
  have hFK : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F := A.F_self_smooth_int
  have hΦcont (t : ℝ) : Continuous (Φ t) :=
    hΦsm.continuous.comp (continuous_const.prodMk continuous_id)
  have htimecont (x : M) : Continuous (fun t => Φ t x) :=
    hΦsm.continuous.comp (continuous_id.prodMk continuous_const)
  have hder (t : ℝ) : HasDerivAt (fun s => F (Φ s z)) (Y.lieDeriv F (Φ t z)) t :=
    (hΦcurve z).hasDerivAt_comp isOpen_univ hFK (Set.mem_univ t)
  have hmono : Monotone (fun t => F (Φ t z)) := by
    apply monotone_of_deriv_nonneg (fun t => (hder t).differentiableAt)
    intro t; rw [(hder t).deriv]; exact hnn _
  have hhit : ∃ T ≥ 0, F (Φ T z) = B₀ := by
    by_contra hn
    have hbd (t : ℝ) (ht : 0 ≤ t) : F (Φ t z) ≤ B₀ := by
      by_contra hnot
      have hF0 : F (Φ 0 z) ≤ B₀ := by rw [hΦ0]; exact hAB.le
      obtain ⟨s, hs, he⟩ := intermediate_value_Icc ht (hFK.continuous.comp (htimecont z)).continuousOn
        ⟨hF0, (lt_of_not_ge hnot).le⟩
      exact hn ⟨s, hs.1, he⟩
    have htr (t : ℝ) (ht : 0 ≤ t) : Φ t z ∈ K := by
      have hm := hmono ht
      change F (Φ 0 z) ≤ F (Φ t z) at hm
      rw [hΦ0] at hm
      exact htrap z hzr t hm (hbd t ht)
    obtain ⟨p, hp, hpc, _⟩ := w2_exists_critical_cluster_of_compact_trap_5d Y F hFK hnn Φ hΦ0
      hΦadd hΦcont hΦcurve z B₀ hbd hK htr (fun p hp hn => hpos p (hKW hp) hn)
    exact hNoK p hp hpc
  obtain ⟨T, hT, hFT⟩ := hhit
  have htraj (t : ℝ) (ht : t ∈ Set.Icc 0 T) : Φ t z ∈ K := by
    have hlo := hmono ht.1
    have hhi := hmono ht.2
    change F (Φ 0 z) ≤ F (Φ t z) at hlo
    change F (Φ t z) ≤ F (Φ T z) at hhi
    rw [hΦ0] at hlo; rw [hFT] at hhi
    exact htrap z hzr t hlo hhi
  let w := Φ T z
  have hwK : w ∈ K := htraj _ ⟨hT, le_rfl⟩
  have hwr : S.r_sm w.1 ≤ r₀ + R + 4 := by
    have hh := (abs_le.mp hwK.1).2; change S.r_sm w.1 - r₀ ≤ R + 4 at hh; linarith
  obtain ⟨u, ν, hν⟩ := hTop w.1 hwr (by change b ≤ F w; rw [hFT])
  let α : Path z.1 w.1 := {
    toFun := fun t => (Φ (T * (t : ℝ)) z).1
    continuous_toFun := continuous_subtype_val.comp ((htimecont z).comp (continuous_const.mul continuous_subtype_val))
    source' := by simp [hΦ0]
    target' := by simp [w] }
  have hα (t : unitInterval) : |S.r_sm (α t) - r₀| ≤ R + 4 ∧ c < S.F_self (α t) := by
    have htt : T * (t : ℝ) ∈ Set.Icc 0 T :=
      ⟨mul_nonneg hT t.2.1, by calc T * (t : ℝ) ≤ T * 1 := mul_le_mul_of_nonneg_left t.2.2 hT
        _ = T := mul_one _⟩
    have hh := htraj _ htt
    exact ⟨hh.1, hzF.trans_le hh.2.1⟩
  refine ⟨u, α.trans ν, fun t => ?_⟩
  rw [Path.trans_apply]
  split_ifs
  · exact hα _
  · exact ⟨by rw [(hν _).1]; exact hwK.1, (hν _).2⟩

/-- Controlled interior bridge above `c` via the top end `U` (mirror of `w2_exists_trade_lower_bridge_5d`). -/
theorem w2_swarm_upper_bridge_5d
    (S : WallTrappedSelfIndexedStructure hU D eU δ)
    (hEnd : HasControlledEndPaths5D S.toBoundedSpread 1)
    (p q : CappedInterior U) (x y : U)
    (μ : Path p.1 (cappedTop U x)) (ν : Path q.1 (cappedTop U y))
    (β : Path p.1 q.1) (r₀ R c : ℝ) (hc : c < 11 / 2)
    (hμ : ∀ t, |S.r_sm (μ t) - r₀| ≤ R ∧ c < S.F_self (μ t))
    (hν : ∀ t, |S.r_sm (ν t) - r₀| ≤ R ∧ c < S.F_self (ν t))
    (hβ : ∀ t, |S.r_sm (β t) - r₀| ≤ R) :
    ∃ α : Path p q, ∀ t, |S.r_sm (α t).1 - r₀| < R + 2 ∧ c < S.F_self (α t).1 := by
  let γ := (μ.symm.trans β).trans ν
  have hγ (t : unitInterval) : |S.r_sm (γ t) - r₀| ≤ R := by
    change |S.r_sm (((μ.symm.trans β).trans ν) t) - r₀| ≤ R
    rw [Path.trans_apply]; split_ifs
    · rw [Path.trans_apply]; split_ifs
      · exact (hμ _).1
      · exact hβ _
    · exact (hν _).1
  obtain ⟨βtop, hβtop⟩ := hEnd.hTop x y (r₀ - R) (r₀ + R) γ (fun t => by
    change r₀ - R ≤ S.r_sm (γ t) ∧ S.r_sm (γ t) ≤ r₀ + R
    have hh := abs_le.mp (hγ t); exact ⟨by linarith [hh.1], by linarith [hh.2]⟩)
  let βtop' : Path (cappedTop U x) (cappedTop U y) := βtop.map (cappedTop U).continuous
  let α₀ := (μ.trans βtop').trans ν.symm
  let O : Set (CappedCylinder U) := {z | |S.r_sm z - r₀| < R + 2 ∧ c < S.F_self z}
  have hO : IsOpen O := (isOpen_lt (S.r_sm_continuous.sub continuous_const).abs continuous_const).inter
    (isOpen_lt continuous_const S.F_self_continuous)
  have htopPath (t : unitInterval) : βtop' t ∈ O := by
    change |S.r_sm (cappedTop U (βtop t)) - r₀| < R + 2 ∧ c < S.F_self (cappedTop U (βtop t))
    have hβ := hβtop t
    change r₀ - R - 1 ≤ S.r_sm (cappedTop U (βtop t)) ∧ S.r_sm (cappedTop U (βtop t)) ≤ r₀ + R + 1 at hβ
    refine ⟨abs_lt.mpr ⟨by linarith [hβ.1], by linarith [hβ.2]⟩, ?_⟩
    rw [S.F_self_top]; exact hc
  apply w2_exists_interior_path_of_capped_path hO α₀
  intro t
  change ((μ.trans βtop').trans ν.symm) t ∈ O
  rw [Path.trans_apply]; split_ifs
  · rw [Path.trans_apply]; split_ifs
    · exact ⟨(hμ _).1.trans_lt (by linarith), (hμ _).2⟩
    · exact htopPath _
  · exact ⟨(hν _).1.trans_lt (by linarith), (hν _).2⟩

end TopBridge

#print axioms w2_swarm_regular_hit_time_smooth_5d
#print axioms w2_swarm_hit_proj_immersion_5d
#print axioms w2_swarm_directed_projection_smooth_5d
#print axioms w2_swarm_uniform_bottom_clamp_5d
#print axioms w2_swarm_uniform_top_clamp_5d
#print axioms w2_swarm_top_collar_paths_5d
#print axioms w2_swarm_ascend_to_top_5d
#print axioms w2_swarm_upper_bridge_5d

end Poincare4DModern.Outer.Close6
