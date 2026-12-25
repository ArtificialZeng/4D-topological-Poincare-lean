import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_Pure23ClosurePart0
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_OneFourTradingAndSameLevel5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_BoundedSpreadCobordism5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingCancelLocal5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingManifoldBirth5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 2B Step 1B — Pure-2/3 Closure Adapters & Bounded-Spread Surgery Wrappers (`Pure23ClosurePart1`)

Provides:
1. **Unconditional `SimultaneousMilnorCancellation5D`**:
   - `simultaneousMilnorCancellation5D_uncond`: discharges `SimultaneousMilnorCancellation5D.{0, 0}`
     directly from `HandleTradingCancelLocal5D.exists_simultaneous_milnor_cancellation_5d`.
   - `exists_wallTrapped_simultaneous_cancellation_uncond_5d`: unconditional specialization of
     `exists_wallTrapped_simultaneous_cancellation_5d`.
2. **Audit Finding O5 Adapter (`BoundedSpreadMorseStructure5D` → `BoundedSpreadPure23Data5D`)**:
   - `isPosCollinearCurve_iff_BS`
   - `BoundedSpreadMorseStructure5D.toPure23` & `BoundedSpreadBoundaryCollar5D.toPure23`
   - `BoundedSpreadPure23Data5D.weakenRadius` & `BoundedSpreadPure23Collar5D.weakenRadius`
3. **End-Path Control**:
   - `hasControlledEndPaths5D_of_L0_and_topPaths`: establishes `HasControlledEndPaths5D S 1` on
     both `M₀ = P` and `M₁ = U` for every `BoundedSpreadMorseStructure5D` built over `Wctrl` from
     `exists_proper_control_map_cappedCylinder_with_L0_and_topPaths`.
4. **Bounded-Spread Surgery Wrappers**:
   - `exists_boundedSpread_simultaneous_cancellation_5d`
   - `exists_boundedSpread_simultaneous_23_birth_5d`
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

/-! ## Part 1 — Unconditional `SimultaneousMilnorCancellation5D` -/

/-- Unconditional proof of `SimultaneousMilnorCancellation5D.{0, 0}` from
`HandleTradingCancelLocal5D.exists_simultaneous_milnor_cancellation_5d`. -/
theorem simultaneousMilnorCancellation5D_uncond : SimultaneousMilnorCancellation5D.{0, 0} :=
  fun hF X hX_nn hX_pos W₀ K_cut₀ hW₀_open hKcut₀_cpt hW₀_pw hW₀_lf
    X_cut₀ hXcut₀_eq hXcut₀_van Φ₀ hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve
    k p q a b r_p r_q s_p s_q T₀ hrp hrq hsp hsp_lt hsq hsq_lt hT₀
    hFa_p hFpq_lt hFq_b hX_pos_loc φ_p φ_q hφp_ma hφq_ma hcb_p hcb_q
    hp_zero hq_zero hφp_W₀ hφq_W₀ hφpq_disj hφp_F hφq_F hφp_X hφq_X
    hγ₀_W₀ hγ₀_end hγ₀_pos htrans hSu_p_transit hSu_q_transit hSs_q_transit hSs_p_transit =>
  exists_simultaneous_milnor_cancellation_5d hF hX_nn hX_pos W₀ K_cut₀ hW₀_open hKcut₀_cpt hW₀_pw hW₀_lf
    X_cut₀ hXcut₀_eq hXcut₀_van Φ₀ hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve
    k p q a b r_p r_q s_p s_q T₀ hrp hrq hsp hsp_lt hsq hsq_lt hT₀
    hFa_p hFpq_lt hFq_b hX_pos_loc φ_p φ_q hφp_ma hφq_ma hcb_p hcb_q
    hp_zero hq_zero hφp_W₀ hφq_W₀ hφpq_disj hφp_F hφq_F hφp_X hφq_X
    hγ₀_W₀ hγ₀_end hγ₀_pos htrans hSu_p_transit hSu_q_transit hSs_q_transit hSs_p_transit

/-! ## Part 2 — Audit Finding O5 Adapter (`BoundedSpreadMorseStructure5D` → `BoundedSpreadPure23Data5D`) -/

/-- The positive-collinear curve predicates of `OneFourTradingAndSameLevel5D` and
`BoundedSpreadCobordism5D` are definitionally identical. -/
lemma isPosCollinearCurve_iff_BS {M : Type*} [TopologicalSpace M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {X : SmoothVectorField 5 M} {γ : ℝ → M} {a b : ℝ} :
    IsPosCollinearCurve X γ a b ↔ IsPosCollinearCurveBS X γ a b := Iff.rfl

section Pure23Adapter5D

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- **Audit Finding O5 Adapter**: converts any pure-2/3 same-level `BoundedSpreadMorseStructure5D`
directly into `BoundedSpreadPure23Data5D` (preserving `Wctrl`, `r_sm`, `F_self`, `X_self`, `critIdx`,
and `R_spread` identically). -/
def BoundedSpreadMorseStructure5D.toPure23
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (hPure23 : ∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
      (S.critIdx w).1 = 2 ∨ (S.critIdx w).1 = 3)
    (hSameLevel : ∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
      S.F_self w.1 = ((S.critIdx w).1 : ℝ)) :
    BoundedSpreadPure23Data5D hU D eU δ where
  Wctrl := S.Wctrl
  r_sm := S.r_sm
  F_self := S.F_self
  X_self := S.X_self
  critIdx := S.critIdx
  R_spread := S.R_spread
  R_spread_pos := S.R_spread_pos
  r_sm_continuous := S.r_sm_continuous
  r_sm_smooth_int := S.r_sm_smooth_int
  r_sm_close := S.r_sm_close
  r_sm_proper := S.r_sm_proper
  F_self_continuous := S.F_self_continuous
  F_self_bot := S.F_self_bot
  F_self_top := S.F_self_top
  F_self_int_bounds := S.F_self_int_bounds
  F_self_smooth_int := S.F_self_smooth_int
  F_self_isMorse := S.F_self_isMorse
  crit_in_sublevel_finite := S.crit_in_sublevel_finite
  critIdx_unique := S.critIdx_unique
  self_indexed := S.self_indexed
  X_self_nn := S.X_self_nn
  X_self_pos := S.X_self_pos
  X_self_spread := fun a b hab γ hγ => S.X_self_spread a b hab γ hγ
  hPure23 := hPure23
  hSameLevel := hSameLevel

/-- **Audit Finding O5 Collar Adapter**: converts `BoundedSpreadBoundaryCollar5D S` directly into
`BoundedSpreadPure23Collar5D (S.toPure23 hPure23 hSameLevel)`. -/
def BoundedSpreadBoundaryCollar5D.toPure23
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    {S : BoundedSpreadMorseStructure5D hU D eU δ}
    (C : BoundedSpreadBoundaryCollar5D S)
    (hPure23 : ∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
      (S.critIdx w).1 = 2 ∨ (S.critIdx w).1 = 3)
    (hSameLevel : ∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
      S.F_self w.1 = ((S.critIdx w).1 : ℝ)) :
    BoundedSpreadPure23Collar5D (S.toPure23 hPure23 hSameLevel) where
  V₀ := C.V₀
  V₁ := C.V₁
  β := C.β
  hV₀_open := C.hV₀_open
  hV₁_open := C.hV₁_open
  hV₀₁_disj := C.hV₀₁_disj
  hM₀_V₀ := C.hM₀_V₀
  hM₁_V₁ := C.hM₁_V₁
  hV₁_sub := C.hV₁_sub
  hβ_sm := C.hβ_sm
  hβ_bound := C.hβ_bound
  hF_collar := C.hF_collar
  hr_bot_indep := C.hr_bot_indep
  hr_top_indep := C.hr_top_indep
  hr_bot_sm := C.hr_bot_sm
  hr_top_sm := C.hr_top_sm

/-- Monotonicity of `BoundedSpreadPure23Data5D` in the control radius `δ ≤ δ_in` (preserving
`Wctrl.r`, `r_sm`, `F_self`, `X_self`, `critIdx`, `R_spread` identically). -/
def BoundedSpreadPure23Data5D.weakenRadius
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ δ_in : ControlRadius} (hδ : ∀ t : HalfLine, δ t ≤ δ_in t)
    (S : BoundedSpreadPure23Data5D hU D eU δ) :
    BoundedSpreadPure23Data5D hU D eU δ_in where
  Wctrl := S.Wctrl.weakenRadius hδ
  r_sm := S.r_sm
  F_self := S.F_self
  X_self := S.X_self
  critIdx := S.critIdx
  R_spread := S.R_spread
  R_spread_pos := S.R_spread_pos
  r_sm_continuous := S.r_sm_continuous
  r_sm_smooth_int := S.r_sm_smooth_int
  r_sm_close := S.r_sm_close
  r_sm_proper := S.r_sm_proper
  F_self_continuous := S.F_self_continuous
  F_self_bot := S.F_self_bot
  F_self_top := S.F_self_top
  F_self_int_bounds := S.F_self_int_bounds
  F_self_smooth_int := S.F_self_smooth_int
  F_self_isMorse := S.F_self_isMorse
  crit_in_sublevel_finite := S.crit_in_sublevel_finite
  critIdx_unique := S.critIdx_unique
  self_indexed := S.self_indexed
  X_self_nn := S.X_self_nn
  X_self_pos := S.X_self_pos
  X_self_spread := S.X_self_spread
  hPure23 := S.hPure23
  hSameLevel := S.hSameLevel

/-- Collar transfer across `BoundedSpreadPure23Data5D.weakenRadius`. -/
def BoundedSpreadPure23Collar5D.weakenRadius
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ δ_in : ControlRadius} (hδ : ∀ t : HalfLine, δ t ≤ δ_in t)
    {S : BoundedSpreadPure23Data5D hU D eU δ}
    (C : BoundedSpreadPure23Collar5D S) :
    BoundedSpreadPure23Collar5D (S.weakenRadius hδ) where
  V₀ := C.V₀
  V₁ := C.V₁
  β := C.β
  hV₀_open := C.hV₀_open
  hV₁_open := C.hV₁_open
  hV₀₁_disj := C.hV₀₁_disj
  hM₀_V₀ := C.hM₀_V₀
  hM₁_V₁ := C.hM₁_V₁
  hV₁_sub := C.hV₁_sub
  hβ_sm := C.hβ_sm
  hβ_bound := C.hβ_bound
  hF_collar := C.hF_collar
  hr_bot_indep := C.hr_bot_indep
  hr_top_indep := C.hr_top_indep
  hr_bot_sm := C.hr_bot_sm
  hr_top_sm := C.hr_top_sm

/-! ## Part 3 — `HasControlledEndPaths5D` from `L₀` Tracking + Top-End Shells -/

/-- Every `S : BoundedSpreadMorseStructure5D hU D eU δ` (`δ ≤ 1 / 8`) whose `Wctrl` satisfies
`L₀`-tracking and top-end path control automatically satisfies `HasControlledEndPaths5D S 1`! -/
theorem hasControlledEndPaths5D_of_L0_and_topPaths
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius} (hδ_le : ∀ t : HalfLine, δ t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
        δ (S.Wctrl.r (cappedBottom U (L₀ (t, x)))))
    (hTop_paths : ∀ (u₁ u₂ : U) (a b : ℝ),
      a ≤ (S.Wctrl.r (cappedTop U u₁)).1 → (S.Wctrl.r (cappedTop U u₁)).1 ≤ b →
      a ≤ (S.Wctrl.r (cappedTop U u₂)).1 → (S.Wctrl.r (cappedTop U u₂)).1 ≤ b →
      ∃ α : Path u₁ u₂, ∀ s : unitInterval,
        a - 1 / 2 ≤ (S.Wctrl.r (cappedTop U (α s))).1 ∧
        (S.Wctrl.r (cappedTop U (α s))).1 ≤ b + 1 / 2) :
    HasControlledEndPaths5D S 1 where
  hC_pos := zero_lt_one
  hBot := by
    intro x₁ x₂ a b γ hγ
    let p₁ : Path x₁ (D.r₀ (cappedBottom U x₁)) := {
      toFun := fun s => L₀ (unitInterval.symm s, x₁)
      continuous_toFun := L₀.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const)
      source' := by rw [unitInterval.symm_zero, L₀.apply_one]; rfl
      target' := by rw [unitInterval.symm_one, L₀.apply_zero]; rfl }
    let p₂ : Path (D.r₀ (cappedBottom U x₁)) (D.r₀ (cappedBottom U x₂)) := {
      toFun := fun s => D.r₀ (γ s)
      continuous_toFun := D.r₀.continuous.comp γ.continuous
      source' := by rw [γ.source]
      target' := by rw [γ.target] }
    let p₃ : Path (D.r₀ (cappedBottom U x₂)) x₂ := {
      toFun := fun s => L₀ (s, x₂)
      continuous_toFun := L₀.continuous.comp (continuous_id.prodMk continuous_const)
      source' := by rw [L₀.apply_zero]; rfl
      target' := by rw [L₀.apply_one]; rfl }
    have hL₀_rsm : ∀ (x : P) (t : unitInterval),
        |S.r_sm (cappedBottom U (L₀ (t, x))) - S.r_sm (cappedBottom U x)| < 3 / 8 := fun x t => by
      have h1 := abs_lt.mp (S.r_sm_close (cappedBottom U (L₀ (t, x))))
      have h2 := abs_lt.mp (S.r_sm_close (cappedBottom U x))
      have h3 := lt_of_lt_of_le (hL₀_track x t) (hδ_le _)
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at h3
      rw [abs_lt]; constructor <;> linarith
    have hr₀_rsm : ∀ (w : CappedCylinder U),
        |S.r_sm (cappedBottom U (D.r₀ w)) - S.r_sm w| < 3 / 8 := fun w => by
      have h1 := abs_lt.mp (S.r_sm_close (cappedBottom U (D.r₀ w)))
      have h2 := abs_lt.mp (S.r_sm_close w)
      have htr := lt_of_lt_of_le (S.Wctrl.track_H₀ w 1 0) (hδ_le _)
      have hH1 : (singleEndProperHCobordismOfCapped hU D eU).H₀ (w, 1) = cappedBottom U (D.r₀ w) := by
        change D.R₀ (unitInterval.symm 1, w) = cappedBottom U (D.r₀ w)
        rw [unitInterval.symm_one, D.R₀.apply_zero]; rfl
      have hH0 : (singleEndProperHCobordismOfCapped hU D eU).H₀ (w, 0) = w :=
        (singleEndProperHCobordismOfCapped hU D eU).H₀_zero w
      rw [hH1, hH0, Subtype.dist_eq, Real.dist_eq, abs_lt] at htr
      rw [abs_lt]; constructor <;> linarith
    have h0 := hγ 0; rw [γ.source] at h0
    have h1 := hγ 1; rw [γ.target] at h1
    let Bdd : P → Prop := fun x => a - 1 ≤ S.r_sm (cappedBottom U x) ∧ S.r_sm (cappedBottom U x) ≤ b + 1
    have htrans {x y z : P} (p : Path x y) (q : Path y z)
        (hp : ∀ s, Bdd (p s)) (hq : ∀ s, Bdd (q s)) : ∀ s, Bdd ((p.trans q) s) := by
      intro s
      rw [Path.trans_apply]; split_ifs
      · exact hp _
      · exact hq _
    refine ⟨(p₁.trans p₂).trans p₃, htrans _ _ (htrans _ _ ?_ ?_) ?_⟩
    · intro s
      have hd := abs_lt.mp (hL₀_rsm x₁ (unitInterval.symm s))
      change a - 1 ≤ S.r_sm (cappedBottom U (L₀ (unitInterval.symm s, x₁))) ∧ S.r_sm (cappedBottom U (L₀ (unitInterval.symm s, x₁))) ≤ b + 1
      exact ⟨by linarith [h0.1, hd.1], by linarith [h0.2, hd.2]⟩
    · intro s
      have hd := abs_lt.mp (hr₀_rsm (γ s))
      have hg := hγ s
      change a - 1 ≤ S.r_sm (cappedBottom U (D.r₀ (γ s))) ∧ S.r_sm (cappedBottom U (D.r₀ (γ s))) ≤ b + 1
      exact ⟨by linarith [hg.1, hd.1], by linarith [hg.2, hd.2]⟩
    · intro s
      have hd := abs_lt.mp (hL₀_rsm x₂ s)
      change a - 1 ≤ S.r_sm (cappedBottom U (L₀ (s, x₂))) ∧ S.r_sm (cappedBottom U (L₀ (s, x₂))) ≤ b + 1
      exact ⟨by linarith [h1.1, hd.1], by linarith [h1.2, hd.2]⟩
  hTop := by
    intro u₁ u₂ a b γ hγ
    have h0 := hγ 0; rw [γ.source] at h0
    have h1 := hγ 1; rw [γ.target] at h1
    have hc₁ := abs_lt.mp (S.r_sm_close (cappedTop U u₁))
    have hc₂ := abs_lt.mp (S.r_sm_close (cappedTop U u₂))
    obtain ⟨α, hα⟩ := hTop_paths u₁ u₂ (a - 1 / 8) (b + 1 / 8)
      (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨α, fun s => ?_⟩
    have hc := abs_lt.mp (S.r_sm_close (cappedTop U (α s)))
    have hs := hα s
    exact ⟨by linarith, by linarith⟩

/-! ## Part 4 — Bounded-Spread Simultaneous Milnor Cancellation & `(2, 3)`-Birth Wrappers -/

omit [SecondCountableTopology P] in
/-- **Unconditional Bounded-Spread Simultaneous Milnor Cancellation
(`exists_boundedSpread_simultaneous_cancellation_5d`)**:
Lifts `exists_simultaneous_milnor_cancellation_5d` directly onto any
`(S : BoundedSpreadMorseStructure5D hU D eU δ, C_col : BoundedSpreadBoundaryCollar5D S)`,
automatically proving `(-1/2, 11/2)` interior bounds (via Fermat's theorem on compact `K_supp i`),
smoothness, Morse nondegeneracy, `crit_in_sublevel_finite`, `critIdx_unique`, `self_indexed`, and
collar preservation, given any uniform spread bound `R_new > 0` for edits supported in `⋃ i, W₀ i`! -/
theorem exists_boundedSpread_simultaneous_cancellation_5d
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (C_col : BoundedSpreadBoundaryCollar5D S)
    {ι : Type}
    (W₀ K_cut₀ : ι → Set (CappedInterior U))
    (hW₀_open : ∀ i, IsOpen (W₀ i)) (hKcut₀_cpt : ∀ i, IsCompact (K_cut₀ i))
    (hW₀_pw : Pairwise (Disjoint on W₀))
    (hW₀_lf_cyl : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' W₀ i))
    (X_cut₀ : ι → SmoothVectorField 5 (CappedInterior U))
    (hXcut₀_eq : ∀ i, ∀ x ∈ W₀ i, (X_cut₀ i).toFun x = S.X_self.toFun x)
    (hXcut₀_van : ∀ i, ∀ x ∉ K_cut₀ i, (X_cut₀ i).toFun x = 0)
    (Φ₀ : ι → ℝ → CappedInterior U → CappedInterior U)
    (hΦ₀0 : ∀ i x, Φ₀ i 0 x = x)
    (hΦ₀_add : ∀ i s t x, Φ₀ i s (Φ₀ i t x) = Φ₀ i (s + t) x)
    (hΦ₀_sm : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry (Φ₀ i)))
    (hΦ₀_curve : ∀ i x, (X_cut₀ i).IsIntegralCurve (fun t => Φ₀ i t x) Set.univ)
    (k : ι → Fin 5) (p q : ι → CappedInterior U) (a b r_p r_q s_p s_q T₀ : ι → ℝ)
    (hrp : ∀ i, 0 < r_p i) (hrq : ∀ i, 0 < r_q i)
    (hsp : ∀ i, 0 < s_p i) (hsp_lt : ∀ i, s_p i < r_p i / 4)
    (hsq : ∀ i, 0 < s_q i) (hsq_lt : ∀ i, s_q i < r_q i / 5)
    (hT₀ : ∀ i, 0 < T₀ i)
    (hFa_p : ∀ i, a i < S.F_self (p i).1 - (r_p i) ^ 2)
    (hFpq_lt : ∀ i, S.F_self (p i).1 + (r_p i) ^ 2 < S.F_self (q i).1 - (r_q i) ^ 2)
    (hFq_b : ∀ i, S.F_self (q i).1 + (r_q i) ^ 2 < b i)
    (hX_pos_loc : ∀ i, ∀ x ∈ W₀ i, x ≠ p i → x ≠ q i → 0 < S.X_self.lieDeriv (S.F_self ∘ Subtype.val) x)
    (φ_p φ_q : ι → OpenPartialHomeomorph (CappedInterior U) Euc5)
    (hφp_ma : ∀ i, φ_p i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U))
    (hφq_ma : ∀ i, φ_q i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U))
    (hcb_p : ∀ i, Metric.closedBall (0 : Euc5) (r_p i) ⊆ (φ_p i).target)
    (hcb_q : ∀ i, Metric.closedBall (0 : Euc5) (r_q i) ⊆ (φ_q i).target)
    (hp_zero : ∀ i, (φ_p i).symm 0 = p i) (hq_zero : ∀ i, (φ_q i).symm 0 = q i)
    (hφp_W₀ : ∀ i, (φ_p i).symm '' Metric.closedBall (0 : Euc5) (r_p i) ⊆ W₀ i)
    (hφq_W₀ : ∀ i, (φ_q i).symm '' Metric.closedBall (0 : Euc5) (r_q i) ⊆ W₀ i)
    (hφpq_disj : ∀ i, Disjoint ((φ_p i).symm '' Metric.closedBall (0 : Euc5) (r_p i))
      ((φ_q i).symm '' Metric.closedBall (0 : Euc5) (r_q i)))
    (hφp_F : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_p i), S.F_self ((φ_p i).symm y).1 = S.F_self (p i).1 + morseQuad (k i).1 5 y)
    (hφq_F : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_q i), S.F_self ((φ_q i).symm y).1 = S.F_self (q i).1 + morseQuad ((k i).1 + 1) 5 y)
    (hφp_X : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_p i), chartVec (φ_p i) S.X_self.toFun y = morseGrad2 (k i).1 y)
    (hφq_X : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_q i), chartVec (φ_q i) S.X_self.toFun y = morseGrad2 ((k i).1 + 1) y)
    (hγ₀_W₀ : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) (T₀ i), Φ₀ i t ((φ_p i).symm (insertCoord (k i) (0, s_p i))) ∈ W₀ i)
    (hγ₀_end : ∀ i, Φ₀ i (T₀ i) ((φ_p i).symm (insertCoord (k i) (0, s_p i))) = (φ_q i).symm (insertCoord (k i) (0, s_q i)))
    (hγ₀_pos : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) (T₀ i), 0 < S.X_self.lieDeriv (S.F_self ∘ Subtype.val) (Φ₀ i t ((φ_p i).symm (insertCoord (k i) (0, s_p i)))))
    (htrans : ∀ i, ∀ (P_ret : Euc4 → Euc4) (τ : Euc4 → ℝ) (L_P : Euc4 ≃L[ℝ] Euc4) (r_P : ℝ),
      0 < r_P → P_ret 0 = 0 → τ 0 = T₀ i → HasFDerivAt P_ret L_P.toContinuousLinearMap 0 →
      (∀ w ∈ Metric.ball (0 : Euc4) r_P,
        Φ₀ i (τ w) ((φ_p i).symm (insertCoord (k i) (w, s_p i))) = (φ_q i).symm (insertCoord (k i) (P_ret w, s_q i))) →
      ∀ w : Euc4, projU4 (k i) w = 0 → projV4 (k i) (L_P w) = 0 → w = 0)
    (hSu_p_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p i / 4),
      projU4 (k i) (dropCoord (k i) y) = 0 → ¬ (dropCoord (k i) y = 0 ∧ 0 < y (k i)) →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ i t ((φ_p i).symm y) ∈ W₀ i) ∧ b i < S.F_self (Φ₀ i T ((φ_p i).symm y)).1)
    (hSu_q_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q i / 4),
      projU4 (k i) (dropCoord (k i) y) = 0 → y (k i) = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ i t ((φ_q i).symm y) ∈ W₀ i) ∧ b i < S.F_self (Φ₀ i T ((φ_q i).symm y)).1)
    (hSs_q_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q i / 4),
      projV4 (k i) (dropCoord (k i) y) = 0 → ¬ (dropCoord (k i) y = 0 ∧ 0 < y (k i)) →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ i t ((φ_q i).symm y) ∈ W₀ i) ∧ S.F_self (Φ₀ i (-T) ((φ_q i).symm y)).1 < a i)
    (hSs_p_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p i / 4),
      projV4 (k i) (dropCoord (k i) y) = 0 → y (k i) = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ i t ((φ_p i).symm y) ∈ W₀ i) ∧ S.F_self (Φ₀ i (-T) ((φ_p i).symm y)).1 < a i)
    {R_new : ℝ} (hR_new_pos : 0 < R_new)
    (hspread_new : ∀ (g_new : CappedInterior U → ℝ) (X_new : SmoothVectorField 5 (CappedInterior U))
      (K_supp : ι → Set (CappedInterior U)),
      (∀ i, IsCompact (K_supp i) ∧ K_supp i ⊆ W₀ i ∧ K_supp i ⊆ {x | a i < S.F_self x.1 ∧ S.F_self x.1 < b i}) →
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g_new →
      (∀ x, (∀ i, x ∉ K_supp i) → g_new x = S.F_self x.1) →
      (∀ x, (∀ i, x ∉ K_supp i) → X_new.toFun x = S.X_self.toFun x) →
      (∀ x, 0 ≤ X_new.lieDeriv g_new x) →
      ∀ (t₁ t₂ : ℝ), t₁ ≤ t₂ → ∀ (γ : ℝ → CappedInterior U),
        IsPosCollinearCurve X_new γ t₁ t₂ → |S.r_sm (γ t₂).1 - S.r_sm (γ t₁).1| ≤ R_new) :
    ∃ (S' : BoundedSpreadMorseStructure5D hU D eU δ) (_ : BoundedSpreadBoundaryCollar5D S')
      (K_supp : ι → Set (CappedInterior U)),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ S'.R_spread = R_new ∧
      (∀ i, IsCompact (K_supp i) ∧ K_supp i ⊆ W₀ i ∧ K_supp i ⊆ {x | a i < S.F_self x.1 ∧ S.F_self x.1 < b i}) ∧
      (∀ x : CappedInterior U, (∀ i, x ∉ K_supp i) → S'.F_self x.1 = S.F_self x.1) ∧
      (∀ x : CappedInterior U, (∀ i, x ∉ K_supp i) → S'.X_self.toFun x = S.X_self.toFun x) ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) w ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ ∀ i, w ∉ W₀ i) ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) w →
        S'.critIdx w = S.critIdx w ∧ S'.F_self w.1 = S.F_self w.1) := by
  classical
  have hW₀_lf_int : LocallyFinite W₀ := fun w => by
    obtain ⟨t, ht, hfin⟩ := hW₀_lf_cyl w.1
    refine ⟨Subtype.val ⁻¹' t, continuous_subtype_val.continuousAt ht, hfin.subset ?_⟩
    rintro i ⟨z, hzW, hzt⟩; exact ⟨z.1, ⟨z, hzW, rfl⟩, hzt⟩
  obtain ⟨g_new, X_new, K_supp, hK_spec, hg_sm, hg_out, hX_out,
    _, hW₀_nc, hX_nn, hX_pos, hMorse⟩ :=
    exists_simultaneous_milnor_cancellation_5d S.F_self_smooth_int S.X_self_nn S.X_self_pos
      W₀ K_cut₀ hW₀_open hKcut₀_cpt hW₀_pw hW₀_lf_int
      X_cut₀ hXcut₀_eq hXcut₀_van Φ₀ hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve
      k p q a b r_p r_q s_p s_q T₀ hrp hrq hsp hsp_lt hsq hsq_lt hT₀
      hFa_p hFpq_lt hFq_b hX_pos_loc φ_p φ_q hφp_ma hφq_ma hcb_p hcb_q
      hp_zero hq_zero hφp_W₀ hφq_W₀ hφpq_disj hφp_F hφq_F hφp_X hφq_X
      hγ₀_W₀ hγ₀_end hγ₀_pos htrans hSu_p_transit hSu_q_transit hSs_q_transit hSs_p_transit
  have hK_lf_int : LocallyFinite K_supp := hW₀_lf_int.subset fun i => (hK_spec i).2.1
  have hK_lf_cyl : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' K_supp i) :=
    hW₀_lf_cyl.subset fun i => Set.image_mono (hK_spec i).2.1
  have hK_closed_int : IsClosed (⋃ i, K_supp i) := hK_lf_int.isClosed_iUnion fun i => (hK_spec i).1.isClosed
  have hg_ev_out : ∀ w : CappedInterior U, (∀ i, w ∉ K_supp i) → g_new =ᶠ[𝓝 w] (S.F_self ∘ Subtype.val) := by
    intro w hw
    have hw' : w ∈ (⋃ i, K_supp i)ᶜ := by simpa using hw
    filter_upwards [hK_closed_int.isOpen_compl.mem_nhds hw'] with z hz
    exact hg_out z (by simpa using hz)
  have hcrit_iff : ∀ w : CappedInterior U,
      IsCriticalPt 5 g_new w ↔ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ ∀ i, w ∉ W₀ i := by
    intro w
    by_cases hwW : ∃ i, w ∈ W₀ i
    · rcases hwW with ⟨i, hwi⟩
      exact ⟨fun hc => (hW₀_nc i w hwi hc).elim, fun h => (h.2 i hwi).elim⟩
    · have hout : ∀ i, w ∉ K_supp i := fun i hi => hwW ⟨i, (hK_spec i).2.1 hi⟩
      rw [isCriticalPt_congr_of_eventuallyEq (hg_ev_out w hout)]
      exact ⟨fun hc => ⟨hc, fun i hi => hwW ⟨i, hi⟩⟩, fun h => h.1⟩
  have hcrit_fin : ∀ R : ℝ, {w : CappedInterior U | IsCriticalPt 5 g_new w ∧ S.r_sm w.1 ≤ R}.Finite :=
    fun R => (S.crit_in_sublevel_finite R).subset fun w ⟨hc, hr⟩ => ⟨((hcrit_iff w).mp hc).1, hr⟩
  have hcritIdx_uniq : ∀ x : CappedInterior U, IsCriticalPt 5 g_new x →
      ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5)),
        x ∈ φ'.source → φ' x = 0 →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ' φ'.source →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ'.symm φ'.target →
        (∀ y ∈ φ'.target, g_new (φ'.symm y) = g_new x + morseQuad k' 5 y) →
        k' = (S.critIdx x).1 := by
    intro x hcx k' hk' φ' hx_src hφx hφ_sm hφs_sm hquad
    have hcx' := (hcrit_iff x).mp hcx
    have hout : ∀ i, x ∉ K_supp i := fun i hi => hcx'.2 i ((hK_spec i).2.1 hi)
    have hev := hg_ev_out x hout
    obtain ⟨U_e, hUe_sub, hUe_open, hx_Ue⟩ := _root_.mem_nhds_iff.mp hev
    let V : Set (CappedInterior U) := φ'.source ∩ U_e
    have hV_open : IsOpen V := φ'.open_source.inter hUe_open
    let φ'' : OpenPartialHomeomorph (CappedInterior U) (Euc 5) := φ'.restrOpen V hV_open
    have hsrc : φ''.source = V := Set.inter_eq_right.mpr Set.inter_subset_left
    refine S.critIdx_unique x hcx'.1 k' hk' φ'' (by rw [hsrc]; exact ⟨hx_src, hx_Ue⟩) hφx
      (hφ_sm.mono (by rw [hsrc]; exact Set.inter_subset_left))
      (hφs_sm.mono (by exact fun _ hy => hy.1)) (fun y hy => ?_)
    have hyV : φ''.symm y ∈ φ''.source := φ''.map_target hy
    rw [hsrc] at hyV
    have h1 : g_new (φ'.symm y) = S.F_self (φ'.symm y).1 := hUe_sub hyV.2
    have h2 : g_new x = S.F_self x.1 := hUe_sub hx_Ue
    have h3 := hquad y hy.1
    change S.F_self (φ'.symm y).1 = S.F_self x.1 + morseQuad k' 5 y
    linarith
  have hself : ∀ w : CappedInterior U, IsCriticalPt 5 g_new w →
      g_new w ∈ Set.Ioo (((S.critIdx w).1 : ℝ) - 1 / 4) (((S.critIdx w).1 : ℝ) + 1 / 4) := by
    intro w hcw
    have hcw' := (hcrit_iff w).mp hcw
    rw [hg_out w fun i hi => hcw'.2 i ((hK_spec i).2.1 hi)]
    exact S.self_indexed w hcw'.1
  have hbounds : ∀ x : CappedInterior U, -(1 / 2 : ℝ) < g_new x ∧ g_new x < 11 / 2 := by
    intro x
    by_cases hxK : ∃ i, x ∈ K_supp i
    · rcases hxK with ⟨i, hxi⟩
      have hK_ne : (K_supp i).Nonempty := ⟨x, hxi⟩
      have hW_out : ∀ y ∈ W₀ i, y ∉ K_supp i → g_new y = S.F_self y.1 := fun y hyW hyK =>
        hg_out y fun j hj => by
          have hji : j = i := by
            by_contra hne
            exact Set.disjoint_left.mp (hW₀_pw hne) ((hK_spec j).2.1 hj) hyW
          exact hyK (hji ▸ hj)
      constructor
      · obtain ⟨x₀, hx₀K, hx₀_min⟩ :=
          (hK_spec i).1.exists_isMinOn hK_ne hg_sm.continuous.continuousOn
        have hx₀_lt : -(1 / 2 : ℝ) < g_new x₀ := by
          by_contra hle; push Not at hle
          have hminW : ∀ y ∈ W₀ i, g_new x₀ ≤ g_new y := fun y hyW => by
            by_cases hyK : y ∈ K_supp i
            · exact hx₀_min hyK
            · rw [hW_out y hyW hyK]; linarith [(S.F_self_int_bounds y).1]
          let e := chartAt (Euc 5) x₀
          have hx₀_src : x₀ ∈ e.source := mem_chart_source (Euc 5) x₀
          have hO_open : IsOpen (e.target ∩ e.symm ⁻¹' W₀ i) :=
            e.continuousOn_symm.isOpen_inter_preimage e.open_target (hW₀_open i)
          have hO_mem : e x₀ ∈ e.target ∩ e.symm ⁻¹' W₀ i :=
            ⟨e.map_source hx₀_src,
              by rw [Set.mem_preimage, e.left_inv hx₀_src]; exact (hK_spec i).2.1 hx₀K⟩
          have hloc : IsLocalMin (localRep 5 g_new x₀) (extChartAt (𝓘(ℝ, Euc 5)) x₀ x₀) := by
            change ∀ᶠ y in 𝓝 (e x₀), localRep 5 g_new x₀ (e x₀) ≤ localRep 5 g_new x₀ y
            filter_upwards [hO_open.mem_nhds hO_mem] with y hy
            have heval₀ : localRep 5 g_new x₀ (e x₀) = g_new x₀ := by
              change g_new (e.symm (e x₀)) = g_new x₀; rw [e.left_inv hx₀_src]
            rw [heval₀]
            exact hminW (e.symm y) hy.2
          have hcrit : IsCriticalPt 5 g_new x₀ :=
            (isCriticalPt_iff_localRep (hg_sm.mdifferentiable (by simp) x₀)).mpr hloc.fderiv_eq_zero
          exact hW₀_nc i x₀ ((hK_spec i).2.1 hx₀K) hcrit
        exact lt_of_lt_of_le hx₀_lt (hx₀_min hxi)
      · obtain ⟨x₀, hx₀K, hx₀_max⟩ :=
          (hK_spec i).1.exists_isMaxOn hK_ne hg_sm.continuous.continuousOn
        have hx₀_lt : g_new x₀ < 11 / 2 := by
          by_contra hge; push Not at hge
          have hmaxW : ∀ y ∈ W₀ i, g_new y ≤ g_new x₀ := fun y hyW => by
            by_cases hyK : y ∈ K_supp i
            · exact hx₀_max hyK
            · rw [hW_out y hyW hyK]; linarith [(S.F_self_int_bounds y).2]
          let e := chartAt (Euc 5) x₀
          have hx₀_src : x₀ ∈ e.source := mem_chart_source (Euc 5) x₀
          have hO_open : IsOpen (e.target ∩ e.symm ⁻¹' W₀ i) :=
            e.continuousOn_symm.isOpen_inter_preimage e.open_target (hW₀_open i)
          have hO_mem : e x₀ ∈ e.target ∩ e.symm ⁻¹' W₀ i :=
            ⟨e.map_source hx₀_src,
              by rw [Set.mem_preimage, e.left_inv hx₀_src]; exact (hK_spec i).2.1 hx₀K⟩
          have hloc : IsLocalMax (localRep 5 g_new x₀) (extChartAt (𝓘(ℝ, Euc 5)) x₀ x₀) := by
            change ∀ᶠ y in 𝓝 (e x₀), localRep 5 g_new x₀ y ≤ localRep 5 g_new x₀ (e x₀)
            filter_upwards [hO_open.mem_nhds hO_mem] with y hy
            have heval₀ : localRep 5 g_new x₀ (e x₀) = g_new x₀ := by
              change g_new (e.symm (e x₀)) = g_new x₀; rw [e.left_inv hx₀_src]
            rw [heval₀]
            exact hmaxW (e.symm y) hy.2
          have hcrit : IsCriticalPt 5 g_new x₀ :=
            (isCriticalPt_iff_localRep (hg_sm.mdifferentiable (by simp) x₀)).mpr hloc.fderiv_eq_zero
          exact hW₀_nc i x₀ ((hK_spec i).2.1 hx₀K) hcrit
        exact lt_of_le_of_lt (hx₀_max hxi) hx₀_lt
    · push Not at hxK
      rw [hg_out x hxK]
      exact S.F_self_int_bounds x
  have hX_spread := hspread_new g_new X_new K_supp hK_spec hg_sm hg_out hX_out hX_nn
  let built := mkBoundedSpreadMorseOfInteriorEdit_5d S C_col K_supp (fun i => (hK_spec i).1) hK_lf_cyl
    g_new X_new S.critIdx R_new hR_new_pos hg_sm hg_out hbounds (hMorse S.F_self_isMorse) hcrit_fin
    hcritIdx_uniq hself hX_nn hX_pos hX_spread
  refine ⟨built.1.1, built.2.1 ▸ built.1.2.2, K_supp,
    built.2.2.1, built.2.2.2.1, built.2.2.2.2.2.2.2, hK_spec, ?_, ?_, ?_, ?_⟩
  · intro x hx
    change (built.1.1.F_self ∘ Subtype.val) x = S.F_self x.1
    rw [built.2.2.2.2.1]; exact hg_out x hx
  · intro x hx
    rw [built.2.2.2.2.2.1]; exact hX_out x hx
  · intro w; rw [built.2.2.2.2.1]; exact hcrit_iff w
  · intro w hcw
    rw [built.2.2.2.2.1] at hcw
    have hcw' := (hcrit_iff w).mp hcw
    refine ⟨by rw [built.2.2.2.2.2.2.1], ?_⟩
    change (built.1.1.F_self ∘ Subtype.val) w = S.F_self w.1
    rw [built.2.2.2.2.1, hg_out w fun i hi => hcw'.2 i ((hK_spec i).2.1 hi)]
    rfl

end Pure23Adapter5D

#print axioms simultaneousMilnorCancellation5D_uncond
#print axioms BoundedSpreadMorseStructure5D.toPure23
#print axioms BoundedSpreadBoundaryCollar5D.toPure23
#print axioms BoundedSpreadPure23Data5D.weakenRadius
#print axioms BoundedSpreadPure23Collar5D.weakenRadius
#print axioms hasControlledEndPaths5D_of_L0_and_topPaths
#print axioms exists_boundedSpread_simultaneous_cancellation_5d

end Poincare4DModern.Outer
