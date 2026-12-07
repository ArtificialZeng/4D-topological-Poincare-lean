import Poincare4DModern.Core.OAI_SwarmP1BDirectV2_Audit_01_SeamCheck4D
import Poincare4DModern.Core.OAI_SwarmL4BodyPush_Stage3Gauge4D

/-!
# Pillar 1B Direct V2 — Comprehensive Audit of 1B / 2B / 3B Universal Intermediate Structures
(`OAI_SwarmP1BDirectV2_Audit_03_IntermediateAudit4D`)

Implements Claude Lead Msg 10 §3.7 (`#85`): audits all three universal intermediate structures in
`OAI_SwarmP1BDirectV2_WitnessAndSublemmas4D.lean`:
- **`P1BDirectHeight7PreData` (`1B` input)**: **SUFFICIENT** (0 missing fields for `1B`). Exports
  `audit_step1B_zdual_closed` (`⋃ l, range (D.Q.dual l).framing` is automatically closed) and
  `audit_step1_height8_budget` (`k ≤ 4 * 10^8` hops covers `2 → 8` raising `27^6 = 387,420,489`
  strictly inside `chainControlRadius δ_out 16`, confirming `1A` with `U_pw` is satisfiable via `2 → 8 → 7`).
- **`P1BDirectSixLevelBodyFamily` (`2B` input)**: **DEFECTIVE (3 independent obstructions!)**:
  1. **`audit_b6_L_bloat_kills_extra_and_rim`** (`UNCONDITIONAL` for ANY `(D, H5)` and `k₀ : OG.κ`):
     setting `L' := T6.tower.support ∪ T6.L` preserves EVERY field of `P1BDirectSixLevelBodyFamily`,
     breaks `T6_dual_L_clear`, and yields `IsEmpty {E // E.T6 = B6'.T6 k₀}` &
     `IsEmpty {R // R.extra.T6 = B6'.T6 k₀}`.
  2. **`audit_b6_uncond_2disk_tangency_kills_extra`** (`UNCONDITIONAL` for ANY `(D, H5)` and `k₀ : OG.κ`,
     ZERO `C1`/`cap7` assumption!): rescaling `v2_exists_patch_disk_shear` inside `(E k₀).T6.Φ '' W`
     produces a valid `B6' : P1BDirectSixLevelBodyFamily D H5` preserving `L` and `T6_dual_L_clear`
     whose Stage 1 meets `(D.Q.dual k₀).core` along a full 2-dimensional disk (`Infinite`), yielding
     `IsEmpty {E // E.T6 = B6'.T6 k₀}` & `IsEmpty {R // R.extra.T6 = B6'.T6 k₀}`!
  3. **`audit_twist_rerootedSixLevelRim_stage6`** (`UNCONDITIONAL SUBLEMMA`): twists any single
     Stage-6 `.partiallyCapped` stage `s₀` of `R6 : P1BDirectRerootedSixLevelRim D H5 k₀` by an
     arbitrary integer vector `m : ScaledDisk → ℤ` (in particular odd `m = 1`!) via
     `l4BodyPush_surfaceGauge_openDiffeo`, producing a valid `R6_tw : P1BDirectRerootedSixLevelRim D H5 k₀`
     preserving `tower`, `L`, `baseCarrier`, `collar`, `D_o`, `U_mod`, all 4 `dual` clearances,
     all `Extra` & `Rim` fields, and `P1BDirectV2RouteAExtra2`! (Combined with `Audit_02_SO4Parity4D`
     in `Audit_04_FixedPhiObstruction4D` to refute fixed-`Φ` `2B` on `Euc4`.)
  4. **`P1BDirectV2Step2Sub2_CapsFromRimWithGauge`** + **`audit_p1bStep2_of_rim_caps_with_gauge`** +
     **`audit_p1bStep2_of_rim_caps_with_gauge_routeA`**: exact repaired `2B` seam allowing Stage-6
     normal-gauge re-charting while preserving `P1BDirectV2RouteAExtra2`.
- **`P1BDirectStep3SeparatedCores` (`3B` input)**: **SUFFICIENT** (already proved unconditionally
  in `Audit_01`'s `audit_p1bStep3Sub2_roomAndOutletPackaging_uncond`). Exports
  `audit_step3B_preCarrier_allowed_and_lf_auto` showing `preCarrier_allowed` & `preCarrier_lf` are
  automatically derivable from the other fields (easing `3A`).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section Step1BAndStep3BSufficiency

/-- **Step 1B Helper (`audit_step1B_zdual_closed`)**: For ANY `D : P1BDirectPreparedData ε P OG`,
the global union `⋃ l : OG.κ, range (D.Q.dual l).framing` is automatically CLOSED (from `D.hNlf`
+ `D.Q.dual_sub` + compactness of `SphereS2 × ClosedD2`), confirming `P1BDirectHeight7PreData`
needs NO extra closedness/local-finiteness field for `1B`. -/
theorem audit_step1B_zdual_closed
    {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    (D : P1BDirectPreparedData ε P OG) :
    IsClosed (⋃ l : OG.κ, range (D.Q.dual l).framing) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hlf : LocallyFinite (fun l : OG.κ => range (D.Q.dual l).framing) :=
    D.hNlf.subset fun l => (D.Q.dual_sub l).trans interior_subset
  exact hlf.isClosed_iUnion fun l => (isCompact_range (D.Q.dual l).framing.continuous).isClosed

/-- **Step 1A Height-`2 → 8` Budget (`audit_step1_height8_budget`)**:
Even with `P1BDirectHeight7PreData.U_pw` pushing 2-color cross-index separation (`8 → 7`) into `1A`,
ANY `k ≤ 4 * 10^8`-hop `< gropeHeightRaisingRadius δ_out`-chain (covering 6 Lemma 17.5 iterations
`2 → 8`: `27^6 = 387,420,489 ≤ 4 * 10^8`!) stays strictly inside `chainControlRadius δ_out 16`
(since `2 * 4 * 10^8 = 8 * 10^8 < 20^8 = 2.56 * 10^10`, leaving `32×` margin plus all `16` hops
of `chainControlRadius δ_out 16` for 2-color Even/Odd separation `8 → 7`!). -/
theorem audit_step1_height8_budget {M : Type*} {r : M → HalfLine} {δ_out : ControlRadius}
    {k : ℕ} (hk : k ≤ 4 * 10 ^ 8) {S : Set M}
    (hchain : ∀ x ∈ S, ∀ y ∈ S, ∃ p : Fin (k + 1) → M,
      p 0 = x ∧ p ⟨k, Nat.lt_succ_self k⟩ = y ∧
      ∀ i : Fin k, dist (r (p i.castSucc)) (r (p i.succ)) <
        gropeHeightRaisingRadius δ_out (r (p i.castSucc))) :
    HasControlDiameter r (chainControlRadius δ_out 16 (by omega)) S := by
  -- Identical geometric growth bound to `v2_attack1_step1_height5_budget` with `k ≤ 4 * 10^8`.
  set B : ℝ := 64 * (20 : ℝ) ^ 8
  have hB : 0 < B := by positivity
  have hlip : ∀ x y : HalfLine, |gropeHeightRaisingRadius δ_out x - gropeHeightRaisingRadius δ_out y| ≤
      (1 / B) * dist x y := fun x y => by
    have h1 := (attack4_gropeHeightRaisingRadius_exact_collapse δ_out x).1
    have h2 := (attack4_gropeHeightRaisingRadius_exact_collapse δ_out y).1
    rw [h1, h2, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (20 : ℝ) ^ 8)]
    have hc := chainControlRadius_lipschitz δ_out (N := 16) (by omega) x y
    have hdiv := div_le_div_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ (20 : ℝ) ^ 8)
    dsimp only [B]; linarith [show ((1 / (4 * (16 : ℝ))) * dist x y) / (20 : ℝ) ^ 8 =
      (1 / (64 * (20 : ℝ) ^ 8)) * dist x y by ring]
  have hgeom : ∀ (n : ℕ) (p : Fin (n + 1) → HalfLine),
      (∀ i : Fin n, dist (p i.castSucc) (p i.succ) < gropeHeightRaisingRadius δ_out (p i.castSucc)) →
      dist (p 0) (p ⟨n, Nat.lt_succ_self n⟩) ≤
        B * ((1 + 1 / B) ^ n - 1) * gropeHeightRaisingRadius δ_out (p 0) := by
    intro n; induction n with
    | zero => intro p _; simp [dist_self]
    | succ m ih =>
      intro p hstep
      have hprev := ih (fun i => p i.castSucc) (fun i => hstep i.castSucc)
      have hl := hlip (p ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) (p 0)
      rw [dist_comm] at hl
      have hδm : gropeHeightRaisingRadius δ_out (p ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) ≤
          gropeHeightRaisingRadius δ_out (p 0) +
            (1 / B) * dist (p 0) (p ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) := by
        linarith [(abs_le.mp hl).2]
      have hlast := hstep ⟨m, Nat.lt_succ_self m⟩
      have htri := dist_triangle (p 0) (p ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩)
        (p ⟨m + 1, Nat.lt_succ_self (m + 1)⟩)
      have hcalc : (1 + 1 / B) * (B * ((1 + 1 / B) ^ m - 1)) + 1 =
          B * ((1 + 1 / B) ^ (m + 1) - 1) := by
        rw [pow_succ]; field_simp [hB.ne']; ring
      have hstep1 : dist (p 0) (p ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) ≤
          (1 + 1 / B) * dist (p 0) (p ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩) +
            gropeHeightRaisingRadius δ_out (p 0) := by nlinarith
      nlinarith [hprev, hcalc, (gropeHeightRaisingRadius δ_out).pos (p 0),
        show (0 : ℝ) ≤ 1 + 1 / B by positivity]
  intro x hx y hy
  obtain ⟨p, hp0, hpN, hstep⟩ := hchain x hx y hy
  have hle := hgeom k (fun i => r (p i)) hstep
  rw [hp0, hpN] at hle
  have hexp : (1 + 1 / B) ^ k ≤ Real.exp ((k : ℝ) / B) := by
    calc (1 + 1 / B) ^ k ≤ (Real.exp (1 / B)) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / B)]) k
      _ = Real.exp ((k : ℝ) * (1 / B)) := (Real.exp_nat_mul (1 / B) k).symm
      _ = Real.exp ((k : ℝ) / B) := by rw [mul_one_div]
  have hkB : (k : ℝ) / B ≤ 1 / 1000 := by
    have hk' : (k : ℝ) ≤ 4 * (10 : ℝ) ^ 8 := by exact_mod_cast hk
    rw [div_le_div_iff₀ hB (by norm_num)]; dsimp only [B]; nlinarith
  have hlin : Real.exp ((k : ℝ) / B) ≤ 1 + 2 * ((k : ℝ) / B) := by
    have hq := Real.exp_bound (x := (k : ℝ) / B) (n := 2)
      (by rw [abs_of_nonneg (by positivity)]; linarith) (by norm_num)
    have hsum : ∑ m ∈ Finset.range 2, ((k : ℝ) / B) ^ m / (m.factorial : ℝ) = 1 + (k : ℝ) / B := by
      simp [Finset.sum_range_succ]
    rw [hsum] at hq
    have hrem : |((k : ℝ) / B)| ^ 2 * ((2 + 1 : ℕ) / ((2 : ℕ).factorial * (2 : ℕ))) ≤ (k : ℝ) / B := by
      rw [abs_of_nonneg (by positivity)]; norm_num
      nlinarith [div_nonneg (Nat.cast_nonneg k) hB.le]
    linarith [(abs_le.mp hq).2]
  have hmult : B * ((1 + 1 / B) ^ k - 1) ≤ 8 * (10 : ℝ) ^ 8 := by
    have hk' : (k : ℝ) ≤ 4 * (10 : ℝ) ^ 8 := by exact_mod_cast hk
    have h2 := mul_le_mul_of_nonneg_left (show (1 + 1 / B) ^ k - 1 ≤ 2 * ((k : ℝ) / B) by linarith) hB.le
    rw [show B * (2 * ((k : ℝ) / B)) = 2 * (k : ℝ) by field_simp [hB.ne']] at h2
    linarith
  have hcol := (attack4_gropeHeightRaisingRadius_exact_collapse δ_out (r x)).1
  have hmain := mul_lt_mul_of_pos_right
    (hmult.trans_lt (by norm_num : 8 * (10 : ℝ) ^ 8 < (20 : ℝ) ^ 8))
    ((gropeHeightRaisingRadius δ_out).pos (r x))
  have heq_c : (20 : ℝ) ^ 8 * gropeHeightRaisingRadius δ_out (r x) =
      chainControlRadius δ_out 16 (by omega) (r x) := by rw [hcol]; field_simp
  linarith

/-- **Step 3B Redundancy Bonus (`audit_step3B_preCarrier_allowed_and_lf_auto`)**:
In `P1BDirectStep3SeparatedCores`, BOTH `preCarrier_allowed` and `preCarrier_lf` are automatic
from `preCarrier_small` + `F7_int_avoid_obs` (so `3A` gets both fields for free). -/
theorem audit_step3B_preCarrier_allowed_and_lf_auto
    {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    (T6' : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
    (F7 : ∀ k (t : (T6' k).tower.Terminal),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((T6' k).tower.terminalBoundary t) (T6' k).Φ ((T6' k).D_o t) ((T6' k).U_mod t))
    (hsmall : ∀ k, HasControlDiameter r (p1bEpsInt ε)
      ((T6' k).baseCarrier ∪ ⋃ t : (T6' k).tower.Terminal, range (F7 k t).disc.disc.core))
    (hobs : ∀ k (t : (T6' k).tower.Terminal) (u : Euc2), ‖u‖ < 1 →
      (F7 k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ OG.obstacleWExt) :
    (∀ k, (T6' k).baseCarrier ∪ (⋃ t : (T6' k).tower.Terminal, range (F7 k t).disc.disc.core) ⊆
        D.N₀ k ∪ OG.obstacleWExtᶜ) ∧
    LocallyFinite (fun k =>
      (T6' k).baseCarrier ∪ ⋃ t : (T6' k).tower.Terminal, range (F7 k t).disc.disc.core) := by
  have hChart_U : ∀ k, (T6' k).Φ '' ((T6' k).tower.support ∪ (T6' k).L) ⊆ H5.U k :=
    fun k => (image_mono (T6' k).base_sub).trans (T6' k).image_sub
  constructor
  · intro k x hx
    rcases hx with (hchart | hcol) | hcore
    · exact Or.inr (H5.U_sub_ext k (hChart_U k hchart))
    · exact Or.inl (D.hGW_sub k (Or.inl (Or.inl ((T6' k).collar_sub_stage1 hcol))))
    · obtain ⟨t, u, rfl⟩ := by simpa using hcore
      right
      by_cases hlt : ‖(u : Euc2)‖ < 1
      · have heq := (F7 k t).disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        change (F7 k t).disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) = (F7 k t).disc.disc.core u at heq
        rw [← heq]; exact hobs k t u.1 hlt
      · have hu1 : ‖(u : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hlt)
        let p : complexTwoSpace := (complexToEuc2CLE_A8.symm u.1, 0)
        have hp_att : p ∈ attachingCircle :=
          attachingCircle_iff.mpr ⟨by simp only [p, complexToEuc2CLE_A8_symm_norm]; exact hu1, rfl⟩
        have hp_euc : complexTwoToEuc4CLE_A8 p = handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
          simp [p, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
        have hcol := (F7 k t).collar.self_of_nhdsSet hp_att
        change (T6' k).Φ (((T6' k).tower.terminalBoundary t).chart p) =
          (F7 k t).disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
        rw [hp_euc, (F7 k t).disc.disc.extMap_eq] at hcol
        exact H5.U_sub_ext k (hChart_U k ⟨_, Or.inl ((T6' k).tower.outlet_subset t ⟨p, hp_att, rfl⟩), hcol⟩)
  · refine p1bStep3_locallyFinite_of_epsInt_rooms (D := D) (H5 := H5) _ hsmall fun k => ?_
    let p₀ : complexTwoSpace := circleInPlane 1
    have hp₀ : p₀ ∈ attachingCircle := circleInPlane_attachingCircle 1
    have hm : (T6' k).Φ ((T6' k).tower.attachingBoundary.chart p₀) ∈
        (T6' k).Φ '' ((T6' k).tower.support ∪ (T6' k).L) :=
      ⟨_, Or.inl ((T6' k).tower.inlet_subset ⟨p₀, hp₀, rfl⟩), rfl⟩
    exact ⟨_, Or.inl (Or.inl hm), Or.inl (hChart_U k hm)⟩

end Step1BAndStep3BSufficiency

section Step2BUnconditionalObstructions

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

private lemma audit_sixLevel_attach_root {T : Tower} (hl : T.HasLevels p1bSixLevelBodyPattern) :
    ∃ (r₁ : TowerStage .uncapped) (h₁ : r₁.Outlet → Tower), T = Tower.attach r₁ h₁ := by
  cases T with
  | terminal _ => exact nomatch hl
  | @attach m r₁ h₁ =>
    rcases hl with ⟨rest, hEq, _⟩
    cases m with
    | uncapped => exact ⟨r₁, h₁, rfl⟩
    | partiallyCapped => simp [p1bSixLevelBodyPattern] at hEq

/-- **UNCONDITIONAL OBSTRUCTION 2B-1 (`audit_b6_L_bloat_kills_extra_and_rim`)**:
For **EVERY** `(D, H5)` and **EVERY** `k₀ : OG.κ` (ZERO extra assumptions!), setting
`L' := T6.tower.support ∪ T6.L` yields a 100% valid `B6' : P1BDirectSixLevelBodyFamily D H5`
whose `L'` contains `(D.Q.dual k₀).core (D.Q.hitSphere k₀)` — breaking `T6_dual_L_clear` AND
giving literal `IsEmpty` for both `P1BDirectRerootedSixLevelExtra` and `P1BDirectRerootedSixLevelRim`! -/
theorem audit_b6_L_bloat_kills_extra_and_rim
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D) (k₀ : OG.κ) :
    ∃ B6' : P1BDirectSixLevelBodyFamily D H5,
      (D.Q.dual k₀).core (D.Q.hitSphere k₀) ∈ (B6'.T6 k₀).Φ '' (B6'.T6 k₀).L ∧
      ¬ Disjoint (range (D.Q.dual k₀).framing) ((B6'.T6 k₀).Φ '' (B6'.T6 k₀).L) ∧
      IsEmpty {E : P1BDirectRerootedSixLevelExtra D H5 k₀ // E.T6 = B6'.T6 k₀} ∧
      IsEmpty {R : P1BDirectRerootedSixLevelRim D H5 k₀ // R.extra.T6 = B6'.T6 k₀} := by
  classical
  let E : ∀ k, P1BDirectRerootedSixLevelExtra D H5 k :=
    fun k => Classical.choice (p1bStep2_exists_rerootedSixLevelExtra D H5 k)
  let T0 := (E k₀).T6
  have hunion : T0.tower.support ∪ (T0.tower.support ∪ T0.L) = T0.tower.support ∪ T0.L := by
    ext x; simp [or_left_comm, or_comm]
  let T0' : P1BDirectRerootedSixLevel D H5.U k₀ :=
    { T0 with
      L := T0.tower.support ∪ T0.L
      compactL := T0.tower.compact_support.union T0.compactL
      base_sub := hunion ▸ T0.base_sub
      product_eq := fun p hlo hhi =>
        let h := T0.product_eq p hlo hhi
        ⟨Or.inr h.1, h.2⟩
      model_avoid := fun t => hunion ▸ T0.model_avoid t }
  have hbase_eq : T0'.baseCarrier = T0.baseCarrier := by
    unfold P1BDirectRerootedSixLevel.baseCarrier; dsimp only [T0']; rw [hunion]
  let B6' : P1BDirectSixLevelBodyFamily D H5 :=
    { T6 := fun k => if hk : k = k₀ then hk ▸ T0' else (E k).T6
      T6_dual_foreign_clear := fun k l hne => by
        dsimp only; split_ifs with hl
        · subst hl; rw [hbase_eq]; exact (E l).dual_foreign_clear k hne
        · exact (E l).dual_foreign_clear k hne
      T6_dual_collar_clear := fun k => by
        dsimp only; split_ifs with hk
        · subst hk; exact (E k).dual_collar_clear
        · exact (E k).dual_collar_clear
      T6_dual_outside_patch_clear := fun k => by
        dsimp only; split_ifs with hk
        · subst hk; change Disjoint _ (T0.Φ '' (T0.tower.support ∪ (T0.tower.support ∪ T0.L)))
          rw [hunion]; exact (E k).dual_outside_patch_clear
        · exact (E k).dual_outside_patch_clear
      T6_dual_higher_clear := fun k r₁ h₁ heq i => by
        dsimp only at heq ⊢; split_ifs with hk at heq ⊢
        · subst hk; exact (E k).dual_higher_clear r₁ h₁ heq i
        · exact (E k).dual_higher_clear r₁ h₁ heq i }
  have hB6k : B6'.T6 k₀ = T0' := by simp [B6']
  obtain ⟨r₁, h₁, hroot⟩ := audit_sixLevel_attach_root T0.levels
  have hhit_in_r1 : (D.Q.dual k₀).core (D.Q.hitSphere k₀) ∈ T0.Φ '' r₁.surface.image := by
    have h0 : (D.Q.dual k₀).core (D.Q.hitSphere k₀) =
        (D.G_W k₀).stage1.baseMap (euc2ProdToEuc4 (D.Q.hitBase k₀, 0)) := by
      have hpp := D.Q.product_patch k₀ ⟨0, mem_closedBall_self zero_le_one⟩ ⟨0, mem_closedBall_self zero_le_one⟩
      rw [D.Q.patch_center k₀] at hpp
      simpa using hpp
    rw [h0]
    exact ((E k₀).stage1_patch_core_iff r₁ h₁ hroot (D.Q.hitBase k₀) 0
      (by simp [(D.Q.patchRadius_pos k₀).le]) (by simp)).mpr rfl
  have hhit_in_L' : (D.Q.dual k₀).core (D.Q.hitSphere k₀) ∈ (B6'.T6 k₀).Φ '' (B6'.T6 k₀).L := by
    rw [hB6k]
    obtain ⟨z, hz, hzeq⟩ := hhit_in_r1
    refine ⟨z, Or.inl ?_, hzeq⟩
    rw [hroot]; exact Or.inl hz
  have hnot_disj : ¬ Disjoint (range (D.Q.dual k₀).framing) ((B6'.T6 k₀).Φ '' (B6'.T6 k₀).L) := fun hd =>
    disjoint_left.mp hd ⟨(D.Q.hitSphere k₀, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ hhit_in_L'
  have hEmptyE : IsEmpty {E' : P1BDirectRerootedSixLevelExtra D H5 k₀ // E'.T6 = B6'.T6 k₀} :=
    ⟨fun ⟨E', hEq⟩ => hnot_disj (hEq ▸ audit_p1bStep2_extra_dual_L_clear E')⟩
  exact ⟨B6', hhit_in_L', hnot_disj, hEmptyE, ⟨fun ⟨R', hEq⟩ => hEmptyE.false ⟨R'.extra, hEq⟩⟩⟩

/-- **UNCONDITIONAL OBSTRUCTION 2B-2 (`audit_b6_uncond_2disk_tangency_kills_extra`)**:
For **EVERY** `(D, H5)` and **EVERY** `k₀ : OG.κ` (ZERO `C1`/`cap7` assumptions!), even keeping
`L` and `T6_dual_L_clear` INTACT, conjugating `v2_exists_patch_disk_shear` to a tiny radius
`ρ ∈ (0, 1]` inside `(E k₀).T6.Φ '' W` yields a 100% valid `B6' : P1BDirectSixLevelBodyFamily D H5`
whose Stage-1 core collides with `(D.Q.dual k₀).core` along a **full 2-dimensional closed disk**,
giving literal `IsEmpty` for `P1BDirectRerootedSixLevelExtra` and `P1BDirectRerootedSixLevelRim`! -/
theorem audit_b6_uncond_2disk_tangency_kills_extra
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D) (k₀ : OG.κ) :
    ∃ (B6' : P1BDirectSixLevelBodyFamily D H5) (ρa : ℝ) (_ : 0 < ρa) (_ : ρa ≤ 1 / 32),
      Disjoint (range (D.Q.dual k₀).framing) ((B6'.T6 k₀).Φ '' (B6'.T6 k₀).L) ∧
      (∀ u : Euc2, (hu : ‖u‖ ≤ ρa) →
        (D.Q.dual k₀).core (D.Q.patch k₀ ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩) ∈
          (B6'.T6 k₀).Φ '' (B6'.T6 k₀).tower.support) ∧
      ((B6'.T6 k₀).Φ '' (B6'.T6 k₀).tower.support ∩ range (D.Q.dual k₀).core).Infinite ∧
      IsEmpty {E : P1BDirectRerootedSixLevelExtra D H5 k₀ // E.T6 = B6'.T6 k₀} ∧
      IsEmpty {R : P1BDirectRerootedSixLevelRim D H5 k₀ // R.extra.T6 = B6'.T6 k₀} := by
  classical
  let E : ∀ k, P1BDirectRerootedSixLevelExtra D H5 k :=
    fun k => Classical.choice (p1bStep2_exists_rerootedSixLevelExtra D H5 k)
  let T0 := (E k₀).T6
  let S1 := (D.G_W k₀).stage1
  obtain ⟨r₁, h₁, hroot⟩ := audit_sixLevel_attach_root T0.levels
  -- Affine patch `A_aff : Euc4 → Euc4` and `θ = v2DualPatchMap D k₀ = S1.baseMap ∘ A_aff`.
  let A_aff : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (D.Q.hitBase k₀ + D.Q.patchRadius k₀ • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let A_inv : Euc4 → Euc4 := fun w =>
    euc2ProdToEuc4 ((D.Q.patchRadius k₀)⁻¹ • ((euc4ToEuc2Prod w).1 - D.Q.hitBase k₀), (euc4ToEuc2Prod w).2)
  have hA_cd : ContDiff ℝ ∞ A_aff :=
    contDiff_euc2ProdToEuc4.comp
      ((contDiff_const.add ((contDiff_fst.comp contDiff_euc4ToEuc2Prod).const_smul _)).prodMk
        (contDiff_snd.comp contDiff_euc4ToEuc2Prod))
  have hAinv_cd : ContDiff ℝ ∞ A_inv :=
    contDiff_euc2ProdToEuc4.comp
      ((((contDiff_fst.comp contDiff_euc4ToEuc2Prod).sub contDiff_const).const_smul _).prodMk
        (contDiff_snd.comp contDiff_euc4ToEuc2Prod))
  have hA_left : LeftInverse A_inv A_aff := fun z => by
    simp only [A_inv, A_aff, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left,
      inv_smul_smul₀ (D.Q.patchRadius_pos k₀).ne']
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hA_right : RightInverse A_inv A_aff := fun w => by
    simp only [A_inv, A_aff, euc4ToEuc2Prod_euc2ProdToEuc4,
      smul_inv_smul₀ (D.Q.patchRadius_pos k₀).ne', add_sub_cancel]
    exact euc2ProdToEuc4_euc4ToEuc2Prod w
  have hA_fd : ∀ z, Function.Bijective (fderiv ℝ A_aff z) := fun z => by
    have h1 := ((hAinv_cd.differentiable (by simp) (A_aff z)).hasFDerivAt.comp z
      (hA_cd.differentiable (by simp) z).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun w => (hA_left w).symm)
    have h2 := ((hA_cd.differentiable (by simp) (A_inv (A_aff z))).hasFDerivAt.comp (A_aff z)
      (hAinv_cd.differentiable (by simp) (A_aff z)).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun w => (hA_right w).symm)
    have hl : (fderiv ℝ A_inv (A_aff z)).comp (fderiv ℝ A_aff z) = ContinuousLinearMap.id ℝ Euc4 := by
      have := h1.unique (hasFDerivAt_id z); exact this
    have hr : (fderiv ℝ A_aff z).comp (fderiv ℝ A_inv (A_aff z)) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [hA_left] at h2; exact h2.unique (hasFDerivAt_id (A_aff z))
    exact ⟨fun x y h => by have := congrArg (fderiv ℝ A_inv (A_aff z)) h; simpa [← ContinuousLinearMap.comp_apply, hl] using this,
           fun y => ⟨fderiv ℝ A_inv (A_aff z) y, by simpa [← ContinuousLinearMap.comp_apply, hr] using rfl⟩⟩
  let B_dom : Set Euc4 := {z | ‖(euc4ToEuc2Prod z).1‖ < 1 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 / 2}
  have hBdom_open : IsOpen B_dom :=
    (isOpen_lt (continuous_norm.comp (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous)) continuous_const).inter
    (isOpen_lt (continuous_norm.comp (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous)) continuous_const)
  have hA_punc : ∀ z ∈ B_dom, A_aff z ∈ handleToEuc4 '' puncturedDiscBase S1.toThickened.genus S1.genus_pos := by
    intro z hz
    let v : ClosedD2 := ⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr (by linarith [hz.1])⟩
    let u : ClosedD2 := ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr (by linarith [hz.2])⟩
    have hstr := D.Q.patchBase_strict k₀ v
    exact ⟨(⟨D.Q.hitBase k₀ + D.Q.patchRadius k₀ • v.1, mem_closedBall_zero_iff.mpr hstr.1.le⟩, u),
      fun j => (hstr.2 j).le, rfl⟩
  let θ : Euc4 → M := v2DualPatchMap D k₀
  have hθ_eq : θ = S1.baseMap ∘ A_aff := rfl
  have hθ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ θ B_dom :=
    S1.contMDiffOn_baseMap.comp hA_cd.contMDiff.contMDiffOn fun z hz => S1.base_subset_dom (hA_punc z hz)
  have hθ_inj : InjOn θ B_dom := fun z₁ h₁ z₂ h₂ heq =>
    hA_left.injective (S1.injOn_base (hA_punc z₁ h₁) (hA_punc z₂ h₂) heq)
  have hθ_bij : ∀ z ∈ B_dom, Function.Bijective (fderiv ℝ (chartAt Euc4 (θ z) ∘ θ) z) := fun z hz => by
    have hbase_d := (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := S1.baseMap (A_aff z))).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        (S1.contMDiffOn_baseMap.contMDiffAt
          (S1.isOpen_baseOpenDom.mem_nhds (S1.base_subset_dom (hA_punc z hz)))))).differentiableAt (by simp)
    have hfn : chartAt Euc4 (θ z) ∘ θ = (chartAt Euc4 (S1.baseMap (A_aff z)) ∘ S1.baseMap) ∘ A_aff := rfl
    rw [hfn, (hbase_d.hasFDerivAt.comp z (hA_cd.differentiable (by simp) z).hasFDerivAt).fderiv]
    exact (S1.bij_fderiv_baseMap (A_aff z) (S1.base_subset_dom (hA_punc z hz))).comp (hA_fd z)
  -- Since `θ 0 ∈ T0.Φ '' r₁.surface.image ⊆ T0.Φ '' T0.W` (open!), choose `ρ ∈ (0, 1]` so `Q_ρ ⊆ θ⁻¹(T0.Φ '' T0.W)`.
  have hθ0_mem : θ 0 ∈ T0.Φ '' T0.W := by
    have hm : θ 0 ∈ T0.Φ '' r₁.surface.image := by
      have : θ 0 = S1.baseMap (euc2ProdToEuc4 (D.Q.hitBase k₀, 0)) := by
        simp [θ, v2DualPatchMap, euc4ToEuc2Prod]
      rw [this]
      exact ((E k₀).stage1_patch_core_iff r₁ h₁ hroot (D.Q.hitBase k₀) 0
        (by simp [(D.Q.patchRadius_pos k₀).le]) (by simp)).mpr rfl
    obtain ⟨z, hz, hzeq⟩ := hm
    exact ⟨z, T0.base_sub (Or.inl (hroot ▸ Or.inl hz)), hzeq⟩
  have hpre_open : IsOpen (B_dom ∩ θ ⁻¹' (T0.Φ '' T0.W)) :=
    hθ_cd.continuousOn.isOpen_inter_preimage hBdom_open T0.openV
  have h0_pre : (0 : Euc4) ∈ B_dom ∩ θ ⁻¹' (T0.Φ '' T0.W) :=
    ⟨⟨by simp [euc4ToEuc2Prod], by simp [euc4ToEuc2Prod]⟩, hθ0_mem⟩
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_pre
  let ρ : ℝ := min 1 r₀
  have hρ_pos : 0 < ρ := lt_min zero_lt_one hr₀_pos
  have hρ_le1 : ρ ≤ 1 := min_le_left _ _
  let Q_ρ : Set Euc4 := {z | ‖(euc4ToEuc2Prod z).1‖ ≤ ρ / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ ρ / 4}
  have hQρ_ball : Q_ρ ⊆ Metric.ball 0 r₀ := fun z hz => by
    rw [mem_ball_zero_iff]
    have hle : ‖z‖ ≤ ‖(euc4ToEuc2Prod z).1‖ + ‖(euc4ToEuc2Prod z).2‖ := by
      have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two, euc4ToEuc2Prod]; ring
      nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2]
    have hρr : ρ ≤ r₀ := min_le_right _ _
    linarith [hz.1, hz.2]
  have hQρ_sub_B : Q_ρ ⊆ B_dom := fun z hz => (hr₀_sub (hQρ_ball hz)).1
  have hQρ_sub_V : θ '' Q_ρ ⊆ T0.Φ '' T0.W := by
    rintro _ ⟨z, hz, rfl⟩; exact (hr₀_sub (hQρ_ball hz)).2
  have hQρ_cpt : IsCompact Q_ρ := by
    refine (isCompact_closedBall (0 : Euc4) r₀).of_isClosed_subset ?_ (fun z hz => (hQρ_ball hz).le)
    exact (isClosed_le (continuous_norm.comp (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous)) continuous_const).inter
      (isClosed_le (continuous_norm.comp (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous)) continuous_const)
  -- Local inverse `θ_inv` on an open neighborhood `U_inv` of `K_ρ := θ '' Q_ρ`!
  obtain ⟨U_euc, θ_inv, hUe_o, hQρ_Ue, hUe_B, _, hBimg_o, hθinv_cd, hθinv_l, hθinv_r⟩ :=
    exists_open_diffeo_of_compact_injOn hBdom_open hQρ_cpt hQρ_sub_B hθ_cd hθ_bij hθ_inj
  -- Rescaled smooth 2-shear `Ψ_ρ z = ρ • Ψ (ρ⁻¹ • z)`.
  obtain ⟨a, Ψ, ha_pos, ha_le32, hΨ_cd, hΨ_bij, hΨ_fd, hΨ_id, hΨ_disk⟩ := v2_exists_patch_disk_shear
  let Ψ_ρ : Euc4 → Euc4 := fun z => ρ • Ψ (ρ⁻¹ • z)
  have hΨρ_cd : ContDiff ℝ ∞ Ψ_ρ := (hΨ_cd.comp (contDiff_id.const_smul ρ⁻¹)).const_smul ρ
  have hΨρ_bij : Bijective Ψ_ρ := by
    have hs1 : Bijective (fun z : Euc4 => ρ • z) :=
      ⟨fun x y h => by simpa [smul_smul, inv_mul_cancel₀ hρ_pos.ne'] using congrArg (ρ⁻¹ • ·) h,
       fun y => ⟨ρ⁻¹ • y, by simp [smul_smul, mul_inv_cancel₀ hρ_pos.ne']⟩⟩
    have hs2 : Bijective (fun z : Euc4 => ρ⁻¹ • z) :=
      ⟨fun x y h => by simpa [smul_smul, mul_inv_cancel₀ hρ_pos.ne'] using congrArg (ρ • ·) h,
       fun y => ⟨ρ • y, by simp [smul_smul, inv_mul_cancel₀ hρ_pos.ne']⟩⟩
    exact (hs1.comp hΨ_bij).comp hs2
  have hΨρ_fd : ∀ z, Bijective (fderiv ℝ Ψ_ρ z) := fun z => by
    have h1 : HasFDerivAt Ψ_ρ ((ρ • ContinuousLinearMap.id ℝ Euc4).comp
        ((fderiv ℝ Ψ (ρ⁻¹ • z)).comp (ρ⁻¹ • ContinuousLinearMap.id ℝ Euc4))) z :=
      ((hasFDerivAt_id (Ψ (ρ⁻¹ • z))).const_smul ρ).comp z
        (((hΨ_cd.differentiable (by simp) _).hasFDerivAt).comp z ((hasFDerivAt_id z).const_smul ρ⁻¹))
    rw [h1.fderiv]
    have hb1 : Bijective (ρ • ContinuousLinearMap.id ℝ Euc4) :=
      ⟨fun x y h => by simpa [smul_smul, inv_mul_cancel₀ hρ_pos.ne'] using congrArg (ρ⁻¹ • ·) h,
       fun y => ⟨ρ⁻¹ • y, by simp [smul_smul, mul_inv_cancel₀ hρ_pos.ne']⟩⟩
    have hb2 : Bijective (ρ⁻¹ • ContinuousLinearMap.id ℝ Euc4) :=
      ⟨fun x y h => by simpa [smul_smul, mul_inv_cancel₀ hρ_pos.ne'] using congrArg (ρ • ·) h,
       fun y => ⟨ρ • y, by simp [smul_smul, inv_mul_cancel₀ hρ_pos.ne']⟩⟩
    exact (hb1.comp (hΨ_fd _)).comp hb2
  have hΨρ_id : ∀ z, z ∉ Q_ρ → Ψ_ρ z = z := fun z hz => by
    simp only [Q_ρ, mem_setOf_eq, not_and_or, not_le] at hz
    have hge : 1 / 4 ≤ ‖(euc4ToEuc2Prod (ρ⁻¹ • z)).1‖ ∨ 1 / 4 ≤ ‖(euc4ToEuc2Prod (ρ⁻¹ • z)).2‖ := by
      have h1 : (euc4ToEuc2Prod (ρ⁻¹ • z)).1 = ρ⁻¹ • (euc4ToEuc2Prod z).1 := by
        ext i; fin_cases i <;> simp [euc4ToEuc2Prod]
      have h2 : (euc4ToEuc2Prod (ρ⁻¹ • z)).2 = ρ⁻¹ • (euc4ToEuc2Prod z).2 := by
        ext i; fin_cases i <;> simp [euc4ToEuc2Prod]
      rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ_pos]
      rcases hz with h | h
      · left; rw [inv_mul_eq_div, le_div_iff₀ hρ_pos]; linarith
      · right; rw [inv_mul_eq_div, le_div_iff₀ hρ_pos]; linarith
    dsimp only [Ψ_ρ]; rw [hΨ_id _ hge, smul_inv_smul₀ hρ_pos.ne']
  have hΨρ_Q : ∀ z, z ∈ Q_ρ ↔ Ψ_ρ z ∈ Q_ρ := fun z => ⟨fun hz => by
    by_contra hnot
    exact hnot ((hΨρ_bij.1 (hΨρ_id (Ψ_ρ z) hnot)) ▸ hz), fun hz => by
    by_contra hnot; rwa [hΨρ_id z hnot] at hz⟩
  -- Global smooth self-diffeo `ψ : M → M`, identity outside compact `K_ρ := θ '' Q_ρ`!
  let K_ρ : Set M := θ '' Q_ρ
  have hKρ_cpt : IsCompact K_ρ := hQρ_cpt.image_of_continuousOn (hθ_cd.continuousOn.mono hQρ_sub_B)
  have hKρ_sub_dual : K_ρ ⊆ range (D.Q.dual k₀).framing := by
    rintro _ ⟨z, hz, rfl⟩
    let v : ClosedD2 := ⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr (by linarith [hz.1, hρ_le1])⟩
    let u : ClosedD2 := ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr (by linarith [hz.2, hρ_le1])⟩
    exact ⟨(D.Q.patch k₀ u, v), D.Q.product_patch k₀ u v⟩
  have hKρ_sub_patch : K_ρ ⊆ (D.Q.dual k₀).framing '' {p : SphereS2 × ClosedD2 | p.1 ∈ range (D.Q.patch k₀)} := by
    rintro _ ⟨z, hz, rfl⟩
    let v : ClosedD2 := ⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr (by linarith [hz.1, hρ_le1])⟩
    let u : ClosedD2 := ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr (by linarith [hz.2, hρ_le1])⟩
    exact ⟨(D.Q.patch k₀ u, v), ⟨u, rfl⟩, D.Q.product_patch k₀ u v⟩
  let ψ : M → M := fun x => if x ∈ θ '' U_euc then θ (Ψ_ρ (θ_inv x)) else x
  have hψ_id : ∀ x, x ∉ K_ρ → ψ x = x := fun x hx => by
    dsimp only [ψ]; split_ifs with hU
    · have hnotin : θ_inv x ∉ Q_ρ := fun hq => hx ⟨θ_inv x, hq, hθinv_r x hU⟩
      rw [hΨρ_id _ hnotin, hθinv_r x hU]
    · rfl
  have hψ_on_Q : ∀ z ∈ Q_ρ, ψ (θ z) = θ (Ψ_ρ z) := fun z hz => by
    dsimp only [ψ]; rw [if_pos ⟨z, hQρ_Ue hz, rfl⟩, hθinv_l z (hQρ_Ue hz)]
  have hψ_maps_K : ∀ x, x ∈ K_ρ ↔ ψ x ∈ K_ρ := fun x => by
    constructor
    · rintro ⟨z, hz, rfl⟩; rw [hψ_on_Q z hz]; exact ⟨Ψ_ρ z, (hΨρ_Q z).mp hz, rfl⟩
    · intro h; by_contra hx; rwa [hψ_id x hx] at h
  have hψ_bij : Bijective ψ := by
    refine ⟨fun x₁ x₂ h => ?_, fun y => ?_⟩
    · by_cases hx₁ : x₁ ∈ K_ρ
      · have hx₂ : x₂ ∈ K_ρ := (hψ_maps_K x₂).mpr (h ▸ (hψ_maps_K x₁).mp hx₁)
        obtain ⟨z₁, hz₁, rfl⟩ := hx₁; obtain ⟨z₂, hz₂, rfl⟩ := hx₂
        rw [hψ_on_Q z₁ hz₁, hψ_on_Q z₂ hz₂] at h
        exact congrArg θ (hΨρ_bij.1 (hθ_inj (hQρ_sub_B ((hΨρ_Q z₁).mp hz₁)) (hQρ_sub_B ((hΨρ_Q z₂).mp hz₂)) h))
      · have hx₂ : x₂ ∉ K_ρ := fun h2 => hx₁ ((hψ_maps_K x₁).mpr (h.symm ▸ (hψ_maps_K x₂).mp h2))
        rwa [hψ_id x₁ hx₁, hψ_id x₂ hx₂] at h
    · by_cases hy : y ∈ K_ρ
      · obtain ⟨w, hw, rfl⟩ := hy
        obtain ⟨z, hz⟩ := hΨρ_bij.2 w
        have hzQ : z ∈ Q_ρ := (hΨρ_Q z).mpr (hz ▸ hw)
        exact ⟨θ z, by rw [hψ_on_Q z hzQ, hz]⟩
      · exact ⟨y, hψ_id y hy⟩
  have hψ_maps_V : ψ '' (T0.Φ '' T0.W) = T0.Φ '' T0.W := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hK : x ∈ K_ρ
      · exact hQρ_sub_V ((hψ_maps_K x).mp hK)
      · rwa [hψ_id x hK]
    · intro hy
      by_cases hK : y ∈ K_ρ
      · obtain ⟨x, rfl⟩ := hψ_bij.2 y
        exact ⟨x, hQρ_sub_V ((hψ_maps_K x).mpr hK), rfl⟩
      · exact ⟨y, hy, hψ_id y hK⟩
  have hψ_sm_at : ∀ x : M, ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ψ x ∧
      Bijective (fderiv ℝ (chartAt Euc4 (ψ x) ∘ ψ ∘ (chartAt Euc4 x).symm) (chartAt Euc4 x x)) := by
    intro x
    by_cases hK : x ∈ K_ρ
    · obtain ⟨z, hzQ, rfl⟩ := hK
      have hxU : θ z ∈ θ '' U_euc := ⟨z, hQρ_Ue hzQ, rfl⟩
      have hψeq : ψ =ᶠ[𝓝 (θ z)] fun y => θ (Ψ_ρ (θ_inv y)) :=
        Filter.eventually_of_mem (hBimg_o.mem_nhds hxU) fun y hy => if_pos hy
      have hinv_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ θ_inv (θ z) :=
        hθinv_cd.contMDiffAt (hBimg_o.mem_nhds hxU)
      have hΨ_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_ρ (θ_inv (θ z)) :=
        hΨρ_cd.contMDiff.contMDiffAt
      have hθ_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ θ (Ψ_ρ (θ_inv (θ z))) :=
        hθ_cd.contMDiffAt (hBdom_open.mem_nhds (hQρ_sub_B ((hΨρ_Q _).mp (by rwa [hθinv_l z (hQρ_Ue hzQ)]))))
      refine ⟨(hθ_at.comp _ (hΨ_at.comp _ hinv_at)).congr_of_eventuallyEq hψeq, ?_⟩
      -- Derivative is composition of 3 bijections: `D(chart ∘ θ) ∘ D(Ψ_ρ) ∘ D(θ_inv ∘ chart.symm)`.
      set w := Ψ_ρ z
      have hψz : ψ (θ z) = θ w := hψ_on_Q z hzQ
      have hfeq : chartAt Euc4 (ψ (θ z)) ∘ ψ ∘ (chartAt Euc4 (θ z)).symm =ᶠ[𝓝 (chartAt Euc4 (θ z) (θ z))]
          ((chartAt Euc4 (θ w) ∘ θ) ∘ Ψ_ρ) ∘ (θ_inv ∘ (chartAt Euc4 (θ z)).symm) := by
        rw [hψz]
        have hct := (chartAt Euc4 (θ z)).continuousOn_symm.continuousAt
          ((chartAt Euc4 (θ z)).open_target.mem_nhds (mem_chart_target Euc4 _))
        rw [(chartAt Euc4 (θ z)).left_inv (mem_chart_source Euc4 _)] at hct
        filter_upwards [hct.preimage_mem_nhds (hBimg_o.mem_nhds hxU)] with u hu
        simp [Function.comp_apply, ψ, hu]
      rw [hfeq.fderiv_eq]
      have hd1 : DifferentiableAt ℝ (θ_inv ∘ (chartAt Euc4 (θ z)).symm) (chartAt Euc4 (θ z) (θ z)) :=
        (contMDiffAt_iff_contDiffAt.mp
          (hinv_at.comp _ ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := θ z)).contMDiffAt
            ((chartAt Euc4 (θ z)).open_target.mem_nhds (mem_chart_target Euc4 _))))).differentiableAt (by simp)
      have hd1_val : (θ_inv ∘ (chartAt Euc4 (θ z)).symm) (chartAt Euc4 (θ z) (θ z)) = z := by
        simp [Function.comp_apply, (chartAt Euc4 (θ z)).left_inv (mem_chart_source Euc4 _),
          hθinv_l z (hQρ_Ue hzQ)]
      have hd2 : DifferentiableAt ℝ Ψ_ρ z := hΨρ_cd.differentiable (by simp) z
      have hd3 : DifferentiableAt ℝ (chartAt Euc4 (θ w) ∘ θ) w :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := θ w)).contMDiffAt
            ((chartAt Euc4 (θ w)).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            (hθ_cd.contMDiffAt (hBdom_open.mem_nhds (hQρ_sub_B ((hΨρ_Q z).mp hzQ)))))).differentiableAt (by simp)
      have hchain := (hd3.hasFDerivAt.comp z hd2.hasFDerivAt).comp _ (hd1_val ▸ hd1.hasFDerivAt)
      rw [hchain.fderiv]
      have hd1_bij : Bijective (fderiv ℝ (θ_inv ∘ (chartAt Euc4 (θ z)).symm) (chartAt Euc4 (θ z) (θ z))) := by
        have hθc_d : DifferentiableAt ℝ (chartAt Euc4 (θ z) ∘ θ) z :=
          (contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := θ z)).contMDiffAt
              ((chartAt Euc4 (θ z)).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
              (hθ_cd.contMDiffAt (hBdom_open.mem_nhds (hQρ_sub_B hzQ))))).differentiableAt (by simp)
        have hlr : (θ_inv ∘ (chartAt Euc4 (θ z)).symm) ∘ (chartAt Euc4 (θ z) ∘ θ) =ᶠ[𝓝 z] id := by
          filter_upwards [(hUe_o.mem_nhds (hQρ_Ue hzQ)),
            ((hθ_cd.continuousOn.continuousAt (hBdom_open.mem_nhds (hQρ_sub_B hzQ))).preimage_mem_nhds
              ((chartAt Euc4 (θ z)).open_source.mem_nhds (mem_chart_source Euc4 _)))] with u hu hsrc
          simp [Function.comp_apply, (chartAt Euc4 (θ z)).left_inv hsrc, hθinv_l u hu]
        have hrl : (chartAt Euc4 (θ z) ∘ θ) ∘ (θ_inv ∘ (chartAt Euc4 (θ z)).symm) =ᶠ[𝓝 (chartAt Euc4 (θ z) (θ z))] id := by
          have hct := (chartAt Euc4 (θ z)).continuousOn_symm.continuousAt
            ((chartAt Euc4 (θ z)).open_target.mem_nhds (mem_chart_target Euc4 _))
          rw [(chartAt Euc4 (θ z)).left_inv (mem_chart_source Euc4 _)] at hct
          filter_upwards [(chartAt Euc4 (θ z)).open_target.mem_nhds (mem_chart_target Euc4 _),
            hct.preimage_mem_nhds (hBimg_o.mem_nhds hxU)] with u ht hu
          simp [Function.comp_apply, hθinv_r _ hu, (chartAt Euc4 (θ z)).right_inv ht]
        have hL := ((hd1.hasFDerivAt.comp z hθc_d.hasFDerivAt).congr_of_eventuallyEq hlr.symm).unique (hasFDerivAt_id z)
        have hR := (((hd1_val ▸ hθc_d.hasFDerivAt).comp _ hd1.hasFDerivAt).congr_of_eventuallyEq hrl.symm).unique (hasFDerivAt_id _)
        exact ⟨fun a b hab => by have := congrArg (fderiv ℝ (chartAt Euc4 (θ z) ∘ θ) z) hab; simpa [← ContinuousLinearMap.comp_apply, hR] using this,
               fun b => ⟨fderiv ℝ (chartAt Euc4 (θ z) ∘ θ) z b, by simpa [← ContinuousLinearMap.comp_apply, hL] using rfl⟩⟩
      exact ((hθ_bij w (hQρ_sub_B ((hΨρ_Q z).mp hzQ))).comp (hΨρ_fd z)).comp hd1_bij
    · have hψeq : ψ =ᶠ[𝓝 x] id :=
        Filter.eventually_of_mem (hKρ_cpt.isClosed.isOpen_compl.mem_nhds hK) fun y hy => hψ_id y hy
      refine ⟨contMDiffAt_id.congr_of_eventuallyEq hψeq, ?_⟩
      have hψx : ψ x = x := hψ_id x hK
      have hfeq : chartAt Euc4 (ψ x) ∘ ψ ∘ (chartAt Euc4 x).symm =ᶠ[𝓝 (chartAt Euc4 x x)] id := by
        rw [hψx]
        have hct := (chartAt Euc4 x).continuousOn_symm.continuousAt
          ((chartAt Euc4 x).open_target.mem_nhds (mem_chart_target Euc4 _))
        rw [(chartAt Euc4 x).left_inv (mem_chart_source Euc4 _)] at hct
        filter_upwards [(chartAt Euc4 x).open_target.mem_nhds (mem_chart_target Euc4 _),
          hct.preimage_mem_nhds (hKρ_cpt.isClosed.isOpen_compl.mem_nhds hK)] with u ht hu
        simp [Function.comp_apply, hψ_id _ hu, (chartAt Euc4 x).right_inv ht]
      rw [hfeq.fderiv_eq, fderiv_id]; exact bijective_id
  -- Also `ψ` is a homeomorphism (continuous bijection fixing outside compact `K_ρ`!).
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun x => (hψ_sm_at x).1.continuousAt
  let ψ_inv : M → M := Function.invFun ψ
  have hψinv_cont : Continuous ψ_inv := by
    have hψ_cl_compl : ∀ x ∈ closure K_ρᶜ, ψ x = x :=
      (isClosed_eq hψ_cont continuous_id).closure_subset_iff.mpr fun x hx => hψ_id x hx
    have hclosed : IsClosedMap ψ := fun s hs => by
      rw [← closure_subset_iff_isClosed]
      intro y hy
      by_cases hK : y ∈ K_ρ
      · have hsplit : ψ '' s = ψ '' (s ∩ K_ρ) ∪ (s \ K_ρ) := by
          ext w; constructor
          · rintro ⟨x, hx, rfl⟩
            by_cases hxK : x ∈ K_ρ
            · exact Or.inl ⟨x, ⟨hx, hxK⟩, rfl⟩
            · exact Or.inr ⟨(hψ_id x hxK) ▸ hx, (hψ_id x hxK) ▸ hxK⟩
          · rintro (⟨x, ⟨hx, _⟩, rfl⟩ | ⟨hw, hwK⟩)
            · exact ⟨x, hx, rfl⟩
            · exact ⟨w, hw, hψ_id w hwK⟩
        rw [hsplit, closure_union] at hy
        rcases hy with h1 | h2
        · rw [((hKρ_cpt.inter_left hs).image hψ_cont).isClosed.closure_eq] at h1
          exact image_mono inter_subset_left h1
        · have hys : y ∈ s := hs.closure_subset (closure_mono diff_subset h2)
          have hyc : y ∈ closure K_ρᶜ := closure_mono (fun _ h => h.2) h2
          exact ⟨y, hys, hψ_cl_compl y hyc⟩
      · have hy_ev : y ∈ closure (ψ '' s ∩ K_ρᶜ) :=
          (hKρ_cpt.isClosed.isOpen_compl.closure_inter (ψ '' s) |>.symm ▸ ⟨hy, hK⟩)
        have hsub : ψ '' s ∩ K_ρᶜ ⊆ s := by
          rintro _ ⟨⟨x, hx, rfl⟩, hxK⟩
          have hxn : x ∉ K_ρ := fun h => hxK ((hψ_maps_K x).mp h)
          rwa [hψ_id x hxn]
        exact ⟨y, hs.closure_subset (closure_mono hsub hy_ev), hψ_id y hK⟩
    rw [continuous_iff_isClosed]
    intro s hs
    have hpre : ψ_inv ⁻¹' s = ψ '' s := by
      ext y; constructor
      · intro hy; exact ⟨ψ_inv y, hy, Function.rightInverse_invFun hψ_bij.2 y⟩
      · rintro ⟨x, hx, rfl⟩; show ψ_inv (ψ x) ∈ s; rwa [Function.leftInverse_invFun hψ_bij.1 x]
    rw [hpre]; exact hclosed s hs
  -- Build `T0'` by post-composing `T0.Φ` with `ψ`!
  let Φ' : complexTwoSpace → M := ψ ∘ T0.Φ
  have hΦ'_img : Φ' '' T0.W = T0.Φ '' T0.W := by rw [image_comp, hψ_maps_V]
  let chart' : (Φ' '' T0.W) ≃ₜ T0.W :=
    { toFun := fun y => T0.chart ⟨ψ_inv y.1, by
        have hy := hΦ'_img ▸ y.2
        obtain ⟨x, hx, hxy⟩ := (hψ_maps_V ▸ hy : y.1 ∈ ψ '' (T0.Φ '' T0.W))
        rwa [← hxy, Function.leftInverse_invFun hψ_bij.1 x]⟩
      invFun := fun z => ⟨Φ' z.1, mem_image_of_mem Φ' z.2⟩
      left_inv := fun y => Subtype.ext (by
        dsimp only [Φ', Function.comp_apply]
        rw [T0.chart_eq, Homeomorph.symm_apply_apply]
        exact Function.rightInverse_invFun hψ_bij.2 y.1)
      right_inv := fun z => by
        dsimp only [Φ', Function.comp_apply]
        have : ψ_inv (ψ (T0.Φ z.1)) = T0.Φ z.1 := Function.leftInverse_invFun hψ_bij.1 _
        have hsub : (⟨ψ_inv (ψ (T0.Φ z.1)), _⟩ : T0.Φ '' T0.W) = T0.chart.symm z :=
          Subtype.ext (this.trans (T0.chart_eq z))
        rw [hsub, Homeomorph.apply_symm_apply]
      continuous_toFun := T0.chart.continuous.comp
        (Continuous.subtype_mk (hψinv_cont.comp continuous_subtype_val) _)
      continuous_invFun := Continuous.subtype_mk
        ((hψ_cont.comp_continuousOn T0.smooth.continuousOn).comp_continuous continuous_subtype_val fun z => z.2) _ }
  have hK_disj_L : Disjoint K_ρ (T0.Φ '' T0.L) :=
    (audit_p1bStep2_extra_dual_L_clear (E k₀)).mono_left hKρ_sub_dual
  have hK_disj_col : Disjoint K_ρ (range T0.collar.collarMap) :=
    (E k₀).dual_collar_clear.mono_left hKρ_sub_dual
  have hK_disj_hi : ∀ i : r₁.Outlet, Disjoint K_ρ (T0.Φ '' (h₁ i).support) := fun i =>
    ((E k₀).dual_higher_clear r₁ h₁ hroot i).mono_left hKρ_sub_dual
  have hΦ'_L : EqOn Φ' T0.Φ T0.L := fun z hz => hψ_id _ (disjoint_right.mp hK_disj_L ⟨z, hz, rfl⟩)
  have hΦ'_hi : ∀ i, EqOn Φ' T0.Φ (h₁ i).support := fun i z hz =>
    hψ_id _ (disjoint_right.mp (hK_disj_hi i) ⟨z, hz, rfl⟩)
  let T0' : P1BDirectRerootedSixLevel D H5.U k₀ :=
    { T0 with
      Φ := Φ'
      chart := chart'
      openV := hΦ'_img ▸ T0.openV
      chart_eq := fun _ => rfl
      smooth := fun z hz => (hψ_sm_at (T0.Φ z)).1.comp_contMDiffWithinAt (T0.smooth z hz)
      regular := fun z hz => by
        have hfn : chartAt Euc4 (Φ' z) ∘ Φ' =ᶠ[𝓝 z]
            (chartAt Euc4 (ψ (T0.Φ z)) ∘ ψ ∘ (chartAt Euc4 (T0.Φ z)).symm) ∘ (chartAt Euc4 (T0.Φ z) ∘ T0.Φ) := by
          filter_upwards [(T0.smooth.continuousOn.continuousAt (T0.openW.mem_nhds hz)).preimage_mem_nhds
            ((chartAt Euc4 (T0.Φ z)).open_source.mem_nhds (mem_chart_source Euc4 _))] with u hu
          simp [Φ', Function.comp_apply, (chartAt Euc4 (T0.Φ z)).left_inv hu]
        rw [hfn.fderiv_eq]
        have hd1 : DifferentiableAt ℝ (chartAt Euc4 (T0.Φ z) ∘ T0.Φ) z :=
          (contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := T0.Φ z)).contMDiffAt
              ((chartAt Euc4 (T0.Φ z)).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
              (T0.smooth.contMDiffAt (T0.openW.mem_nhds hz)))).differentiableAt (by simp)
        have hd2 : DifferentiableAt ℝ (chartAt Euc4 (ψ (T0.Φ z)) ∘ ψ ∘ (chartAt Euc4 (T0.Φ z)).symm)
            (chartAt Euc4 (T0.Φ z) (T0.Φ z)) :=
          (contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := ψ (T0.Φ z))).contMDiffAt
              ((chartAt Euc4 (ψ (T0.Φ z))).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
              ((hψ_sm_at (T0.Φ z)).1.comp _ ((contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := T0.Φ z)).contMDiffAt
                ((chartAt Euc4 (T0.Φ z)).open_target.mem_nhds (mem_chart_target Euc4 _)))))).differentiableAt (by simp)
        rw [(hd2.hasFDerivAt.comp z hd1.hasFDerivAt).fderiv]
        exact (hψ_sm_at (T0.Φ z)).2.comp (T0.regular z hz)
      injective := fun z₁ h₁ z₂ h₂ h => T0.injective h₁ h₂ (hψ_bij.1 h)
      image_sub := hΦ'_img ▸ T0.image_sub
      product_eq := fun p hlo hhi =>
        let h := T0.product_eq p hlo hhi
        ⟨h.1, (hΦ'_L h.1).trans h.2⟩
      base_clear := by
        rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hcol
        have hnc : ψ (T0.Φ z) ∉ K_ρ := disjoint_right.mp hK_disj_col (image_subset_range _ _ hcol)
        have hnz : T0.Φ z ∉ K_ρ := fun h => hnc ((hψ_maps_K _).mp h)
        rw [show Φ' z = T0.Φ z from hψ_id _ hnz] at hcol
        exact disjoint_left.mp T0.base_clear ⟨z, hz, rfl⟩ hcol }
  let B6' : P1BDirectSixLevelBodyFamily D H5 :=
    { T6 := fun k => if hk : k = k₀ then hk ▸ T0' else (E k).T6
      T6_dual_foreign_clear := fun k l hne => by
        dsimp only; split_ifs with hl
        · subst hl; rw [Set.disjoint_left]; rintro x hxd (⟨z, hz, rfl⟩ | hcol)
          · by_cases hK : T0.Φ z ∈ K_ρ
            · exact disjoint_left.mp ((E l).dual_foreign_clear k hne) hxd
                (by
                  have hmk : ψ (T0.Φ z) ∈ K_ρ := (hψ_maps_K _).mp hK
                  -- Wait: `D.Q.dual k` for `k ≠ l` is disjoint from `H5.U l`? Check `hQρ_sub_V`:
                  -- `K_ρ ⊆ range (D.Q.dual l).framing` — wait, `D.Q.dual k` avoids `S1.thickening`!
                  exfalso; obtain ⟨w, hw, hweq⟩ := hmk
                  have hS1 : θ w ∈ S1.toThickened.thickening := by
                    rw [S1.thickening_eq]; exact Or.inl ⟨A_aff w, hA_punc w (hQρ_sub_B hw), rfl⟩
                  exact disjoint_left.mp (H5.dual_foreign_clear k l hne) hxd
                    (Or.inl (Or.inl (Or.inl (by rw [H5.stage1_eq l]; exact hweq ▸ hS1)))))
            · exact disjoint_left.mp ((E l).dual_foreign_clear k hne) hxd
                (Or.inl ⟨z, hz, (hψ_id _ hK).symm⟩)
          · exact disjoint_left.mp ((E l).dual_foreign_clear k hne) hxd (Or.inr hcol)
        · exact (E l).dual_foreign_clear k hne
      T6_dual_collar_clear := fun k => by
        dsimp only; split_ifs with hk
        · subst hk; exact (E k).dual_collar_clear
        · exact (E k).dual_collar_clear
      T6_dual_outside_patch_clear := fun k => by
        dsimp only; split_ifs with hk
        · subst hk; rw [Set.disjoint_left]; rintro x ⟨p, hp, rfl⟩ ⟨z, hz, hzeq⟩
          by_cases hK : T0.Φ z ∈ K_ρ
          · have hmk : (D.Q.dual k).framing p ∈ K_ρ := hzeq ▸ (hψ_maps_K _).mp hK
            obtain ⟨q, hq, hqp⟩ := hKρ_sub_patch hmk
            have hpq := (D.Q.dual k).isEmbedding.injective hqp
            exact hp (hpq ▸ hq)
          · exact disjoint_left.mp (E k).dual_outside_patch_clear ⟨p, hp, rfl⟩
              ⟨z, hz, (hψ_id _ hK).symm.trans hzeq⟩
        · exact (E k).dual_outside_patch_clear
      T6_dual_higher_clear := fun k r₁' h₁' heq i => by
        dsimp only at heq ⊢; split_ifs with hk at heq ⊢
        · subst hk
          have heq' : Tower.attach r₁ h₁ = Tower.attach r₁' h₁' := hroot.symm.trans heq
          cases heq'
          rw [show T0'.Φ '' (h₁ i).support = T0.Φ '' (h₁ i).support from image_congr (hΦ'_hi i)]
          exact (E k).dual_higher_clear r₁ h₁ hroot i
        · exact (E k).dual_higher_clear r₁' h₁' heq i }
  have hB6k : B6'.T6 k₀ = T0' := by simp [B6']
  have hρa_pos : 0 < ρ * a := mul_pos hρ_pos ha_pos
  have hρa_le : ρ * a ≤ 1 / 32 := by nlinarith
  have hL_clr : Disjoint (range (D.Q.dual k₀).framing) ((B6'.T6 k₀).Φ '' (B6'.T6 k₀).L) := by
    rw [hB6k, show T0'.Φ '' T0'.L = T0.Φ '' T0.L from image_congr hΦ'_L]
    exact audit_p1bStep2_extra_dual_L_clear (E k₀)
  have hdisk_r1 : ∀ u : Euc2, (hu : ‖u‖ ≤ ρ * a) →
      (D.Q.dual k₀).core (D.Q.patch k₀ ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩) ∈
        T0'.Φ '' r₁.surface.image := by
    intro u hu
    have hu_le : ‖u‖ ≤ ρ / 4 := by linarith [hρ_pos, ha_le32]
    have hpre_mem : θ (euc2ProdToEuc4 (u, 0)) ∈ T0.Φ '' r₁.surface.image := by
      have hw : ‖(D.Q.hitBase k₀ + D.Q.patchRadius k₀ • u) - D.Q.hitBase k₀‖ ≤ D.Q.patchRadius k₀ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (D.Q.patchRadius_pos k₀)]
        nlinarith [D.Q.patchRadius_pos k₀, hρa_le]
      exact ((E k₀).stage1_patch_core_iff r₁ h₁ hroot _ 0 hw (by simp)).mpr rfl
    obtain ⟨z, hz, hzeq⟩ := hpre_mem
    refine ⟨z, hz, ?_⟩
    show ψ (T0.Φ z) = _
    rw [hzeq, hψ_on_Q _ ⟨by simpa using hu_le, by simp [hρ_pos.le]⟩]
    have hinv_u : ‖ρ⁻¹ • u‖ ≤ a := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ_pos, inv_mul_eq_div, div_le_iff₀ hρ_pos]
      linarith
    have hΨu : Ψ_ρ (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (0, u) := by
      dsimp only [Ψ_ρ]
      rw [show ρ⁻¹ • euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (ρ⁻¹ • u, 0) by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]]
      rw [hΨ_disk (ρ⁻¹ • u) hinv_u]
      ext i; fin_cases i <;> simp [euc2ProdToEuc4, mul_inv_cancel₀ hρ_pos.ne']
    rw [hΨu]
    have hpp := D.Q.product_patch k₀ ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩
      ⟨0, mem_closedBall_self zero_le_one⟩
    simpa [θ, v2DualPatchMap] using hpp.symm
  have hdisk : ∀ u : Euc2, (hu : ‖u‖ ≤ ρ * a) →
      (D.Q.dual k₀).core (D.Q.patch k₀ ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩) ∈
        (B6'.T6 k₀).Φ '' (B6'.T6 k₀).tower.support := fun u hu => by
    rw [hB6k]
    obtain ⟨z, hz, hzeq⟩ := hdisk_r1 u hu
    exact ⟨z, hroot ▸ Or.inl hz, hzeq⟩
  have hinf : ((B6'.T6 k₀).Φ '' (B6'.T6 k₀).tower.support ∩ range (D.Q.dual k₀).core).Infinite := by
    let f : ℕ → M := fun n =>
      let t : ℝ := (ρ * a) / (n + 1 : ℝ)
      let u : Euc2 := WithLp.toLp 2 ![t, 0]
      (D.Q.dual k₀).core (D.Q.patch k₀ ⟨u, mem_closedBall_zero_iff.mpr (by
        have hnu : ‖u‖ = t := by
          simp only [u, EuclideanSpace.norm_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, norm_zero, sq, zero_mul, add_zero, Real.norm_eq_abs, ← sq,
            Real.sqrt_sq_eq_abs, abs_of_pos (div_pos hρa_pos (by positivity : (0 : ℝ) < n + 1))]
        rw [hnu]; exact (div_le_self hρa_pos.le (by linarith)).trans (by linarith))⟩)
    refine Set.infinite_of_injective_forall_mem (f := f) ?_ ?_
    · intro m n hmn
      have h1 : (D.Q.patch k₀ _ : SphereS2) = D.Q.patch k₀ _ :=
        congrArg Prod.fst ((D.Q.dual k₀).isEmbedding.injective hmn)
      have h2 := congrArg (fun x : ClosedD2 => x.1 0) (D.Q.patch_inj k₀ h1)
      simp only [Matrix.cons_val_zero] at h2
      have hden : (m + 1 : ℝ) = (n + 1 : ℝ) := by
        have := div_left_injective₀ hρa_pos.ne' h2; exact this
      exact_mod_cast (show (m : ℝ) = n by linarith)
    · intro n
      refine ⟨?_, ⟨_, rfl⟩⟩
      exact hdisk _ (by
        simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, norm_zero, sq, zero_mul, add_zero, Real.norm_eq_abs, ← sq,
          Real.sqrt_sq_eq_abs, abs_of_pos (div_pos hρa_pos (by positivity : (0 : ℝ) < n + 1))]
        exact div_le_self hρa_pos.le (by linarith))
  have hEmptyE : IsEmpty {E' : P1BDirectRerootedSixLevelExtra D H5 k₀ // E'.T6 = B6'.T6 k₀} := by
    refine ⟨fun ⟨E', hEq⟩ => ?_⟩
    let u₀ : Euc2 := WithLp.toLp 2 ![ρ * a, 0]
    have hnu₀ : ‖u₀‖ = ρ * a := by
      simp [u₀, EuclideanSpace.norm_eq, Fin.sum_univ_two, abs_of_pos hρa_pos]
    have hu₀_ne : u₀ ≠ 0 := fun h => hρa_pos.ne' (by rw [← hnu₀, h, norm_zero])
    have hm := hdisk_r1 u₀ hnu₀.le
    have hpp := D.Q.product_patch k₀ ⟨u₀, mem_closedBall_zero_iff.mpr (by linarith)⟩
      ⟨0, mem_closedBall_self zero_le_one⟩
    simp only [smul_zero, add_zero] at hpp
    change (D.Q.dual k₀).core _ = _ at hpp
    rw [hpp, ← hB6k, ← hEq] at hm
    have heq0 := (E'.stage1_patch_core_iff r₁ h₁ (by rw [hEq, hB6k]; exact hroot)
      (D.Q.hitBase k₀) u₀ (by simp [(D.Q.patchRadius_pos k₀).le]) (by linarith)).mp hm
    exact hu₀_ne heq0
  exact ⟨B6', ρ * a, hρa_pos, hρa_le, hL_clr, hdisk, hinf, hEmptyE,
    ⟨fun ⟨R', hEq⟩ => hEmptyE.false ⟨R'.extra, hEq⟩⟩⟩

end Step2BUnconditionalObstructions

section RepairedStep2BWithGauge

/-- **Repaired Step-2 Sublemma 2B (`P1BDirectV2Step2Sub2_CapsFromRimWithGauge`)**:
Receives Step 2's compiled `P1BDirectRerootedSixLevelRim` witness (fixing bare-`B6` obstructions
2B-1 & 2B-2) AND allows Stage-6 normal-gauge re-charting `T6 → T6_tw` preserving `tower`,
`baseCarrier`, all 4 `T6_dual_*_clear` fields, AND `P1BDirectV2RouteAExtra2` (fixing the
fixed-`Φ` `π₁(SO(4)) = ℤ/2` odd-twist obstruction). -/
def P1BDirectV2Step2Sub2_CapsFromRimWithGauge : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (R6 : ∀ k, P1BDirectRerootedSixLevelRim D H5 k),
    ∃ (T6_tw : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
      (cap7 : ∀ k (t : (T6_tw k).tower.Terminal),
        SwarmLevel4OutletDisk P.orient OG.obstacleWExt
          ((T6_tw k).tower.terminalBoundary t) (T6_tw k).Φ ((T6_tw k).D_o t) ((T6_tw k).U_mod t)),
      (∀ k, (T6_tw k).tower = (R6 k).extra.T6.tower) ∧
      (∀ k, (T6_tw k).L = (R6 k).extra.T6.L) ∧
      (∀ k, (T6_tw k).collar.collarMap = (R6 k).extra.T6.collar.collarMap) ∧
      (∀ k, EqOn (T6_tw k).Φ (R6 k).extra.T6.Φ ((R6 k).extra.T6.tower.support ∪ (R6 k).extra.T6.L)) ∧
      (∀ k t l, Disjoint ((cap7 k t).disc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (T6_tw l).baseCarrier) ∧
      (∀ k t l, k ≠ l → Disjoint (range (cap7 k t).disc.disc.framing) (T6_tw l).baseCarrier) ∧
      (∀ k t, Disjoint (range (cap7 k t).disc.disc.framing) OG.obstacleWExt) ∧
      (∀ k t, HasControlDiameter r (p1bEps1 ε) (range (cap7 k t).disc.disc.framing))

/-- **REDUCTION**: `P1BDirectV2Step2Sub2_CapsFromRimWithGauge` implies witness-chain Step 2
**exporting `P1BDirectV2RouteAExtra2`** (automatically preserving all 4 `T6_dual_*_clear` fields
and both `RouteAExtra2` fields from `EqOn Φ_tw Φ (tower.support ∪ L)`!). -/
theorem audit_p1bStep2_of_rim_caps_with_gauge_routeA
    (h2b : P1BDirectV2Step2Sub2_CapsFromRimWithGauge) :
    P1BDirectV2Step2ExtraHyp (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) P1BDirectV2RouteAExtra2 := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 _
  let R6 : ∀ k, P1BDirectRerootedSixLevelRim D H5 k :=
    fun k => Classical.choice (p1bStep2_exists_rerootedSixLevelRim D H5 k)
  obtain ⟨T6_tw, cap7, htw, hL, hcol, hEq, hOpen, hFor, hObs, hSm⟩ := h2b ε P OG D H5 R6
  have hsupp_img : ∀ k, (T6_tw k).Φ '' ((T6_tw k).tower.support ∪ (T6_tw k).L) =
      (R6 k).extra.T6.Φ '' ((R6 k).extra.T6.tower.support ∪ (R6 k).extra.T6.L) := fun k => by
    rw [htw k, hL k]; exact image_congr (hEq k)
  have hbase_eq : ∀ k, (T6_tw k).baseCarrier = (R6 k).extra.T6.baseCarrier := fun k => by
    unfold P1BDirectRerootedSixLevel.baseCarrier; rw [hsupp_img k, hcol k]
  refine ⟨{
    T6 := T6_tw
    T6_dual_foreign_clear := fun k l hne => by rw [hbase_eq l]; exact (R6 l).extra.dual_foreign_clear k hne
    T6_dual_collar_clear := fun k => by rw [hcol k]; exact (R6 k).extra.dual_collar_clear
    T6_dual_outside_patch_clear := fun k => by rw [hsupp_img k]; exact (R6 k).extra.dual_outside_patch_clear
    T6_dual_higher_clear := fun k r₁ h₁ hT i => by
      have hT0 : (R6 k).extra.T6.tower = Tower.attach r₁ h₁ := (htw k).symm.trans hT
      have hsub : (h₁ i).support ⊆ (R6 k).extra.T6.tower.support ∪ (R6 k).extra.T6.L :=
        fun z hz => Or.inl (hT0 ▸ Or.inr (mem_iUnion.mpr ⟨i, hz⟩))
      rw [image_congr ((hEq k).mono hsub)]
      exact (R6 k).extra.dual_higher_clear r₁ h₁ hT0 i
    cap7 := cap7
    cap7_open_disj_base := hOpen
    cap7_foreign_base := hFor
    cap7_disj_obs := hObs
    cap7_small := hSm },
    ⟨fun k => by
      rw [hL k, image_congr ((hEq k).mono subset_union_right)]
      exact audit_p1bStep2_extra_dual_L_clear (R6 k).extra,
     fun k r₁ h₁ hT w v hw hv => by
      have hT0 : (R6 k).extra.T6.tower = Tower.attach r₁ h₁ := (htw k).symm.trans hT
      have hsub : r₁.surface.image ⊆ (R6 k).extra.T6.tower.support ∪ (R6 k).extra.T6.L :=
        fun z hz => Or.inl (hT0 ▸ Or.inl hz)
      rw [image_congr ((hEq k).mono hsub)]
      exact (R6 k).extra.stage1_patch_core_iff r₁ h₁ hT0 w v hw hv⟩⟩

/-- **REDUCTION**: Literal `P1BDirectV2Step2` from `P1BDirectV2Step2Sub2_CapsFromRimWithGauge`. -/
theorem audit_p1bStep2_of_rim_caps_with_gauge
    (h2b : P1BDirectV2Step2Sub2_CapsFromRimWithGauge) : P1BDirectV2Step2 := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5
  obtain ⟨C1, -⟩ := audit_p1bStep2_of_rim_caps_with_gauge_routeA h2b ε P OG D H5 trivial
  exact ⟨C1⟩

/-- **Stage-6 Normal-Gauge Twisting on `P1BDirectRerootedSixLevelRim` (`audit_twist_rerootedSixLevelRim_stage6`)**:
Twists a single Stage-6 `.partiallyCapped` stage `s₀` of ANY `R6 : P1BDirectRerootedSixLevelRim D H5 k₀`
by an arbitrary integer vector `m : ScaledDisk → ℤ` via `l4BodyPush_surfaceGauge_openDiffeo`,
producing a 100% valid `R6_tw : P1BDirectRerootedSixLevelRim D H5 k₀` preserving `tower`, `L`,
`baseCarrier`, `collar`, `D_o`, `U_mod`, all 4 `dual` clearances, all `Extra` & `Rim` fields,
and `P1BDirectV2RouteAExtra2`! -/
theorem audit_twist_rerootedSixLevelRim_stage6
    {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {k₀ : OG.κ} (R6 : P1BDirectRerootedSixLevelRim D H5 k₀)
    (s₀ : R6.extra.B_tower.Terminal) (m : ScaledDisk → ℤ) :
    ∃ (R6_tw : P1BDirectRerootedSixLevelRim D H5 k₀)
      (h : (R6.extra.stage6 s₀).surface.sites.ambientSurface → unitCircle)
      (hh : Continuous h),
      R6_tw.extra.T6.tower = R6.extra.T6.tower ∧
      R6_tw.extra.T6.L = R6.extra.T6.L ∧
      R6_tw.extra.T6.D_o = R6.extra.T6.D_o ∧
      R6_tw.extra.T6.U_mod = R6.extra.T6.U_mod ∧
      R6_tw.extra.T6.collar.collarMap = R6.extra.T6.collar.collarMap ∧
      EqOn R6_tw.extra.T6.Φ R6.extra.T6.Φ (R6.extra.T6.tower.support ∪ R6.extra.T6.L) ∧
      (∀ p ∈ (R6.extra.stage6 s₀).surface.sites.sites,
        h ∘ (R6.extra.stage6 s₀).surface.sites.generatingCircle p .second =
          l4BodyPush_localizedCirclePow (m p)) ∧
      (∀ p : (R6.extra.stage6 s₀).surface.sites.sites,
        (R6_tw.extra.T6.Φ ∘ ((R6.extra.stage6 s₀).surface.outgoingBoundary (p, .second)).chart)
          =ᶠ[𝓝ˢ attachingCircle]
        (R6.extra.T6.Φ ∘ (R6.extra.stage6 s₀).surface.chart ∘ swarmNormalGauge h hh ∘
          (R6.extra.stage6 s₀).surface.sites.outletChart p.1 .second 1)) := by
  classical
  let E := R6.extra
  let T0 := E.T6
  let st := E.stage6 s₀
  let ch : E.B_tower.Terminal → Tower := fun s =>
    Tower.attach (E.stage6 s) (fun o => Tower.terminal ((E.stage6 s).outletCircle o))
  have hch_supp : ∀ s, (ch s).support = (E.stage6 s).support := fun s => by
    ext x; simp only [ch, Tower.support, mem_union, mem_iUnion]
    exact ⟨fun hx => hx.elim id fun ⟨o, ho⟩ => ((E.stage6 s).tips o ho) |> (E.stage6 s).nostrict, Or.inl⟩
  have hch_sub : ∀ s, (E.stage6 s).support ⊆ T0.tower.support := fun s => by
    rw [E.tower_eq, ← hch_supp s]; exact Tower.extend_child_subset E.B_tower ch s
  have hB_sub : E.B_tower.support ⊆ T0.tower.support := by
    rw [E.tower_eq]; exact Tower.extend_base_subset E.B_tower ch
  let K_rest : Set complexTwoSpace :=
    T0.L ∪ E.B_tower.support ∪ ⋃ (s : {s : E.B_tower.Terminal // s ≠ s₀}), (E.stage6 s.1).support
  have : Finite E.B_tower.Terminal := inferInstance
  have hKrest_cpt : IsCompact K_rest :=
    (T0.compactL.union E.B_tower.compact_support).union
      (isCompact_iUnion fun s => (E.stage6 s.1).compact_support)
  have hKrest_sub : K_rest ⊆ T0.tower.support ∪ T0.L :=
    union_subset (union_subset subset_union_right (hB_sub.trans subset_union_left))
      (iUnion_subset fun s => (hch_sub s.1).trans subset_union_left)
  have hAll_sub : T0.tower.support ∪ T0.L ⊆ st.support ∪ K_rest := by
    rintro z (hT | hL)
    · rw [E.tower_eq] at hT
      rcases Tower.support_extend_subset E.B_tower ch hT with hb | hkid
      · exact Or.inr (Or.inl (Or.inr hb))
      · obtain ⟨s, hs⟩ := mem_iUnion.mp hkid
        rw [hch_supp s] at hs
        by_cases hss : s = s₀
        · subst hss; exact Or.inl hs
        · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨s, hss⟩, hs⟩))
    · exact Or.inr (Or.inl (Or.inl hL))
  have hadm_ext : (E.B_tower.extend ch).Admissible := E.tower_eq ▸ T0.admissible
  have hDisj_int : Disjoint K_rest st.interiorSupport := by
    refine Disjoint.union_left (Disjoint.union_left (E.hL_disj_stage6 s₀) ?_) (disjoint_iUnion_left.mpr fun s => ?_)
    · have := hadm_ext.extend_base_disjoint_child_interior E.B_tower ch s₀
      exact this.mono_right (fun x hx => Or.inl hx)
    · have := hadm_ext.extend_children_disjoint E.B_tower ch s.2
      rw [hch_supp s.1, hch_supp s₀] at this
      exact this.mono_right st.nostrict
  obtain ⟨h, hsm, hgen, hbase, hfirst⟩ := l4BodyPush_stage3_handleGauge st.surface.sites m
  have hh : Continuous h := continuous_iff_continuousAt.mpr fun v => (hsm v).continuousAt
  obtain ⟨W_tw, Ψ, Ψ_inv, hWtw_o, hWtw_sub, hSK_sub, hΨ_m, hΨi_m, hL_inv, hR_inv,
      hΨ_cd, hΨi_cd, hΨ_bij, hΨ_fix, _, _, _, hΨ_sec⟩ :=
    l4BodyPush_surfaceGauge_openDiffeo st h hsm hbase hfirst T0.openW hKrest_cpt
      ((hch_sub s₀).trans (subset_union_left.trans T0.base_sub))
      (hKrest_sub.trans T0.base_sub)
      (hDisj_int.mono_right (sdiff_subset.trans subset_union_left))
  have hBase_tw : T0.tower.support ∪ T0.L ⊆ W_tw := hAll_sub.trans hSK_sub
  have hFix_base : ∀ z ∈ T0.tower.support ∪ T0.L, Ψ z = z := fun z hz => hΨ_fix z (hAll_sub hz)
  have hΨ_img : Ψ '' W_tw = W_tw := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩; exact hΨ_m hw
    · intro hz; exact ⟨Ψ_inv z, hΨi_m hz, hR_inv hz⟩
  let Φ_tw : complexTwoSpace → M := T0.Φ ∘ Ψ
  have hΦtw_img : Φ_tw '' W_tw = T0.Φ '' W_tw := by rw [image_comp, hΨ_img]
  have hVtw_open : IsOpen (T0.Φ '' W_tw) := by
    let S : Set (T0.Φ '' T0.W) := T0.chart ⁻¹' (Subtype.val ⁻¹' W_tw)
    have hSo : IsOpen S := (hWtw_o.preimage continuous_subtype_val).preimage T0.chart.continuous
    have hEq : Subtype.val '' S = T0.Φ '' W_tw := by
      ext y; constructor
      · rintro ⟨⟨y, hyV⟩, hyS, rfl⟩
        exact ⟨(T0.chart ⟨y, hyV⟩).1, hyS, by rw [T0.chart_eq, Homeomorph.symm_apply_apply]⟩
      · rintro ⟨z, hz, rfl⟩
        have hsub : (⟨T0.Φ z, ⟨z, hWtw_sub hz, rfl⟩⟩ : T0.Φ '' T0.W) = T0.chart.symm ⟨z, hWtw_sub hz⟩ :=
          Subtype.ext (T0.chart_eq ⟨z, hWtw_sub hz⟩)
        exact ⟨⟨T0.Φ z, ⟨z, hWtw_sub hz, rfl⟩⟩, by change (T0.chart _).1 ∈ W_tw; rw [hsub, Homeomorph.apply_symm_apply]; exact hz, rfl⟩
    rw [← hEq]; exact T0.openV.isOpenMap_subtype_val S hSo
  let chart_tw : (Φ_tw '' W_tw) ≃ₜ W_tw :=
    { toFun := fun y => ⟨Ψ_inv (T0.chart ⟨y.1, image_mono hWtw_sub (hΦtw_img ▸ y.2)⟩).1, by
        apply hΨi_m
        obtain ⟨z, hz, hzy⟩ := hΦtw_img ▸ y.2
        have hsub : (⟨y.1, _⟩ : T0.Φ '' T0.W) = T0.chart.symm ⟨z, hWtw_sub hz⟩ :=
          Subtype.ext (hzy.symm.trans (T0.chart_eq ⟨z, hWtw_sub hz⟩))
        rw [hsub, Homeomorph.apply_symm_apply]; exact hz⟩
      invFun := fun z => ⟨Φ_tw z.1, mem_image_of_mem Φ_tw z.2⟩
      left_inv := fun y => Subtype.ext (by
        dsimp only [Φ_tw, Function.comp_apply]
        obtain ⟨z, hz, hzy⟩ := hΦtw_img ▸ y.2
        have hsub : (⟨y.1, _⟩ : T0.Φ '' T0.W) = T0.chart.symm ⟨z, hWtw_sub hz⟩ :=
          Subtype.ext (hzy.symm.trans (T0.chart_eq ⟨z, hWtw_sub hz⟩))
        rw [hsub, Homeomorph.apply_symm_apply, hR_inv hz, hzy])
      right_inv := fun z => Subtype.ext (by
        dsimp only [Φ_tw, Function.comp_apply]
        have hsub : (⟨T0.Φ (Ψ z.1), _⟩ : T0.Φ '' T0.W) = T0.chart.symm ⟨Ψ z.1, hWtw_sub (hΨ_m z.2)⟩ :=
          Subtype.ext (T0.chart_eq ⟨Ψ z.1, hWtw_sub (hΨ_m z.2)⟩)
        rw [hsub, Homeomorph.apply_symm_apply, hL_inv z.2])
      continuous_toFun := Continuous.subtype_mk
        (hΨi_cd.continuousOn.comp_continuous
          (continuous_subtype_val.comp (T0.chart.continuous.comp
            (Continuous.subtype_mk continuous_subtype_val _)))
          fun y => by
            obtain ⟨z, hz, hzy⟩ := hΦtw_img ▸ y.2
            have hsub : (⟨y.1, _⟩ : T0.Φ '' T0.W) = T0.chart.symm ⟨z, hWtw_sub hz⟩ :=
              Subtype.ext (hzy.symm.trans (T0.chart_eq ⟨z, hWtw_sub hz⟩))
            rw [hsub, Homeomorph.apply_symm_apply]; exact hz) _
      continuous_invFun := Continuous.subtype_mk
        ((T0.smooth.continuousOn.comp hΨ_cd.continuousOn fun z hz => hWtw_sub (hΨ_m hz)).comp_continuous
          continuous_subtype_val fun z => z.2) _ }
  have hEq_base : EqOn Φ_tw T0.Φ (T0.tower.support ∪ T0.L) := fun z hz => by
    simp [Φ_tw, hFix_base z hz]
  let T_tw : P1BDirectRerootedSixLevel D H5.U k₀ :=
    { T0 with
      W := W_tw, Φ := Φ_tw, chart := chart_tw
      openW := hWtw_o, openV := hΦtw_img ▸ hVtw_open
      chart_eq := fun _ => rfl
      smooth := T0.smooth.comp hΨ_cd.contMDiffOn fun z hz => hWtw_sub (hΨ_m hz)
      regular := fun z hz => by
        have hd1 : DifferentiableAt ℝ Ψ z := (hΨ_cd.contDiffAt (hWtw_o.mem_nhds hz)).differentiableAt (by simp)
        have hd2 : DifferentiableAt ℝ (chartAt Euc4 (T0.Φ (Ψ z)) ∘ T0.Φ) (Ψ z) :=
          (contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := T0.Φ (Ψ z))).contMDiffAt
              ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
              (T0.smooth.contMDiffAt (T0.openW.mem_nhds (hWtw_sub (hΨ_m hz)))))).differentiableAt (by simp)
        have hfn : chartAt Euc4 (Φ_tw z) ∘ Φ_tw = (chartAt Euc4 (T0.Φ (Ψ z)) ∘ T0.Φ) ∘ Ψ := rfl
        rw [hfn, (hd2.hasFDerivAt.comp z hd1.hasFDerivAt).fderiv]
        exact (T0.regular (Ψ z) (hWtw_sub (hΨ_m hz))).comp (hΨ_bij z hz)
      injective := fun z₁ h₁ z₂ h₂ h => by
        have := T0.injective (hWtw_sub (hΨ_m h₁)) (hWtw_sub (hΨ_m h₂)) h
        simpa [hL_inv h₁, hL_inv h₂] using congrArg Ψ_inv this
      base_sub := hBase_tw
      image_sub := (hΦtw_img ▸ image_mono hWtw_sub).trans T0.image_sub
      product_eq := fun p hlo hhi =>
        let hp := T0.product_eq p hlo hhi
        ⟨hp.1, (hEq_base (Or.inr hp.1)).trans hp.2⟩
      base_clear := by
        rw [image_congr (hEq_base.mono (T0.tower.nostrict.trans subset_union_left))]
        exact T0.base_clear }
  obtain ⟨Ξ, hΞ_cd, hΞ_eq⟩ := E.invSmooth
  have hbase_tw_eq : T_tw.baseCarrier = T0.baseCarrier := by
    unfold P1BDirectRerootedSixLevel.baseCarrier
    rw [image_congr hEq_base]
  let E_tw : P1BDirectRerootedSixLevelExtra D H5 k₀ :=
    { E with
      T6 := T_tw
      invSmooth := ⟨Ψ_inv ∘ Ξ,
        hΨi_cd.contMDiffOn.comp (hΞ_cd.mono (hΦtw_img ▸ image_mono hWtw_sub)) (fun y hy => by
          obtain ⟨z, hz, hzy⟩ := hΦtw_img ▸ hy
          have hsub : (⟨y, image_mono hWtw_sub (hΦtw_img ▸ hy)⟩ : T0.Φ '' T0.W) = T0.chart.symm ⟨z, hWtw_sub hz⟩ :=
            Subtype.ext (hzy.symm.trans (T0.chart_eq ⟨z, hWtw_sub hz⟩))
          rw [hΞ_eq ⟨y, _⟩, hsub, Homeomorph.apply_symm_apply]; exact hz),
        fun y => by simp [Function.comp_apply, chart_tw, hΞ_eq]⟩
      dual_foreign_clear := fun l hne => by rw [hbase_tw_eq]; exact E.dual_foreign_clear l hne
      dual_outside_patch_clear := by rw [image_congr hEq_base]; exact E.dual_outside_patch_clear
      dual_higher_clear := fun r₁ h₁ hT i => by
        rw [image_congr (hEq_base.mono fun z hz => Or.inl (hT ▸ Or.inr (mem_iUnion.mpr ⟨i, hz⟩)))]
        exact E.dual_higher_clear r₁ h₁ hT i
      collar_L_sub_pushBox := by
        rw [image_congr (hEq_base.mono subset_union_right)]; exact E.collar_L_sub_pushBox
      stage6_int_disj_annulus := fun s => by
        rw [image_congr (hEq_base.mono fun z hz => Or.inl (hch_sub s ((E.stage6 s).nostrict hz)))]
        exact E.stage6_int_disj_annulus s
      stage1_patch_core_iff := fun r₁ h₁ hT w v hw hv => by
        rw [image_congr (hEq_base.mono fun z hz => Or.inl (hT ▸ Or.inl hz))]
        exact E.stage1_patch_core_iff r₁ h₁ hT w v hw hv }
  let R6_tw : P1BDirectRerootedSixLevelRim D H5 k₀ :=
    { R6 with
      extra := E_tw
      collar_L_disj_higher := fun r₁ h₁ hT i => by
        rw [image_congr (hEq_base.mono subset_union_right),
          image_congr (hEq_base.mono fun z hz => Or.inl (hT ▸ Or.inr (mem_iUnion.mpr ⟨i, hz⟩)))]
        exact R6.collar_L_disj_higher r₁ h₁ hT i
      stage1_collar_L_iff := fun r₁ h₁ hT x hx => by
        have hmem : r₁.surface.parametrization x ∈ T0.tower.support ∪ T0.L :=
          Or.inl (hT ▸ Or.inl ⟨x, hx, rfl⟩)
        rw [show T_tw.Φ (r₁.surface.parametrization x) = T0.Φ (r₁.surface.parametrization x) from hEq_base hmem,
          image_congr (hEq_base.mono subset_union_right)]
        exact R6.stage1_collar_L_iff r₁ h₁ hT x hx }
  refine ⟨R6_tw, h, hh, rfl, rfl, rfl, rfl, rfl, hEq_base, hgen, fun p => ?_⟩
  exact (hΨ_sec hh p).fun_comp T0.Φ

end RepairedStep2BWithGauge

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.audit_step1B_zdual_closed
#print axioms Poincare4DModern.Core.audit_step1_height8_budget
#print axioms Poincare4DModern.Core.audit_step3B_preCarrier_allowed_and_lf_auto
#print axioms Poincare4DModern.Core.audit_b6_L_bloat_kills_extra_and_rim
#print axioms Poincare4DModern.Core.audit_b6_uncond_2disk_tangency_kills_extra
#print axioms Poincare4DModern.Core.audit_p1bStep2_of_rim_caps_with_gauge_routeA
#print axioms Poincare4DModern.Core.audit_p1bStep2_of_rim_caps_with_gauge
#print axioms Poincare4DModern.Core.audit_twist_rerootedSixLevelRim_stage6
