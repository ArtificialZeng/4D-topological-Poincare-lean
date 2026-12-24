import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_GlobalShapeFreeProjection4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25BInj_01_OuterSlabAndStage0IO4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Sub25BInj Module 04B: Exact Global `b_B`-Bridge 2-Cycle Classification Against Frozen `V0Round1WitnessV3Gen`

Pinpoints the exact geometric seam between **BKKPR Ch. 16 Prop. 16.2 Fig. 16.12** and frozen
`V0Round1WitnessV3Gen.hGA/hGB_openBody_clear_bB`:
1. `sub25BInjParBBridgeAnnulus` / `sub25BInjParBBridgePos`: the explicit flat annulus inside
   `Set.range (b_B l).map` at `w = (0, -(8 * t * α))` (`t ∈ [0, 1]`) joining `∂M_B(l)` (`t = 0`)
   to `∂(S2.GB k j)` (`t = 1`).
2. `sub25BInj_parBBridgePos_disj_V2_barriers`: for `0 < α ≤ 1/16`, EVERY point of the positive-`t`
   bridge `t ∈ (0, 1]` has `‖snd‖ < ‖fst‖` strictly in `cornerChart l`, so it is **100% disjoint**
   from `swarmRound2ModelExactNeckAndSlab Qv l`, `v0ModelArchedCrescent`, and
   `Set.range (W2.M_B l).disc.core` for EVERY `V0Round1WitnessV2Gen` `W2` — pushing a B–B hit
   across `∂(S2.GB k j)` at `w₁ = -8 α` (BKKPR Fig. 16.12) clears ALL V2 exact-dual barriers and
   ONLY violates frozen V3's `hGA/hGB_openBody_clear_bB`!
3. `sub25BInj_v3_openBody_disj_closedBCycle` & `sub25BInj_v3_no_otherBranch_links_closedBCycle`:
   in frozen `V0Round1WitnessV3Gen`, every other Stage-2 branch open body `(k_x, i_x) ≠ (k_y, inr j_y)`
   is disjoint from the closed 2-cycle carrier
   `(S2.GB k_y j_y).bodyCarrier ∪ A_{l_y, α_y} ∪ Set.range (W3.toV2.M_B l_y).disc.core`, and hence
   admits NO continuous linking map vanishing only inside that 2-cycle plus fixed V3 obstacles with
   two-slit winding along its attaching core (arbitrary genus `g ≥ 1`, arbitrary global embedding).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2000000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section GlobalBBridge2Cycle

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_branch η_r1 η_body : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- Attaching-region coordinate `(u, (0, -(8 * t * α)))` of the flat `b_B`-bridge annulus
interpolating linearly from `∂M_B(l)` (`t = 0`) to `∂(S2.GB k j)` (`t = 1`). -/
def sub25BInjParBBridgeAttPt {α : ℝ} (hα : |α| ≤ 1 / 16)
    (u : BoundaryS1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : attachingRegion :=
  ⟨(boundaryS1ToD2 u,
    ⟨WithLp.toLp 2 ![(0 : ℝ), -(8 * t * α)], by
      rw [mem_closedBall_zero_iff]
      have habs : |-(8 * t * α)| ≤ 1 / 2 := by
        rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_nonneg ht.1]
        have h1 : 8 * t * |α| ≤ 8 * 1 * (1 / 16) := by nlinarith [ht.1, ht.2, abs_nonneg α]
        linarith
      have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), -(8 * t * α)] : Euc 2)‖ ^ 2 = (-(8 * t * α)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, zero_pow two_ne_zero,
          zero_add, Real.norm_eq_abs, sq_abs]
      have hle : (-(8 * t * α)) ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (-(8 * t * α))]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), -(8 * t * α)] : Euc 2)]⟩),
   u.2⟩

/-- Point on the flat `b_B`-bridge annulus in `M` at `(u, t) ∈ S¹ × [0, 1]`. -/
def sub25BInjParBBridgePt (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ)
    {α : ℝ} (hα : |α| ≤ 1 / 16) (u : BoundaryS1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : M :=
  (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)).map
    (sub25BInjParBBridgeAttPt hα u ht)

/-- Closed flat `b_B`-bridge annulus `A_{l, α} ⊆ Set.range (b_B l).map` (`t ∈ [0, 1]`). -/
def sub25BInjParBBridgeAnnulus (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ)
    {α : ℝ} (hα : |α| ≤ 1 / 16) : Set M :=
  {m : M | ∃ (u : BoundaryS1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
    m = sub25BInjParBBridgePt Qv l hα u ht}

/-- Positive-offset part `A^+_{l, α}` (`t ∈ (0, 1]`) of the flat `b_B`-bridge annulus:
strictly separated from `w₁ = 0` (`∂M_B(l)`) and containing all of `∂(S2.GB k j)` (`t = 1`). -/
def sub25BInjParBBridgePos (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ)
    {α : ℝ} (hα : |α| ≤ 1 / 16) : Set M :=
  {m : M | ∃ (u : BoundaryS1) (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1),
    m = sub25BInjParBBridgePt Qv l hα u ⟨ht.1.le, ht.2⟩}

lemma sub25BInj_parBBridge_subset_bB (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ)
    {α : ℝ} (hα : |α| ≤ 1 / 16) :
    sub25BInjParBBridgeAnnulus Qv l hα ⊆
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)).map := by
  rintro _ ⟨u, t, ht, rfl⟩
  exact ⟨sub25BInjParBBridgeAttPt hα u ht, rfl⟩

lemma sub25BInj_parBBridge_t0_eq (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ)
    {α : ℝ} (hα : |α| ≤ 1 / 16) (u : BoundaryS1) :
    sub25BInjParBBridgePt Qv l hα u (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1) =
      cdxUltra25_attachCore (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)) u := by
  unfold sub25BInjParBBridgePt cdxUltra25_attachCore sub25BInjParBBridgeAttPt
  congr 1; apply Subtype.ext; apply Prod.ext; · rfl
  · apply Subtype.ext; ext i; fin_cases i <;> simp

/-- At `t = 1`, the flat `b_B`-bridge annulus boundary coincides identically with the attaching core
`cdxUltra25_attachCore ((S1.T k).stage.toThickened.basisB j)` of the Stage-1 parallel torus! -/
theorem sub25BInj_parBBridge_t1_eq_parB_attachCore
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    {hG : (S1.T k).stage.toThickened.genus = (S1.C k).g}
    (hpar : S1.isParTorus k (j.cast hG)) (u : BoundaryS1) :
    let j' := j.cast hG
    let l := S1.parTorusLabel k j' hpar
    let hα := (S1.parTorus_bounds k j' hpar).1
    let u' : BoundaryS1 := ⟨swarmPuncDiskDiffeo2D.toEquiv u.1,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_swarmPuncDiskDiffeo2D]; exact mem_sphere_zero_iff_norm.mp u.2)⟩
    cdxUltra25_attachCore ((S1.T k).stage.toThickened.basisB j) u =
      sub25BInjParBBridgePt Qv l hα u' ⟨zero_le_one, le_rfl⟩ := by
  intro j' l hα u'
  obtain ⟨hG₀, _, _, hBasisB⟩ := S1.stage1_basis_props k
  have hcast : j'.cast hG₀.symm = j := Fin.ext rfl
  have h1 : cdxUltra25_attachCore ((S1.T k).stage.toThickened.basisB j) u =
      (S1.t k).torusMap j' (torusBasisBMap ⟨(boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩), u.2⟩) := by
    unfold cdxUltra25_attachCore
    rw [← hcast]
    exact hBasisB j' ⟨(boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩), u.2⟩
  rw [h1]
  cases hk : S1.kind k j' with
  | localFill =>
    have hpar' : S1.isParTorus k j' := hpar
    simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar'
  | parallelTorus l₀ sgn₀ α₀ ρ₀ hα₀ hρ₀0 hρ₀ _ hB_eq =>
    obtain ⟨hl, hsgn, hα_eq, hρ_eq⟩ := S1.parTorus_eq_of_kind k j' hk hpar
    subst l₀; subst sgn₀; subst α₀; subst ρ₀
    let p₀ : attachingRegion := ⟨(boundaryS1ToD2 u, ⟨0, mem_closedBall_self zero_le_one⟩), u.2⟩
    have h2 := hB_eq p₀
    rw [h2]
    have hbd := ((Qv.capSmooth l (extra05_capBIdx Qv l)).swarmParSubCap
      (S1.parTorusSgn k j' hpar) (extra05E_abs_neg_eight_le_half hα) hρ₀0 hρ₀).disc.agrees_boundary p₀
    change ((Qv.capSmooth l (extra05_capBIdx Qv l)).swarmParSubCap
      (S1.parTorusSgn k j' hpar) (extra05E_abs_neg_eight_le_half hα) hρ₀0 hρ₀).disc.framing p₀.1 = _
    rw [hbd]
    change (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)).map
      (swarmParAttachingCoord (S1.parTorusSgn k j' hpar) (extra05E_abs_neg_eight_le_half hα) hρ₀0 hρ₀ p₀) = _
    unfold sub25BInjParBBridgePt
    congr 1; apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; rfl
    · apply Subtype.ext; ext i; fin_cases i
      · simp [swarmParAttachingCoord, sub25BInjParBBridgeAttPt, p₀]
      · simp [swarmParAttachingCoord, sub25BInjParBBridgeAttPt, p₀]

/-- Model-level strict norm separation: for `0 < α ≤ 1/16` and `t ∈ (0, 1]`, every point of the
positive-`t` bridge lies inside `Metric.ball 0 2` with `‖snd‖ < ‖fst‖` strictly! -/
lemma sub25BInj_parBBridgePos_model_snd_lt_fst
    {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 16) (u : BoundaryS1) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    let hαa : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; exact hα
    let z := swarmModelMeridianB.framing (sub25BInjParBBridgeAttPt hαa u ⟨ht.1.le, ht.2⟩).1
    ‖euc4SndCLM z‖ < ‖euc4FstCLM z‖ ∧ z ∈ Metric.ball (0 : Euc4) 2 := by
  intro hαa z
  have hta_pos : 0 < t * α := mul_pos ht.1 hα0
  have hta_le : t * α ≤ 1 / 16 := by nlinarith [ht.1, ht.2]
  have hsin_pos : 0 < Real.sin (t * α) :=
    Real.sin_pos_of_pos_of_lt_pi hta_pos (by linarith [Real.two_le_pi])
  have hw1 : (sub25BInjParBBridgeAttPt hαa u ⟨ht.1.le, ht.2⟩).1.2.1 1 / 8 = -(t * α) := by
    simp [sub25BInjParBBridgeAttPt]; ring
  have hw0 : (sub25BInjParBBridgeAttPt hαa u ⟨ht.1.le, ht.2⟩).1.2.1 0 = 0 := by
    simp [sub25BInjParBBridgeAttPt]
  have hnorm_u : ‖-(u : Euc 2)‖ = 1 := by rw [norm_neg]; exact mem_sphere_zero_iff_norm.mp u.2
  have hcos_abs : |Real.cos (t * α)| ≤ 1 := Real.abs_cos_le_one _
  have hsin_abs : |Real.sin (t * α)| ≤ 1 := Real.abs_sin_le_one _
  have hr1_pos : 0 < 1 - (Real.cos (t * α) - Real.sin (t * α)) / 64 := by
    linarith [(abs_le.mp hcos_abs).2, (abs_le.mp hsin_abs).1]
  have hr2_pos : 0 < 1 - (Real.cos (t * α) + Real.sin (t * α)) / 64 := by
    linarith [(abs_le.mp hcos_abs).2, (abs_le.mp hsin_abs).2]
  have hz_eq : z = euc2ProdToEuc4
      ((1 - (Real.cos (t * α) - Real.sin (t * α)) / 64) •
          rotAngle2D (swarmShiftAngle 0) torusBaseE0,
       (1 - (Real.cos (t * α) + Real.sin (t * α)) / 64) • swarmDiskShift2D (-(u : Euc 2))) := by
    change swarmMeridianBExt (handleToEuc4 (sub25BInjParBBridgeAttPt hαa u ⟨ht.1.le, ht.2⟩).1) = _
    unfold swarmMeridianBExt
    simp only [handleToEuc4, euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, euc4ToEuc2Prod_euc2ProdToEuc4, hw0, zero_div, hw1,
      Real.cos_neg, Real.sin_neg]
    refine congrArg euc2ProdToEuc4 (Prod.ext ?_ ?_)
    · exact congrArg₂ (· • ·) (by ring) rfl
    · exact congrArg₂ (· • ·) (by ring) rfl
  have hfst : ‖euc4FstCLM z‖ = 1 - (Real.cos (t * α) - Real.sin (t * α)) / 64 := by
    rw [hz_eq]
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hr1_pos.le,
      norm_rotAngle2D, norm_torusBaseE0, mul_one]
  have hsnd : ‖euc4SndCLM z‖ = 1 - (Real.cos (t * α) + Real.sin (t * α)) / 64 := by
    rw [hz_eq]
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hr2_pos.le,
      norm_swarmDiskShift2D, hnorm_u, mul_one]
  refine ⟨by rw [hfst, hsnd]; linarith,
    swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩⟩

/-- **Exact BKKPR Fig. 16.12 vs Frozen-V3 Seam Separation Theorem**:
For `0 < α ≤ 1/16`, the positive-offset bridge `sub25BInjParBBridgePos Qv l hα` (`t ∈ (0, 1]`,
containing all of `∂(S2.GB k j)` at `w₁ = -8 α`) is **100% DISJOINT** from:
1. `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l`,
2. `(Qv.Q.cornerChart l).chart.scaledEmbed '' v0ModelArchedCrescent`, AND
3. `Set.range (W2.M_B l).disc.core` for EVERY `V0Round1WitnessV2Gen` `W2`!

Hence pushing a B–B intersection across `∂(S2.GB k j)` into `W'_k` (BKKPR Prop. 16.2 Fig. 16.12)
clears ALL V2 exact-dual barriers and ONLY violates frozen `V0Round1WitnessV3Gen.hGA/hGB_openBody_clear_bB`! -/
theorem sub25BInj_parBBridgePos_disj_V2_barriers
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (W2 : V0Round1WitnessV2Gen η_r1 η_body Qv hLift S1 S2)
    (l : Qv.Q.S.κ) {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 16) :
    let hαa : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; exact hα
    Disjoint (sub25BInjParBBridgePos Qv l hαa)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l ∪
       ((Qv.Q.cornerChart l).chart.scaledEmbed '' v0ModelArchedCrescent) ∪
       Set.range (W2.M_B l).disc.core) := by
  intro hαa
  have hInj4 := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
  have hPt_eq : ∀ (u : BoundaryS1) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      sub25BInjParBBridgePt Qv l hαa u ht =
        (Qv.Q.cornerChart l).chart.scaledEmbed
          (swarmModelMeridianB.framing (sub25BInjParBBridgeAttPt hαa u ht).1) := by
    intro u t ht
    unfold sub25BInjParBBridgePt
    rw [← (W2.M_B l).disc.agrees_boundary (sub25BInjParBBridgeAttPt hαa u ht)]
    exact W2.validMB.hCollar l _ (by
      change (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
      rw [mem_sphere_zero_iff_norm.mp u.2]; norm_num)
  rw [Set.disjoint_left]
  rintro _ ⟨u, t, ht, rfl⟩ hHit
  let p_t := sub25BInjParBBridgeAttPt hαa u ⟨ht.1.le, ht.2⟩
  set z := swarmModelMeridianB.framing p_t.1
  obtain ⟨hSndLt, hzB2⟩ := sub25BInj_parBBridgePos_model_snd_lt_fst hα0 hα u ht
  have hSndLt' : ‖euc4SndCLM z‖ < ‖euc4FstCLM z‖ := hSndLt
  have hzB4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hzB2)
  rw [hPt_eq u t ⟨ht.1.le, ht.2⟩] at hHit
  rcases hHit with ((hNeckSlab | hCres) | ⟨v, hvEq⟩)
  · rcases hNeckSlab with ⟨x_s, hx_s, hxEq⟩ | ⟨z', ⟨q, ⟨_, hq1⟩, rfl⟩, hqEq⟩
    · obtain ⟨_, hnf, hns, hr2_ge, _, hxB2⟩ := v0ModelExactNeck_fst_snd hx_s
      have hxB4 : swarmBlendNeckShifted (1 / 16) (x_s.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hxB2)
      have hEq := hInj4 hxB4 hzB4 hxEq
      have hr1_le : swarmR1 (x_s.1 2) ≤ 1 - swarmBeta (x_s.1 2) * (1 - swarmG (x_s.1 2)) := by
        by_cases hlo : (235 / 1000 : ℝ) < (x_s.1 2) ^ 2
        · rw [swarmR1_eq_63_64 (by linarith)]; exact hr2_ge
        · rw [swarmBeta_eq_zero (not_lt.mp hlo)]; linarith [(swarmR1_bounds (x_s.1 2)).2]
      rw [← hEq, hnf, hns] at hSndLt'
      linarith
    · have hqB4 : swarmModelMeridianB.framing q ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨q, rfl⟩))
      have hpq : q = p_t.1 := swarmMeridianB_handle_injective (hInj4 hqB4 hzB4 hqEq)
      have hne : -(8 * t * α) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) ht.1.ne') hα0.ne')
      have h0 : (p_t.1.2 : Euc 2) 1 = 0 := hpq ▸ hq1
      exact hne h0
  · rcases hCres with ⟨z', hz', hz'Eq⟩
    have hbd := v0ModelArchedCrescent_bounds hz'
    have hz'B4 : z' ∈ Metric.closedBall (0 : Euc4) 4 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hbd.2.2.2.2.2.1)
    have hEq := hInj4 hz'B4 hzB4 hz'Eq
    rw [← hEq] at hSndLt'
    linarith [hbd.2.1]
  · by_cases hv_lt : ‖(v : Euc 2)‖ < 1 / 2
    · exact Set.disjoint_left.mp (W2.hMB_inner_clear_capBdy l l) ⟨v, hv_lt, rfl⟩
        (Or.inr ⟨p_t, (hPt_eq u t ⟨ht.1.le, ht.2⟩).trans hvEq.symm⟩)
    · have hcol := W2.validMB.hCollar l (v, ⟨0, mem_closedBall_self zero_le_one⟩) (not_lt.mp hv_lt)
      change (W2.M_B l).disc.core v = _ at hcol
      rw [hcol] at hvEq
      have hvB4 : swarmModelMeridianB.framing (v, ⟨0, mem_closedBall_self zero_le_one⟩) ∈
          Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨_, rfl⟩))
      have hpq := swarmMeridianB_handle_injective (hInj4 hvB4 hzB4 hvEq)
      have h0 : (p_t.1.2 : Euc 2) 1 = 0 := by
        have := congrArg (fun p : StandardHandle => (p.2 : Euc 2) 1) hpq
        simpa using this.symm
      exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) ht.1.ne') hα0.ne')) h0

/-- The closed 2-cycle carrier `Z_cyc` formed by a B-branch Stage-2 body `(S2.GB k_y j_y).bodyCarrier`,
its flat `b_B`-bridge annulus `A_{l_y, α_y} ⊆ b_B(l_y)`, and the exact dual cap core `M_B(l_y).disc.core`. -/
def sub25BInjV3ClosedBCycleCarrier
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (W3 : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2)
    (k_y : Qv.Q.S.κ) (j_y : Fin (S1.T k_y).stage.toThickened.genus)
    (l_y : Qv.Q.S.κ) {α_y : ℝ} (hα_y : |α_y| ≤ 1 / 16) : Set M :=
  (S2.GB k_y j_y).bodyCarrier ∪
  sub25BInjParBBridgeAnnulus Qv l_y hα_y ∪
  Set.range (W3.toV2.M_B l_y).disc.core

/-- **Frozen-V3 Open-Body Avoidance of the Closed B-Cycle**:
For EVERY frozen `W3 : V0Round1WitnessV3Gen`, EVERY other branch `(k_x, i_x) ≠ (k_y, Sum.inr j_y)`
(A or B, arbitrary genus `g ≥ 1`) has its open Stage-2 body completely disjoint from the closed
2-cycle carrier `sub25BInjV3ClosedBCycleCarrier W3 k_y j_y l_y hα_y` AND `cdxUltra25_fixedV3BodyObstacle S1`! -/
theorem sub25BInj_v3_openBody_disj_closedBCycle
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (W3 : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2)
    (k_y : Qv.Q.S.κ) (j_y : Fin (S1.T k_y).stage.toThickened.genus)
    (l_y : Qv.Q.S.κ) {α_y : ℝ} (hα_y : |α_y| ≤ 1 / 16)
    (k_x : Qv.Q.S.κ)
    (i_x : Fin (S1.T k_x).stage.toThickened.genus ⊕ Fin (S1.T k_x).stage.toThickened.genus)
    (hne : (⟨k_x, i_x⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus) ≠
      ⟨k_y, Sum.inr j_y⟩) :
    let openBody := Sum.elim
      (fun j => (S2.GA k_x j).bodyCarrier \ Set.range ((S1.T k_x).stage.toThickened.basisA j).map)
      (fun j => (S2.GB k_x j).bodyCarrier \ Set.range ((S1.T k_x).stage.toThickened.basisB j).map) i_x
    Disjoint openBody
      (sub25BInjV3ClosedBCycleCarrier W3 k_y j_y l_y hα_y ∪ cdxUltra25_fixedV3BodyObstacle S1) := by
  intro openBody
  have hPw := S2.branchBodiesDisjoint_global hne
  have hBridgeSub : sub25BInjParBBridgeAnnulus Qv l_y hα_y ∪ Set.range (W3.toV2.M_B l_y).disc.core ⊆
      Set.range (W3.toV2.M_B l_y).disc.core ∪
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface l_y) (extra05_capBIdx Qv l_y)).map :=
    union_subset ((sub25BInj_parBBridge_subset_bB Qv l_y hα_y).trans subset_union_right)
      subset_union_left
  rcases i_x with j_x | j_x
  · have h1 : Disjoint openBody (S2.GB k_y j_y).bodyCarrier := hPw.mono_left Set.sdiff_subset
    have h2 := (cdxUltra25_v3_openBodies_clear_bridge W3 l_y k_x j_x _ hBridgeSub).1
    have h3 := (cdxUltra25_v3_openBodies_clear_fixedBundle W3 k_x j_x).1
    refine ((h1.union_right (h2.mono_right subset_union_left)).union_right
      (h2.mono_right subset_union_right)).union_right h3
  · have h1 : Disjoint openBody (S2.GB k_y j_y).bodyCarrier := hPw.mono_left Set.sdiff_subset
    have h2 := (cdxUltra25_v3_openBodies_clear_bridge W3 l_y k_x j_x _ hBridgeSub).2
    have h3 := (cdxUltra25_v3_openBodies_clear_fixedBundle W3 k_x j_x).2
    refine ((h1.union_right (h2.mono_right subset_union_left)).union_right
      (h2.mono_right subset_union_right)).union_right h3

/-- **Global Shape-Free 2-Cycle Linking Obstruction in Frozen `V0Round1WitnessV3Gen`**:
Generalizes `OutCor_03`'s local half-hyperplane linking obstruction to ARBITRARY global genus-`g`
Stage-2 surfaces `S2`: in frozen `V0Round1WitnessV3Gen`, NO branch `(k_x, i_x) ≠ (k_y, Sum.inr j_y)`
can admit ANY continuous linking map `L : M → ℂ` vanishing only inside
`sub25BInjV3ClosedBCycleCarrier W3 k_y j_y l_y hα_y ∪ cdxUltra25_fixedV3BodyObstacle S1` with
two-slit winding along its attaching core! -/
theorem sub25BInj_v3_no_otherBranch_links_closedBCycle
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch}
    (W3 : V0Round1WitnessV3Gen η_r1 η_body Qv hLift S1 S2)
    (k_y : Qv.Q.S.κ) (j_y : Fin (S1.T k_y).stage.toThickened.genus)
    (l_y : Qv.Q.S.κ) {α_y : ℝ} (hα_y : |α_y| ≤ 1 / 16)
    (k_x : Qv.Q.S.κ)
    (i_x : Fin (S1.T k_x).stage.toThickened.genus ⊕ Fin (S1.T k_x).stage.toThickened.genus)
    (hne : (⟨k_x, i_x⟩ : Σ k, Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus) ≠
      ⟨k_y, Sum.inr j_y⟩)
    {L : M → ℂ} (hL : Continuous L)
    (hZ : ∀ z : M, L z = 0 →
      z ∈ sub25BInjV3ClosedBCycleCarrier W3 k_y j_y l_y hα_y ∪ cdxUltra25_fixedV3BodyObstacle S1)
    (h : ℝ → BoundaryS1) (hh_cont : ContinuousOn h (Set.Icc 0 1)) (hh_per : h 0 = h 1)
    (hAtt : ∀ u : BoundaryS1, L (cdxUltra25_attachCore
      (Sum.elim (fun j => (S1.T k_x).stage.toThickened.basisA j)
        (fun j => (S1.T k_x).stage.toThickened.basisB j) i_x) u) ≠ 0)
    (hFirst : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 0 < (L (cdxUltra25_attachCore
      (Sum.elim (fun j => (S1.T k_x).stage.toThickened.basisA j)
        (fun j => (S1.T k_x).stage.toThickened.basisB j) i_x) (h t))).re)
    (hSecond : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, ¬ (0 ≤ (L (cdxUltra25_attachCore
      (Sum.elim (fun j => (S1.T k_x).stage.toThickened.basisA j)
        (fun j => (S1.T k_x).stage.toThickened.basisB j) i_x) (h t))).re ∧
      (L (cdxUltra25_attachCore
      (Sum.elim (fun j => (S1.T k_x).stage.toThickened.basisA j)
        (fun j => (S1.T k_x).stage.toThickened.basisB j) i_x) (h t))).im = 0))
    (h0_im : (L (cdxUltra25_attachCore
      (Sum.elim (fun j => (S1.T k_x).stage.toThickened.basisA j)
        (fun j => (S1.T k_x).stage.toThickened.basisB j) i_x) (h 0))).im < 0)
    (hHalf_im : 0 < (L (cdxUltra25_attachCore
      (Sum.elim (fun j => (S1.T k_x).stage.toThickened.basisA j)
        (fun j => (S1.T k_x).stage.toThickened.basisB j) i_x) (h (1 / 2)))).im) :
    False := by
  have hDisj := sub25BInj_v3_openBody_disj_closedBCycle W3 k_y j_y l_y hα_y k_x i_x hne
  rcases i_x with j_x | j_x
  · obtain ⟨z, hz, hzZ⟩ := cdxUltra25_surface_must_hit_openObstacle (S2.GA k_x j_x).stage hL
      (sub25BInjV3ClosedBCycleCarrier W3 k_y j_y l_y hα_y ∪ cdxUltra25_fixedV3BodyObstacle S1)
      hZ hAtt h hh_cont hh_per hFirst hSecond h0_im hHalf_im
    have hzBody : z ∈ (S2.GA k_x j_x).bodyCarrier :=
      ((S2.GA k_x j_x).stage.toThickened.coreSurface_subset.trans
        (subset_union_of_subset_left subset_union_left _)) hz.1
    exact Set.disjoint_left.mp hDisj ⟨hzBody, hz.2⟩ hzZ
  · obtain ⟨z, hz, hzZ⟩ := cdxUltra25_surface_must_hit_openObstacle (S2.GB k_x j_x).stage hL
      (sub25BInjV3ClosedBCycleCarrier W3 k_y j_y l_y hα_y ∪ cdxUltra25_fixedV3BodyObstacle S1)
      hZ hAtt h hh_cont hh_per hFirst hSecond h0_im hHalf_im
    have hzBody : z ∈ (S2.GB k_x j_x).bodyCarrier :=
      ((S2.GB k_x j_x).stage.toThickened.coreSurface_subset.trans
        (subset_union_of_subset_left subset_union_left _)) hz.1
    exact Set.disjoint_left.mp hDisj ⟨hzBody, hz.2⟩ hzZ

end GlobalBBridge2Cycle

#print axioms sub25BInj_parBBridge_t1_eq_parB_attachCore
#print axioms sub25BInj_parBBridgePos_disj_V2_barriers
#print axioms sub25BInj_v3_openBody_disj_closedBCycle
#print axioms sub25BInj_v3_no_otherBranch_links_closedBCycle

end Poincare4DModern.Core
