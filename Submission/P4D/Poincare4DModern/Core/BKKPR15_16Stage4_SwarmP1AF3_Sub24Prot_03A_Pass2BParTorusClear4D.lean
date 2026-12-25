/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_02C2_MonotoneStage1Handoff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_06C2_NarrowShellPass2A_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Sub2.4 Pass 2B: Clearing `.parallelTorus` Stage-1 Necks (`< 7/20 * R → < 2/5 * R`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_03A_Pass2BParTorusClear4D`)

Consumes the output `f₂` of Pass 2A (`Sub24_06C2.sub24_pass2A_rawFamily_narrowShell`, avoiding
`s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv (1 / 256)) ∪ s24cLocalFillUnion S1 ∪
⋃ l, S1.B.swarmRetainedBase S1.ρ l` inside `< (7 / 20) * R`), together with the two-shell halfway
neck certificate `Sub24ProtStage1HalfwayNeck Qv hLift S1` (`Sub24Prot_02C2`), and clears ALL
`.parallelTorus` Stage-1 tori `(S1.t k).torusMap j '' modelPuncturedTorus4D` inside `< (2 / 5) * R`
while preserving `s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv (1 / 512)) ∪ s24cLocalFillUnion S1 ∪
⋃ l, S1.B.swarmRetainedBase S1.ρ l`.

Key geometric mechanism:
1. By `hSplit` + `sub24_lifted_parTorus_subset_narrowClosedShellUnionC (1 / 256)` +
   `hHalfway.secondHalf_in_256`, every `.parallelTorus` torus's outer half (`‖q‖ ≥ 9 / 32` or
   outside `torusChordOpenDom`) lies inside `sub24NarrowClosedShellUnionC Qv (1 / 256)`, which
   `f₂` ALREADY avoids!
2. The inner boundary ring `{‖q‖ = 1 / 4}` lies on `S1.B.swarmRetainedBase S1.ρ k`, which `f₂`
   ALSO already avoids!
3. Therefore every remaining contact of `f₂` with `(S1.t k).torusMap j '' modelPuncturedTorus4D`
   lies strictly inside the `K_nar_in = 1/512`-clear open annular neck `{1/4 < ‖q‖ < 9/32} × D²`,
   cleared via `s32c_resmooth_transv_on_lens` + `s32c_single_chart_pushdown_with_u_guard` using
   a single meridian cap built by `S24C_04A2.s24c_stage1_torus_meridian_cap_of_baseCap` +
   `Sub24_06C2.sub24_stage1_base_meridian_cap_avoid_disc` slid across the annulus!
4. Outputs literal `S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B
   (sub24NarrowClosedShellUnionC Qv (1 / 512))` and `Nonempty (Extra05Round1SeparatedCapsV2 ...)`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Pure Euclidean Annulus Path & Shell Budget (`< 7/20 * R → < 2/5 * R`) -/

section AnnulusPathAndBudget

private def sub24Prot_e0 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
private def sub24Prot_e1 : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), 1]

private lemma sub24Prot_norm_e0 : ‖sub24Prot_e0‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [sub24Prot_e0]

private lemma sub24Prot_norm_e1 : ‖sub24Prot_e1‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [sub24Prot_e1]

/-- Normalized chord path on `S¹ ⊆ Euc 2` between any two unit vectors whose chord avoids `0`. -/
private lemma sub24Prot_s1_chord_path {a b : Euc 2} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hne0 : ∀ t : unitInterval, (1 - (t : ℝ)) • a + (t : ℝ) • b ≠ 0) :
    ∃ γ : C(unitInterval, Euc 2),
      γ 0 = a ∧ γ 1 = b ∧ ∀ t : unitInterval, ‖γ t‖ = 1 := by
  let ch : unitInterval → Euc 2 := fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b
  have hch_cont : Continuous ch :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  let γ : C(unitInterval, Euc 2) :=
    ⟨fun t => ‖ch t‖⁻¹ • ch t,
      (hch_cont.norm.inv₀ fun t => norm_ne_zero_iff.mpr (hne0 t)).smul hch_cont⟩
  refine ⟨γ, ?_, ?_, fun t => ?_⟩
  · change ‖ch 0‖⁻¹ • ch 0 = a
    have h0 : ch 0 = a := by simp [ch]
    rw [h0, ha]; simp
  · change ‖ch 1‖⁻¹ • ch 1 = b
    have h1 : ch 1 = b := by simp [ch]
    rw [h1, hb]; simp
  · change ‖‖ch t‖⁻¹ • ch t‖ = 1
    have hpos : 0 < ‖ch t‖ := norm_pos_iff.mpr (hne0 t)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

/-- Continuous path on `S¹ ⊆ Euc 2` from any unit vector `u` to `e₀ = (1, 0)`. -/
private lemma sub24Prot_s1_path_to_e0 {u : Euc 2} (hu : ‖u‖ = 1) :
    ∃ γ : C(unitInterval, Euc 2),
      γ 0 = u ∧ γ 1 = sub24Prot_e0 ∧ ∀ t : unitInterval, ‖γ t‖ = 1 := by
  by_cases hu0 : 0 ≤ u 0
  · refine sub24Prot_s1_chord_path hu sub24Prot_norm_e0 fun t h0 => ?_
    by_cases ht0 : (t : ℝ) = 0
    · have h1 : (1 - (t : ℝ)) • u + (t : ℝ) • sub24Prot_e0 = u := by rw [ht0]; simp
      rw [h1] at h0; exact (norm_ne_zero_iff.mp (by rw [hu]; norm_num)) h0
    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      have hc := congrArg (fun v : Euc 2 => v 0) h0
      simp [sub24Prot_e0] at hc
      have hnn : 0 ≤ (1 - (t : ℝ)) * u 0 := mul_nonneg (by linarith [t.2.2]) hu0
      linarith
  · push Not at hu0
    obtain ⟨γ₁, hγ₁0, hγ₁1, hγ₁n⟩ := sub24Prot_s1_chord_path hu sub24Prot_norm_e1 fun t h0 => by
      by_cases ht1 : (t : ℝ) = 1
      · have h1 : (1 - (t : ℝ)) • u + (t : ℝ) • sub24Prot_e1 = sub24Prot_e1 := by rw [ht1]; simp
        rw [h1] at h0; exact (norm_ne_zero_iff.mp (by rw [sub24Prot_norm_e1]; norm_num)) h0
      · have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
        have hc := congrArg (fun v : Euc 2 => v 0) h0
        simp [sub24Prot_e1] at hc
        rcases hc with h | h <;> linarith
    obtain ⟨γ₂, hγ₂0, hγ₂1, hγ₂n⟩ := sub24Prot_s1_chord_path sub24Prot_norm_e1 sub24Prot_norm_e0
        fun t h0 => by
      have hc0 := congrArg (fun v : Euc 2 => v 0) h0
      have hc1 := congrArg (fun v : Euc 2 => v 1) h0
      simp [sub24Prot_e0, sub24Prot_e1] at hc0 hc1
      rw [hc0] at hc1; norm_num at hc1
    obtain ⟨γ, hγ0, hγ1, hγr⟩ := sub24_path_concat (hγ₁1.trans hγ₂0.symm)
    refine ⟨γ, hγ0.trans hγ₁0, hγ1.trans hγ₂1, fun t => ?_⟩
    rcases hγr t with ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [← hs]; exact hγ₁n s
    · rw [← hs]; exact hγ₂n s

/-- Continuous path inside a closed annulus `{r_lo ≤ ‖q‖ ≤ r_hi}` from any `x` in the annulus
to `r_mid • e₀` (`r_lo ≤ r_mid ≤ r_hi`). -/
private lemma sub24Prot_annulus_path_to_center {r_lo r_mid r_hi : ℝ}
    (hrlo : 0 < r_lo) (h1 : r_lo ≤ r_mid) (h2 : r_mid ≤ r_hi)
    {x : Euc 2} (hx1 : r_lo ≤ ‖x‖) (hx2 : ‖x‖ ≤ r_hi) :
    ∃ α : C(unitInterval, Euc 2),
      α 0 = x ∧ α 1 = r_mid • sub24Prot_e0 ∧
      ∀ t : unitInterval, r_lo ≤ ‖α t‖ ∧ ‖α t‖ ≤ r_hi := by
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le hrlo hx1
  let u : Euc 2 := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne']
  obtain ⟨γ_s, hγ0, hγ1, hγn⟩ := sub24Prot_s1_path_to_e0 hu
  let α₁ : C(unitInterval, Euc 2) :=
    ⟨fun t => ‖x‖ • γ_s t, γ_s.continuous.const_smul ‖x‖⟩
  have hα₁0 : α₁ 0 = x := by
    change ‖x‖ • γ_s 0 = x
    rw [hγ0]; dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
  have hα₁1 : α₁ 1 = ‖x‖ • sub24Prot_e0 := by
    change ‖x‖ • γ_s 1 = _; rw [hγ1]
  let rad : unitInterval → ℝ := fun t => (1 - (t : ℝ)) * ‖x‖ + (t : ℝ) * r_mid
  let α₂ : C(unitInterval, Euc 2) :=
    ⟨fun t => rad t • sub24Prot_e0,
      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)).smul continuous_const⟩
  have hα₂0 : α₂ 0 = ‖x‖ • sub24Prot_e0 := by
    change rad 0 • sub24Prot_e0 = _; simp [rad]
  have hα₂1 : α₂ 1 = r_mid • sub24Prot_e0 := by
    change rad 1 • sub24Prot_e0 = _; simp [rad]
  obtain ⟨α, hα0, hα1, hαr⟩ := sub24_path_concat (hα₁1.trans hα₂0.symm)
  refine ⟨α, hα0.trans hα₁0, hα1.trans hα₂1, fun t => ?_⟩
  rcases hαr t with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]
    change r_lo ≤ ‖‖x‖ • γ_s s‖ ∧ ‖‖x‖ • γ_s s‖ ≤ r_hi
    rw [norm_smul, Real.norm_of_nonneg hxpos.le, hγn s, mul_one]
    exact ⟨hx1, hx2⟩
  · rw [← hs]
    change r_lo ≤ ‖rad s • sub24Prot_e0‖ ∧ ‖rad s • sub24Prot_e0‖ ≤ r_hi
    have hrad_lo : r_lo ≤ rad s := by dsimp only [rad]; nlinarith [s.2.1, s.2.2]
    have hrad_hi : rad s ≤ r_hi := by dsimp only [rad]; nlinarith [s.2.1, s.2.2]
    rw [norm_smul, Real.norm_of_nonneg (lt_of_lt_of_le hrlo hrad_lo).le, sub24Prot_norm_e0, mul_one]
    exact ⟨hrad_lo, hrad_hi⟩

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Tight `< (7 / 20) * R → < (2 / 5) * R` shell containment for `S1.T k` and `sph k`. -/
lemma sub24Prot_pass2B_shell_35_to_40
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (k : Qv.Q.S.κ) {p₀ y₁ : M}
    (hy₁ : y₁ ∈ (S1.T k).stage.toThickened.thickening)
    (hy₁_sh : dist (r p₀) (r y₁) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    (S1.T k).stage.toThickened.thickening ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} ∧
    Set.range (sph k).sphere.core ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)} := by
  set R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  have hRet_sub : S1.B.swarmRetainedBase S1.ρ k ⊆ (S1.T k).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq k]; exact Set.subset_union_left
  have hS1_sm : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (S1.T k).stage.toThickened.thickening :=
    hasControlDiameter_mono_radius
      (fun t => (stage4CapSepRadius_le_target_A3 _ t).trans (stage4TargetRadius_lt_etaFill_A3 _ t).le)
      (S1.stage1_small_capSep k)
  have hSph_sm : HasControlDiameter r (chainControlRadius (extra05_r1PreSlabRadius η_fill) 2 (by omega))
      (Set.range (sph k).sphere.core) :=
    (sph k).small.mono (sph k).sphere.range_core_subset
  have hR_le (x : M) (hx : dist (r p₀) (r x) < (37 / 100 : ℝ) * R) :
      extra05_r1SlabClearRadius η_fill (r x) ≤ (4 / 3 : ℝ) * R := by
    have hlip := s24c_r1SlabClear_lipschitz η_fill (r p₀) (r x)
    have h1 := (abs_le.mp hlip).1
    have h2 := (abs_le.mp hlip).2
    linarith only [h1, h2, hx, hR]
  have hT_37 : ∀ y ∈ (S1.T k).stage.toThickened.thickening, dist (r p₀) (r y) < (37 / 100 : ℝ) * R :=
    fun y hy => by
      have hη₁ := hR_le y₁ (hy₁_sh.trans (by linarith only [hR]))
      have hd : dist (r y₁) (r y) < extra05_r1SlabClearRadius η_fill (r y₁) / 144 := by
        have h := (hS1_sm y₁ hy₁ y hy).trans_le (sub24_twoRoundEta_le_preSlab2 η_fill (r y₁))
        rwa [s24c_r1PreSlab2_eq_div] at h
      have htri := dist_triangle (r p₀) (r y₁) (r y)
      linarith only [htri, hy₁_sh, hd, hη₁, hR]
  refine ⟨fun y hy => (hT_37 y hy).trans (by linarith only [hR]), fun y hy => ?_⟩
  have hHit_T : (sph k).sphere.core swarmContractionHitPole ∈ (S1.T k).stage.toThickened.thickening :=
    hRet_sub (sph k).hit_in_base
  have hHit_37 : dist (r p₀) (r ((sph k).sphere.core swarmContractionHitPole)) < (37 / 100 : ℝ) * R :=
    hT_37 _ hHit_T
  have hηh := hR_le _ hHit_37
  have hd : dist (r ((sph k).sphere.core swarmContractionHitPole)) (r y) <
      extra05_r1SlabClearRadius η_fill (r ((sph k).sphere.core swarmContractionHitPole)) / 96 := by
    have h := hSph_sm _ (Set.mem_range_self swarmContractionHitPole) y hy
    rwa [s24c_r1SphRadius_eq_div] at h
  have htri := dist_triangle (r p₀) (r ((sph k).sphere.core swarmContractionHitPole)) (r y)
  change dist (r p₀) (r y) < (2 / 5 : ℝ) * R
  linarith only [htri, hHit_37, hd, hηh, hR]

end AnnulusPathAndBudget

/-! ## Section 2: Chord-Chart Geometry & Single-`.parallelTorus` Step (`< 2/5 * R`) -/

section Pass2BSingleParTorus

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma sub24Prot_p2b_norm_euc2Prod_le (a b : Euc 2) :
    ‖euc2ProdToEuc4 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
  have hsq : ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc2ProdToEuc4]; ring
  nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (a, b)), norm_nonneg a, norm_nonneg b]

private lemma sub24Prot_p2b_euc2Prod_sub (a₁ b₁ a₂ b₂ : Euc 2) :
    euc2ProdToEuc4 (a₁, b₁) - euc2ProdToEuc4 (a₂, b₂) = euc2ProdToEuc4 (a₁ - a₂, b₁ - b₂) := by
  ext i; fin_cases i <;> rfl

private lemma sub24Prot_p2b_radial_proj_unit_dist (v : Euc 2) (r_max : ℝ) (hr : 0 ≤ r_max)
    (hv : ‖v‖ ≤ 1 + r_max) :
    ∃ v' : Euc 2, ‖v'‖ ≤ 1 ∧ dist v v' ≤ r_max := by
  by_cases h1 : ‖v‖ ≤ 1
  · exact ⟨v, h1, by simpa using hr⟩
  · push Not at h1
    have hpos : 0 < ‖v‖ := by linarith only [h1]
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    · rw [dist_eq_norm, show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
        Real.norm_of_nonneg (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h1.le),
        sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
      linarith only [hv]

private lemma sub24Prot_torusChordMap_mem_modelPunc {q v : Euc 2}
    (hq_lo : 1 / 4 ≤ ‖q‖) (hq_hi : ‖q‖ < 1) (hv : ‖v‖ ≤ 1) :
    torusChordMap (euc2ProdToEuc4 (q, v)) ∈ modelPuncturedTorus4D := by
  have hq0 : |q 0| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 0).trans (by linarith only [hq_hi])
  have hq1 : |q 1| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q 1).trans (by linarith only [hq_hi])
  have hθ : ‖chordS1 (q 0)‖ = 1 := norm_chordS1 hq0
  have hφ : ‖chordS1 (q 1)‖ = 1 := norm_chordS1 hq1
  let θ : BoundaryS1 := ⟨chordS1 (q 0), mem_sphere_zero_iff_norm.mpr hθ⟩
  let φ : BoundaryS1 := ⟨chordS1 (q 1), mem_sphere_zero_iff_norm.mpr hφ⟩
  let v' : ClosedD2 := ⟨v, mem_closedBall_zero_iff.mpr hv⟩
  refine ⟨((θ, φ), v'), ⟨?_, Set.mem_univ _⟩, ?_⟩
  · change (1 / 16 : ℝ) ≤ ‖chordS1 (q 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (q 1) - torusBaseE0‖ ^ 2
    rw [norm_sq_chordS1_sub_e0 hq0, norm_sq_chordS1_sub_e0 hq1]
    have hsq : q 0 ^ 2 + q 1 ^ 2 = ‖q‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hsq]; nlinarith only [hq_lo]
  · change torusThickMap (chordS1 (q 0)) (chordS1 (q 1)) v = torusChordMap (euc2ProdToEuc4 (q, v))
    unfold torusChordMap; rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma sub24Prot_p2b_modelPunc_chord_bounds {z : Euc4} (hz : z ∈ modelPuncturedTorus4D)
    (hcd : z ∈ torusChordOpenDom) :
    1 / 4 ≤ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ ∧
    ‖(euc4ToEuc2Prod (torusChordInv z)).2‖ ≤ 1 := by
  rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hp, _⟩, rfl⟩
  have hv : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
  have hv0 : |v.1 0| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans hv).trans_lt (by norm_num)
  have hv1 : |v.1 1| < 2 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans hv).trans_lt (by norm_num)
  obtain ⟨k1, k2, k3, _⟩ := torusThickInv_leftInverse_open
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1
  have hsq := torusChordInv_fst_norm_sq hcd; rw [k1, k2] at hsq
  have hp' : (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2 := hp
  have hve : (euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).2 = v.1 := by
    unfold torusChordInv; rw [euc4ToEuc2Prod_euc2ProdToEuc4, k3]
  exact ⟨by nlinarith only [hsq, hp', norm_nonneg (euc4ToEuc2Prod (torusChordInv (torusThickMap θ.1 φ.1 v.1))).1],
    by rwa [hve]⟩

/-- Closed compact outer piece of a `.parallelTorus` Stage-1 torus (`¬ (z ∈ torusChordOpenDom ∧ ‖q‖ < 9 / 32)`). -/
def sub24ProtParTorusSecondPiece
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) : Set M :=
  (S1.t k).torusMap j '' {z ∈ modelPuncturedTorus4D |
    ¬ (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 9 / 32)}

lemma sub24ProtParTorusSecondPiece_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) :
    IsClosed (sub24ProtParTorusSecondPiece S1 k j) := by
  have hOpen : IsOpen {z : Euc4 | z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 9 / 32} :=
    contDiffOn_torusChordInv.continuousOn.isOpen_inter_preimage isOpen_torusChordOpenDom
      (isOpen_lt euc4FstCLM.continuous.norm continuous_const)
  have hCpt : IsCompact {z ∈ modelPuncturedTorus4D |
      ¬ (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 9 / 32)} :=
    SwarmV5.swarm_isCompact_modelPuncturedTorus4D.inter_right hOpen.isClosed_compl
  exact (hCpt.image_of_continuousOn
    (((S1.t k).htor_cd j).continuousOn.mono fun z hz => (S1.t k).htor_dom j hz.1)).isClosed

lemma sub24ProtParTorusSecondPiece_subset_torus
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) :
    sub24ProtParTorusSecondPiece S1 k j ⊆ (S1.t k).torusMap j '' modelPuncturedTorus4D :=
  Set.image_mono (by exact fun _ hz => hz.1)

lemma sub24ProtParTorusSecondPiece_subset_narrow256
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {ε_s1 : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε_s1 Z_extra S1)
    (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (hHalfway : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hpar : S1.isParTorus k j) :
    sub24ProtParTorusSecondPiece S1 k j ⊆ sub24NarrowClosedShellUnionC Qv (1 / 256) := by
  rintro _ ⟨z, ⟨hz, hnot932⟩, rfl⟩
  by_cases h516 : z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16
  · have hge932 : 9 / 32 ≤ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ :=
      not_lt.mp fun hlt => hnot932 ⟨h516.1, hlt⟩
    exact interior_subset (hHalfway.secondHalf_in_256 k j hpar z hz h516.1 hge932 h516.2)
  · have hSp := hSplit k j
    have hKd := hClear.2.2.1 k j
    cases hk : S1.kind k j with
    | localFill =>
      simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
    | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
      rw [hk] at hSp hKd
      obtain ⟨_, _, _, hc⟩ := hSp
      exact sub24_lifted_parTorus_subset_narrowClosedShellUnionC Qv hLift (by norm_num) l sgn
        hKd.1 hKd.2.1 hρ0 hKd.2.2.1 ((hc z hz).2 h516)

private lemma sub24Prot_p2b_stage1T_isClosed
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (m : Qv.Q.S.κ) :
    IsClosed (S1.T m).stage.toThickened.thickening := by
  rw [S1.stage1_thickening_eq m]
  have hRet_cl : IsClosed (S1.B.swarmRetainedBase S1.ρ m) := by
    have hA_cpt := r2b_stage1_Aret_isCompact Qv hLift S1 m
    have hEq : S1.B.swarmRetainedBase S1.ρ m =
        (S1.B.base m).F (S1.ρ m) '' (euc2ProdToEuc4 ''
          ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C m).g, (S1.δ m).1 j ≤ ‖u - (S1.C m).u j‖} ×ˢ
            Metric.closedBall (0 : Euc 2) 1)) := by
      ext y; constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨handleToEuc4 p, ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨u, v⟩, ⟨⟨hu1, huret⟩, hv⟩, rfl⟩, rfl⟩
        exact ⟨euc2ProdToEuc4 (u, v), ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), huret, rfl⟩, rfl⟩
    rw [hEq]
    exact (((hA_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous).image
      (s24c_baseF_continuous S1 m)).isClosed
  refine hRet_cl.union (isClosed_iUnion_of_finite fun j => ?_)
  exact (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
    (((S1.t m).htor_cd j).continuousOn.mono ((S1.t m).htor_dom j))).isClosed

set_option maxHeartbeats 1800000 in
/-- **Single-`.parallelTorus` Clearing Step (`sub24Prot_pass2B_parTorus_step`)**:
Clears one `.parallelTorus` Stage-1 torus `(S1.t k).torusMap j '' modelPuncturedTorus4D` inside
`< (2 / 5) * R`, preserving any closed `K_cur` containing `s24cBaseObs Qv (1/512) ∪ s24cLocalFillUnion S1 ∪
S1.B.swarmRetainedBase S1.ρ k ∪ sub24ProtParTorusSecondPiece S1 k j` (and contained in `K_ext ∪ S1.T k`). -/
theorem sub24Prot_pass2B_parTorus_step
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε_s1 : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε_s1 Z_extra S1)
    (_hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (hCL : V0Stage1ClosedLocalFillClear S1)
    (hHalfway : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hpar : S1.isParTorus k j)
    (sph_k : S24CRound1SphereOne Qv hLift S1 k ∅)
    (G_k : Sub24Pass2ANarrowGuardData Qv hLift S1 (1 / 256) k sph_k.x_hit.1 (Set.range sph_k.sphere.core))
    (hPar_disj_Dnar : Disjoint G_k.D_nar.disc (Metric.closedBall ((S1.C k).u j) ((S1.δ k).1 j)))
    (p₀ : M) {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))
    (hS1_shell : (S1.T k).stage.toThickened.thickening ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)})
    (hSph_shell : Set.range sph_k.sphere.core ⊆
      {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)})
    {K_cur K_ext : Set M}
    (hKcur_cl : IsClosed K_cur) (hKext_cl : IsClosed K_ext)
    (hKcur_sub_ext : K_cur ⊆ K_ext ∪ (S1.T k).stage.toThickened.thickening)
    (hRet_sub_Kcur : S1.B.swarmRetainedBase S1.ρ k ⊆ K_cur)
    (hSec_sub_Kcur : sub24ProtParTorusSecondPiece S1 k j ⊆ K_cur)
    (hKcur_disj_firstOpen : ∀ q v : Euc 2, 1 / 4 < ‖q‖ → ‖q‖ < 9 / 32 → ‖v‖ ≤ 1 →
      (S1.t k).torusMap j (torusChordMap (euc2ProdToEuc4 (q, v))) ∉ K_cur)
    (hKext_disj_first : ∀ q v : Euc 2, 1 / 4 ≤ ‖q‖ → ‖q‖ ≤ 9 / 32 → ‖v‖ ≤ 1 →
      (S1.t k).torusMap j (torusChordMap (euc2ProdToEuc4 (q, v))) ∉ K_ext)
    (hKext_disj_sph : Disjoint (Set.range sph_k.sphere.core) K_ext)
    (hKext_inter_ret : K_ext ∩ S1.B.swarmRetainedBase S1.ρ k ⊆
      s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv (1 / 256)) ∪ s24cLocalFillAt S1 k)
    (hΦ_disj_K : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (K_cur ∪ (S1.T k).stage.toThickened.thickening))
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj_K : Disjoint (f '' parabLens2D) K_cur)
    (hf_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f p)) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f' '' parabLens2D) (K_cur ∪ (S1.t k).torusMap j '' modelPuncturedTorus4D) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f' p)) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) := by
  classical
  let R_W := extra05_r1SlabClearRadius η_fill
  have hc : (0 : ℝ) < 2 / 5 := by norm_num
  have hL : (0 : ℝ) ≤ 1 / 12 := by norm_num
  have hcL : 2 * (2 / 5 : ℝ) + (2 / 5 : ℝ) * (1 / 12 : ℝ) ≤ 1 := by norm_num
  have hη_lip := s24c_r1SlabClear_lipschitz η_fill
  let U_shell : Set M := {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * R_W (r p₀)}
  have hU_open : IsOpen U_shell :=
    isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  have hRet_sub_S1 : S1.B.swarmRetainedBase S1.ρ k ⊆ (S1.T k).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq k]; exact Set.subset_union_left
  have hTor_sub_S1 : (S1.t k).torusMap j '' modelPuncturedTorus4D ⊆ (S1.T k).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq k]
    exact (Set.subset_iUnion (fun j' => (S1.t k).torusMap j' '' modelPuncturedTorus4D) j).trans
      Set.subset_union_right
  -- Step 1: Collar & neck chord-chart `Ψ_neck := (S1.t k).torusMap j ∘ torusChordMap`.
  let ρ' : ℝ := ρ_c / 2
  have hρ'0 : 0 < ρ' := half_pos hρc0
  have hρ'1 : ρ' < 1 / 4 := by dsimp only [ρ']; linarith only [hρc1]
  have hcth_sub : Metric.cthickening ρ' parabLensBdry4D ⊆ Metric.thickening ρ_c parabLensBdry4D :=
    Metric.cthickening_subset_thickening' hρc0 (half_lt_self hρc0) parabLensBdry4D
  have hth'_sub : Metric.thickening ρ' parabLensBdry4D ⊆ Metric.cthickening ρ' parabLensBdry4D :=
    Metric.thickening_subset_cthickening ρ' parabLensBdry4D
  let K_col : Set M := Φ_col '' Metric.cthickening ρ' parabLensBdry4D
  have hKcol_cl : IsClosed K_col :=
    (isCompact_parabLensBdry4D.cthickening.image_of_continuousOn (hΦ_sm.continuousOn.mono hcth_sub)).isClosed
  have hKcol_disj_K : Disjoint K_col K_cur :=
    (hΦ_disj_K.mono_right Set.subset_union_left).mono_left (Set.image_mono hcth_sub)
  have hKcol_disj_S1 : Disjoint K_col (S1.T k).stage.toThickened.thickening :=
    (hΦ_disj_K.mono_right Set.subset_union_right).mono_left (Set.image_mono hcth_sub)
  let K_img : Set M := f '' parabLens2D
  have hKimg_cl : IsClosed K_img := (isCompact_parabLens2D.image_of_continuousOn hf_cont).isClosed
  let Ψ : Euc4 → M := fun p => (S1.t k).torusMap j (torusChordMap p)
  let U_tc : Set Euc4 := {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ < 1 ∧ ‖(euc4ToEuc2Prod p).2‖ < 2}
  have hUtc_open : IsOpen U_tc :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hUtc_sub2 : U_tc ⊆ {p : Euc4 | ‖(euc4ToEuc2Prod p).1‖ < 2} := fun _ hp =>
    lt_trans hp.1 (by norm_num)
  let U_Ψ : Set Euc4 := U_tc ∩ torusChordMap ⁻¹' (S1.t k).torusOpenDom j
  have hUΨ_open : IsOpen U_Ψ :=
    (contDiffOn_torusChordMap.continuousOn.mono hUtc_sub2).isOpen_inter_preimage hUtc_open ((S1.t k).htor_open j)
  have hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_Ψ :=
    ((S1.t k).htor_cd j).comp (contDiffOn_torusChordMap.mono (Set.inter_subset_left.trans hUtc_sub2)).contMDiffOn
      fun _ hp => hp.2
  have hΨ_bij : ∀ p ∈ U_Ψ, Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ p) ∘ Ψ) p) := fun p hp => by
    have hTcd : ContDiffAt ℝ ∞ (chartAt Euc4 (Ψ p) ∘ (S1.t k).torusMap j) (torusChordMap p) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Ψ p)).contMDiffAt
            ((chartAt Euc4 (Ψ p)).open_source.mem_nhds (mem_chart_source Euc4 (Ψ p)))).comp
          (torusChordMap p) (((S1.t k).htor_cd j).contMDiffAt (((S1.t k).htor_open j).mem_nhds hp.2)))
    have htc_cd : ContDiffAt ℝ ∞ torusChordMap p :=
      contDiffOn_torusChordMap.contDiffAt ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).mem_nhds
        (hUtc_sub2 hp.1))
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (Ψ p) ∘ (S1.t k).torusMap j) ∘ torusChordMap) p)
    rw [fderiv_comp p (hTcd.differentiableAt (by simp)) (htc_cd.differentiableAt (by simp))]
    exact ((S1.t k).htor_bij j (torusChordMap p) hp.2).comp
      (swarmNeckGlue_torusChordMap_bijective_fderiv (hUtc_sub2 hp.1) hp.1.2)
  -- Step 2: Compact first-half annulus `A_full = {1/4 ≤ ‖q‖ ≤ 9/32}` and injectivity margin `r_inj`.
  let A_full : Set (Euc 2) := {q : Euc 2 | 1 / 4 ≤ ‖q‖ ∧ ‖q‖ ≤ 9 / 32}
  have hAfull_cpt : IsCompact A_full :=
    (isCompact_closedBall (0 : Euc 2) (9 / 32)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun _ hq => mem_closedBall_zero_iff.mpr hq.2
  let K_first : Set Euc4 := euc2ProdToEuc4 '' (A_full ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hKfirst_cpt : IsCompact K_first :=
    (hAfull_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  have hKfirst_sub : K_first ⊆ U_Ψ := by
    rintro _ ⟨⟨q, v⟩, ⟨⟨hq1, hq2⟩, hv⟩, rfl⟩
    have hv1 := mem_closedBall_zero_iff.mp hv
    refine ⟨⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hq2],
      by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hv1]⟩,
      (S1.t k).htor_dom j (sub24Prot_torusChordMap_mem_modelPunc hq1 (by linarith only [hq2]) hv1)⟩
  have hKfirst_inj : Set.InjOn Ψ K_first := by
    rintro _ ⟨⟨q₁, v₁⟩, ⟨⟨h1a, h1b⟩, hv1⟩, rfl⟩ _ ⟨⟨q₂, v₂⟩, ⟨⟨h2a, h2b⟩, hv2⟩, rfl⟩ hEq
    have hm1 := sub24Prot_torusChordMap_mem_modelPunc h1a (by linarith only [h1b]) (mem_closedBall_zero_iff.mp hv1)
    have hm2 := sub24Prot_torusChordMap_mem_modelPunc h2a (by linarith only [h2b]) (mem_closedBall_zero_iff.mp hv2)
    have htc := (S1.t k).htor_inj j hm1 hm2 hEq
    have hinv1 := (torusChordInv_torusChordMap (w := euc2ProdToEuc4 (q₁, v₁))
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [h1b])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [mem_closedBall_zero_iff.mp hv1])).2
    have hinv2 := (torusChordInv_torusChordMap (w := euc2ProdToEuc4 (q₂, v₂))
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [h2b])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [mem_closedBall_zero_iff.mp hv2])).2
    rw [← hinv1, ← hinv2, htc]
  obtain ⟨r_inj, hrinj0, hrinj_sub, hrinj⟩ :=
    r2b_injOn_open_nhds_of_compact hUΨ_open hKfirst_cpt hKfirst_sub hΨ_cd hΨ_bij hKfirst_inj
  -- Step 3: Guard boundary rings `‖q‖ = 1/4` and `‖q‖ = 9/32` are ALREADY in `K_cur`, hence missed by `K_img`!
  obtain ⟨b_q, hb_q⟩ := hHalfway.outer_collar_eq k j hpar
  have hSeam_in_Kcur : ∀ q v : Euc 2, ‖q‖ = 1 / 4 → ‖v‖ ≤ 1 → Ψ (euc2ProdToEuc4 (q, v)) ∈ K_cur :=
    fun q v hq hv => by
      have hq_lo : 1 / 4 - 1 / 1024 < ‖q‖ := by linarith only [hq]
      have hq_hi : ‖q‖ < 1 / 4 + 1 / 1024 := by linarith only [hq]
      have hv_lt : ‖v‖ < 9 / 8 := by linarith only [hv]
      have hEq := hb_q q v hq_lo hq_hi hv_lt
      change (S1.t k).torusMap j (torusChordMap (euc2ProdToEuc4 (q, v))) ∈ K_cur
      rw [hEq]
      refine hRet_sub_Kcur ?_
      have hnu : ‖swarmNeckU b_q q‖ = 1 := by
        unfold swarmNeckU
        have hqpos : 0 < ‖q‖ := by linarith only [hq]
        rw [tgReflX2D_norm, norm_smul,
          Real.norm_of_nonneg (mul_nonneg (by linarith only [hq]) (inv_nonneg.mpr hqpos.le)),
          mul_assoc, inv_mul_cancel₀ hqpos.ne', mul_one, hq]; norm_num
      let u_s : Euc 2 := (S1.C k).u j + (S1.δ k).1 j • swarmNeckU b_q q
      have hu_j : ‖u_s - (S1.C k).u j‖ = (S1.δ k).1 j := by
        dsimp only [u_s]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((S1.C k).size_pos (S1.δ k) j).le,
          hnu, mul_one]
      have hu1 : ‖u_s‖ ≤ 1 := by
        calc ‖u_s‖ ≤ ‖(S1.C k).u j‖ + ‖(S1.δ k).1 j • swarmNeckU b_q q‖ := norm_add_le _ _
          _ = ‖(S1.C k).u j‖ + (S1.δ k).1 j := by
              rw [norm_smul, Real.norm_of_nonneg ((S1.C k).size_pos (S1.δ k) j).le, hnu, mul_one]
          _ ≤ 1 := ((S1.C k).size_in (S1.δ k) j).le
      let p_s : StandardHandle := (⟨u_s, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩)
      refine ⟨handleToEuc4 p_s, ⟨p_s, fun m => ?_, rfl⟩, rfl⟩
      by_cases hmj : m = j
      · subst hmj; exact hu_j.ge
      · have hgap := (S1.C k).size_gap (S1.δ k) hmj
        have htri := norm_sub_norm_le ((S1.C k).u m - (S1.C k).u j) (u_s - (S1.C k).u j)
        rw [show ((S1.C k).u m - (S1.C k).u j) - (u_s - (S1.C k).u j) = (S1.C k).u m - u_s by abel,
          norm_sub_rev ((S1.C k).u m) u_s, hu_j] at htri
        linarith only [hgap, htri]
  have hOuter_in_Kcur : ∀ q v : Euc 2, ‖q‖ = 9 / 32 → ‖v‖ ≤ 1 → Ψ (euc2ProdToEuc4 (q, v)) ∈ K_cur :=
    fun q v hq hv => by
      refine hSec_sub_Kcur ⟨torusChordMap (euc2ProdToEuc4 (q, v)),
        ⟨sub24Prot_torusChordMap_mem_modelPunc (by linarith only [hq]) (by linarith only [hq]) hv, ?_⟩, rfl⟩
      rintro ⟨_, hlt⟩
      have hinv := (torusChordInv_torusChordMap (w := euc2ProdToEuc4 (q, v))
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hq])
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hv])).2
      rw [hinv, euc4ToEuc2Prod_euc2ProdToEuc4, hq] at hlt
      exact lt_irrefl _ hlt
  -- Compact ring boundary `B_ring := {‖q‖ = 1/4 ∨ ‖q‖ = 9/32} × ClosedD2` misses `K_img ∪ K_col`!
  let R_bdy : Set (Euc 2) := Metric.sphere (0 : Euc 2) (1 / 4) ∪ Metric.sphere (0 : Euc 2) (9 / 32)
  have hRbdy_cpt : IsCompact R_bdy :=
    (isCompact_sphere (0 : Euc 2) (1 / 4)).union (isCompact_sphere (0 : Euc 2) (9 / 32))
  let W_guard : Set (Euc 2 × Euc 2) := euc2ProdToEuc4 ⁻¹' (U_Ψ ∩ Ψ ⁻¹' (K_img ∪ K_col)ᶜ)
  have hWguard_open : IsOpen W_guard :=
    (hΨ_cd.continuousOn.isOpen_inter_preimage hUΨ_open (hKimg_cl.union hKcol_cl).isOpen_compl).preimage
      euc2ProdToEuc4CLM.continuous
  obtain ⟨η_g0, hηg0, hηg0_sub⟩ :=
    (hRbdy_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).exists_thickening_subset_open hWguard_open
      (by
        rintro ⟨q, v⟩ ⟨hq, hv⟩
        have hv1 := mem_closedBall_zero_iff.mp hv
        have hqA : q ∈ A_full := by
          rcases hq with h1 | h2
          · rw [mem_sphere_zero_iff_norm] at h1; exact ⟨by linarith only [h1], by linarith only [h1]⟩
          · rw [mem_sphere_zero_iff_norm] at h2; exact ⟨by linarith only [h2], by linarith only [h2]⟩
        refine ⟨hKfirst_sub ⟨(q, v), ⟨hqA, hv⟩, rfl⟩, fun hIC => ?_⟩
        have hK : Ψ (euc2ProdToEuc4 (q, v)) ∈ K_cur := by
          rcases hq with h1 | h2
          · exact hSeam_in_Kcur q v (mem_sphere_zero_iff_norm.mp h1) hv1
          · exact hOuter_in_Kcur q v (mem_sphere_zero_iff_norm.mp h2) hv1
        rcases hIC with hI | hC
        · exact Set.disjoint_left.mp hf_disj_K hI hK
        · exact Set.disjoint_left.mp hKcol_disj_K hC hK)
  -- Pick `η_g ∈ (0, 1 / 256)` so `A := {1/4 + η_g/2 ≤ ‖q‖ ≤ 9/32 - η_g/2}` contains `q₀ = (17/64) • e₀`!
  let η_g : ℝ := min (η_g0 / 4) (1 / 256)
  have hηg_pos : 0 < η_g := lt_min (by positivity) (by norm_num)
  have hηg_le_g0 : η_g ≤ η_g0 / 4 := min_le_left _ _
  have hηg_le_256 : η_g ≤ 1 / 256 := min_le_right _ _
  let A : Set (Euc 2) := {q : Euc 2 | 1 / 4 + η_g / 2 ≤ ‖q‖ ∧ ‖q‖ ≤ 9 / 32 - η_g / 2}
  let B_guard : Set (Euc 2) :=
    {q : Euc 2 | 1 / 4 ≤ ‖q‖ ∧ ‖q‖ ≤ 1 / 4 + η_g} ∪
    {q : Euc 2 | 9 / 32 - η_g ≤ ‖q‖ ∧ ‖q‖ ≤ 9 / 32}
  have hA_cpt : IsCompact A :=
    (isCompact_closedBall (0 : Euc 2) (9 / 32)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun _ hq => mem_closedBall_zero_iff.mpr (by linarith only [hq.2, hηg_pos])
  let q₀ : Euc 2 := (17 / 64 : ℝ) • sub24Prot_e0
  have hq₀_norm : ‖q₀‖ = 17 / 64 := by
    dsimp only [q₀]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), sub24Prot_norm_e0, mul_one]
  have hq₀_mem_A : q₀ ∈ A := by
    refine ⟨?_, ?_⟩ <;> rw [hq₀_norm] <;> linarith only [hηg_le_256]
  have hA_ne : A.Nonempty := ⟨q₀, hq₀_mem_A⟩
  have hA_sub_full : A ⊆ A_full := fun _ hq => ⟨by linarith only [hq.1, hηg_pos], by linarith only [hq.2, hηg_pos]⟩
  have hFull_sdiff : A_full \ A ⊆ B_guard := fun q ⟨⟨h1, h2⟩, hnotA⟩ => by
    by_cases hlo : ‖q‖ < 1 / 4 + η_g / 2
    · exact Or.inl ⟨h1, by linarith only [hlo, hηg_pos]⟩
    · push Not at hlo
      have hhi : 9 / 32 - η_g / 2 < ‖q‖ := by
        by_contra hle; push Not at hle; exact hnotA ⟨hlo, hle⟩
      exact Or.inr ⟨by linarith only [hhi, hηg_pos], h2⟩
  have hBguard_cpt : IsCompact B_guard :=
    ((isCompact_closedBall (0 : Euc 2) (9 / 32)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun q hq => mem_closedBall_zero_iff.mpr (by
        have hq2 : ‖q‖ ≤ 1 / 4 + η_g := hq.2
        linarith only [hq2, hηg_le_256])).union
    ((isCompact_closedBall (0 : Euc 2) (9 / 32)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      fun _ hq => mem_closedBall_zero_iff.mpr hq.2)
  -- Step 4: Build ONE fixed torus meridian cap `D_0` at `q₀` via `s24c_stage1_torus_meridian_cap_of_baseCap`!
  let θ_path : unitInterval → BoundaryS1 := fun s =>
    ⟨chordS1 ((1 - (s : ℝ)) * (17 / 64) + (s : ℝ) * (1 / 4)),
      mem_sphere_zero_iff_norm.mpr (norm_chordS1 (by
        rw [abs_of_nonneg (by nlinarith only [s.2.1, s.2.2])]; nlinarith only [s.2.1, s.2.2]))⟩
  let φ_const : BoundaryS1 := ⟨chordS1 0, mem_sphere_zero_iff_norm.mpr (norm_chordS1 (by norm_num))⟩
  let γ_tor : C(unitInterval, BoundaryS1 × BoundaryS1) :=
    ⟨fun s => (θ_path s, φ_const),
      Continuous.prodMk
        (Continuous.subtype_mk
          (contDiffOn_chordS1.continuousOn.comp_continuous
            (f := fun s : unitInterval => (1 - (s : ℝ)) * (17 / 64) + (s : ℝ) * (1 / 4))
            (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
              (continuous_subtype_val.mul continuous_const))
            fun s =>
              ⟨by nlinarith only [s.2.1, s.2.2],
               by nlinarith only [s.2.1, s.2.2]⟩) _)
        continuous_const⟩
  have hγ_chord : ∀ (s : unitInterval) (v : Euc 2),
      torusThickMap (γ_tor s).1.1 (γ_tor s).2.1 v =
        torusChordMap (euc2ProdToEuc4 ((((1 - (s : ℝ)) * (17 / 64) + (s : ℝ) * (1 / 4)) • sub24Prot_e0), v)) := by
    intro s v
    unfold torusChordMap
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h0 : (((1 - (s : ℝ)) * (17 / 64) + (s : ℝ) * (1 / 4)) • sub24Prot_e0) 0 =
        (1 - (s : ℝ)) * (17 / 64) + (s : ℝ) * (1 / 4) := by simp [sub24Prot_e0]
    have h1 : (((1 - (s : ℝ)) * (17 / 64) + (s : ℝ) * (1 / 4)) • sub24Prot_e0) 1 = 0 := by
      simp [sub24Prot_e0]
    rw [h0, h1]; rfl
  have hγ_mem : ∀ s : unitInterval, γ_tor s ∈ torusPunctured2D := fun s => by
    change (1 / 16 : ℝ) ≤ ‖chordS1 ((1 - (s : ℝ)) * (17 / 64) + (s : ℝ) * (1 / 4)) - torusBaseE0‖ ^ 2 +
      ‖chordS1 0 - torusBaseE0‖ ^ 2
    rw [norm_sq_chordS1_sub_e0 (by rw [abs_of_nonneg (by nlinarith only [s.2.1, s.2.2])]; nlinarith only [s.2.1, s.2.2]),
      norm_sq_chordS1_sub_e0 (by norm_num)]
    have hge : (1 / 4 : ℝ) ≤ (1 - (s : ℝ)) * (17 / 64) + (s : ℝ) * (1 / 4) := by nlinarith only [s.2.1, s.2.2]
    nlinarith only [hge]
  have hγ1 : γ_tor 1 ∈ torusPuncturedBdry := by
    change ‖chordS1 ((1 - (1 : ℝ)) * (17 / 64) + (1 : ℝ) * (1 / 4)) - torusBaseE0‖ ^ 2 +
      ‖chordS1 0 - torusBaseE0‖ ^ 2 = 1 / 16
    rw [show (1 - (1 : ℝ)) * (17 / 64) + (1 : ℝ) * (1 / 4) = 1 / 4 by norm_num,
      norm_sq_chordS1_sub_e0 (by norm_num), norm_sq_chordS1_sub_e0 (by norm_num)]
    norm_num
  have hNar_cl : IsClosed G_k.D_nar.disc :=
    ((isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
      (G_k.D_nar.cd_φ.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num : (1 : ℝ) < 2)))).isClosed
  have hS1_for : Disjoint (S1.B.swarmRetainedBase S1.ρ k) (sub24_foreignBodyNeckObs Qv k) :=
    probe.hForce_retBase S1 (fun m => (hClear.2.2.2.2.1 m).mono_right hProbe_sub) k
  have hBase_avoid_Kext : ∀ u : Euc 2, ‖u‖ < 1 →
      (∀ m : Fin (S1.C k).g, (S1.δ k).1 m < ‖u - (S1.C k).u m‖) →
      u ∉ G_k.D_nar.disc →
      ∀ v : ClosedD2, (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u, v.1)) ∉ K_ext := by
    intro u hu1 huret hnotB v hK
    let p_u : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, v)
    have hy_ret : (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u, v.1)) ∈ S1.B.swarmRetainedBase S1.ρ k :=
      ⟨handleToEuc4 p_u, ⟨p_u, fun m => (huret m).le, rfl⟩, rfl⟩
    rcases hKext_inter_ret ⟨hK, hy_ret⟩ with (((((hW | hCol) | hCap) | hNS) | hCr) | hNar) | hLoc
    · exact absurd hW (Set.disjoint_left.mp ((S1.B.base k).chartOK (S1.ρ k)).2.2.2.2.2.1 hy_ret)
    · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
      by_cases hmk : m = k
      · subst hmk
        exact absurd hm (((S1.B.base m).collarOK (S1.ρ m).1 (S1.ρ m).2.1 (S1.ρ m).2.2).1 p_u hu1)
      · exact absurd (Set.image_subset_range _ _ hm)
          (((S1.B.base k).collarOK (S1.ρ k).1 (S1.ρ k).2.1 (S1.ρ k).2.2).2 m (Ne.symm hmk) p_u)
    · rcases Set.mem_iUnion.mp hCap with ⟨m, hA | hB⟩
      · rcases hA with ⟨pa, hpa⟩
        have hmem : (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u, v.1)) ∈ outCaps.toF3S2.clean.carrierUnion :=
          Set.mem_iUnion.mpr ⟨m, Or.inl ⟨pa.1, ((outCaps.toF3S2.clean.capA m).disc.agrees_boundary pa).trans hpa⟩⟩
        exact absurd (hCar_sub hmem) (Set.disjoint_left.mp (hClear.2.2.2.2.1 k) hy_ret)
      · rcases hB with ⟨pa, hpa⟩
        have hmem : (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u, v.1)) ∈ outCaps.toF3S2.clean.carrierUnion :=
          Set.mem_iUnion.mpr ⟨m, Or.inr ⟨pa.1, ((outCaps.toF3S2.clean.capB m).disc.agrees_boundary pa).trans hpa⟩⟩
        exact absurd (hCar_sub hmem) (Set.disjoint_left.mp (hClear.2.2.2.2.1 k) hy_ret)
    · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
      by_cases hmk : m = k
      · subst hmk
        exact G_k.hOutside_Bnar_clear u hu1.le (fun m' => (huret m').le) hnotB v (Or.inr hm)
      · exact absurd
          (show (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u, v.1)) ∈ sub24_foreignBodyNeckObs Qv k from
            Set.mem_iUnion.mpr ⟨⟨m, hmk⟩, Or.inr hm⟩)
          (Set.disjoint_left.mp hS1_for hy_ret)
    · exact absurd (hCresc_sub hCr) (Set.disjoint_left.mp (hClear.2.2.2.2.1 k) hy_ret)
    · rcases Set.mem_iUnion.mp hNar with ⟨m, z, hz, hEq⟩
      by_cases hmk : m = k
      · subst hmk
        exact G_k.hOutside_Bnar_clear u hu1.le (fun m' => (huret m').le) hnotB v (Or.inl ⟨z, hz, hEq⟩)
      · exact absurd
          (show (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u, v.1)) ∈ sub24_foreignBodyNeckObs Qv k from
            Set.mem_iUnion.mpr ⟨⟨m, hmk⟩, Or.inl (s24cParTorusShell_sub_carrier Qv hLift m ⟨z, hz.1, hEq⟩)⟩)
          (Set.disjoint_left.mp hS1_for hy_ret)
    · rcases Set.mem_iUnion.mp hLoc with ⟨j', hj'⟩
      cases hk' : S1.kind k j' with
      | parallelTorus => simp [hk'] at hj'
      | localFill =>
        simp only [hk'] at hj'
        have hnot : ¬ S1.isParTorus k j' := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk']
        rcases hj' with ⟨_, ⟨q, hq, rfl⟩, hqEq⟩
        by_cases hlt : ‖(q.1 : Euc 2) - (S1.C k).u j'‖ < (S1.δ k).1 j'
        · exact absurd hy_ret (Set.disjoint_left.mp (hCL.hLoc_disj_ret k j' hnot)
            ⟨handleToEuc4 q, ⟨q, hlt, rfl⟩, hqEq⟩)
        · have heq_d : ‖(q.1 : Euc 2) - (S1.C k).u j'‖ = (S1.δ k).1 j' := le_antisymm hq (not_lt.mp hlt)
          have hq_ret : ∀ m : Fin (S1.C k).g, (S1.δ k).1 m ≤ ‖(q.1 : Euc 2) - (S1.C k).u m‖ := fun m => by
            by_cases hmj : m = j'
            · rw [hmj, heq_d]
            · have htri := norm_sub_norm_le ((S1.C k).u j' - (S1.C k).u m) ((S1.C k).u j' - q.1.1)
              rw [show ((S1.C k).u j' - (S1.C k).u m) - ((S1.C k).u j' - q.1.1) = q.1.1 - (S1.C k).u m by abel,
                norm_sub_rev ((S1.C k).u j') q.1.1, heq_d] at htri
              linarith [(S1.C k).size_gap (S1.δ k) (Ne.symm hmj)]
          have hz_eq := ((S1.B.base k).chartOK (S1.ρ k)).2.2.2.2.1 ⟨q, hq_ret, rfl⟩ ⟨p_u, fun m => (huret m).le, rfl⟩ hqEq
          have hu_eq : (q.1 : Euc 2) = u := by
            simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, p_u] using
              congrArg (fun z => (euc4ToEuc2Prod z).1) hz_eq
          rw [hu_eq] at heq_d; linarith [huret j']
  have hNar_miss_sph : Disjoint
      ((S1.B.base k).F (S1.ρ k) '' (euc2ProdToEuc4 ''
        (({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j' : Fin (S1.C k).g, (S1.δ k).1 j' ≤ ‖u - (S1.C k).u j'‖} ∩ G_k.D_nar.disc) ×ˢ
          Metric.closedBall (0 : Euc 2) 1)))
      (Set.range sph_k.sphere.core) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨_, huN⟩, hv⟩, rfl⟩, rfl⟩ hS
    exact Set.disjoint_left.mp G_k.hBbox_disj_sph
      (G_k.hNar_in_box u (by rw [Metric.infDist_zero_of_mem huN]; linarith only [G_k.hrnar0])
        v (by linarith only [mem_closedBall_zero_iff.mp hv, G_k.hεbox0])) hS
  obtain ⟨ε_tor, hεtor0, hDtor⟩ :=
    s24c_stage1_torus_meridian_cap_of_baseCap Qv hLift S1 k j γ_tor hγ_mem hγ1
      hKext_cl hU_open
      (fun s v => by
        rw [hγ_chord s v.1]
        have hrad_lo : (1 / 4 : ℝ) ≤ (1 - (s : ℝ)) * (17 / 64) + (s : ℝ) * (1 / 4) := by nlinarith only [s.2.1, s.2.2]
        have hrad_hi : (1 - (s : ℝ)) * (17 / 64) + (s : ℝ) * (1 / 4) ≤ 9 / 32 := by nlinarith only [s.2.1, s.2.2]
        have hqn : ‖((1 - (s : ℝ)) * (17 / 64) + (s : ℝ) * (1 / 4)) • sub24Prot_e0‖ =
            (1 - (s : ℝ)) * (17 / 64) + (s : ℝ) * (1 / 4) := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith only [hrad_lo]), sub24Prot_norm_e0, mul_one]
        exact hKext_disj_first _ v.1 (by linarith only [hqn, hrad_lo]) (by linarith only [hqn, hrad_hi])
          (mem_closedBall_zero_iff.mp v.2))
      (fun s v => by
        rw [hγ_chord s v.1]
        have hrad_lo : (1 / 4 : ℝ) ≤ (1 - (s : ℝ)) * (17 / 64) + (s : ℝ) * (1 / 4) := by nlinarith only [s.2.1, s.2.2]
        have hrad_hi : (1 - (s : ℝ)) * (17 / 64) + (s : ℝ) * (1 / 4) < 1 := by nlinarith only [s.2.1, s.2.2]
        have hqn : ‖((1 - (s : ℝ)) * (17 / 64) + (s : ℝ) * (1 / 4)) • sub24Prot_e0‖ =
            (1 - (s : ℝ)) * (17 / 64) + (s : ℝ) * (1 / 4) := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith only [hrad_lo]), sub24Prot_norm_e0, mul_one]
        exact hS1_shell (hTor_sub_S1 ⟨_, sub24Prot_torusChordMap_mem_modelPunc
          (by linarith only [hqn, hrad_lo]) (by linarith only [hqn, hrad_hi])
          (mem_closedBall_zero_iff.mp v.2), rfl⟩))
      (by
        dsimp only
        let z_s : BoundaryS1 := ((S1.t k).seamParam j).symm ⟨γ_tor 1, hγ1⟩
        let u_s : Euc 2 := (S1.C k).u j + (S1.δ k).1 j • z_s.1
        have hu_s_ball : u_s ∈ Metric.closedBall ((S1.C k).u j) ((S1.δ k).1 j) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          dsimp only [u_s]
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((S1.C k).size_pos (S1.δ k) j).le,
            norm_eq_one_of_boundaryS1 z_s, mul_one]
        have hu_s_notNar : u_s ∉ G_k.D_nar.disc :=
          Set.disjoint_right.mp hPar_disj_Dnar hu_s_ball
        obtain ⟨r_nar, hrnar0, hrnar_sub⟩ :=
          Metric.isOpen_iff.mp hNar_cl.isOpen_compl u_s hu_s_notNar
        have hu_s_lt1 : ‖u_s‖ < 1 := by
          calc ‖u_s‖ ≤ ‖(S1.C k).u j‖ + ‖(S1.δ k).1 j • z_s.1‖ := norm_add_le _ _
            _ = ‖(S1.C k).u j‖ + (S1.δ k).1 j := by
                rw [norm_smul, Real.norm_of_nonneg ((S1.C k).size_pos (S1.δ k) j).le,
                  norm_eq_one_of_boundaryS1 z_s, mul_one]
            _ < 1 := (S1.C k).size_in (S1.δ k) j
        have hgap_pos : ∃ r_gap > 0, ∀ m : Fin (S1.C k).g, m ≠ j →
            (S1.δ k).1 m + r_gap < ‖u_s - (S1.C k).u m‖ := by
          let S_o : Finset (Fin (S1.C k).g) := Finset.univ.erase j
          by_cases hne : S_o.Nonempty
          · let m_g : ℝ := (S_o.image fun m => ‖u_s - (S1.C k).u m‖ - (S1.δ k).1 m).min' (hne.image _)
            have hmg0 : 0 < m_g := by
              rw [Finset.lt_min'_iff]
              intro r hr
              rcases Finset.mem_image.mp hr with ⟨m, hm, rfl⟩
              have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
              have hgap := (S1.C k).size_gap (S1.δ k) hmj
              have htri := norm_sub_norm_le ((S1.C k).u m - (S1.C k).u j) (u_s - (S1.C k).u j)
              have hu_j : ‖u_s - (S1.C k).u j‖ = (S1.δ k).1 j := by
                dsimp only [u_s]
                rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((S1.C k).size_pos (S1.δ k) j).le,
                  norm_eq_one_of_boundaryS1 z_s, mul_one]
              rw [show ((S1.C k).u m - (S1.C k).u j) - (u_s - (S1.C k).u j) = (S1.C k).u m - u_s by abel,
                norm_sub_rev ((S1.C k).u m) u_s, hu_j] at htri
              linarith only [hgap, htri]
            refine ⟨m_g / 2, half_pos hmg0, fun m hmj => ?_⟩
            have hle : m_g ≤ ‖u_s - (S1.C k).u m‖ - (S1.δ k).1 m :=
              Finset.min'_le _ _ (Finset.mem_image.mpr ⟨m, Finset.mem_erase.mpr ⟨hmj, Finset.mem_univ m⟩, rfl⟩)
            linarith only [hmg0, hle]
          · refine ⟨1, zero_lt_one, fun m hmj => ?_⟩
            exact False.elim (hne ⟨m, Finset.mem_erase.mpr ⟨hmj, Finset.mem_univ m⟩⟩)
        obtain ⟨r_gap, hrgap0, hrgap⟩ := hgap_pos
        let t_lim : ℝ := min (min (r_nar / 2) ((1 - ‖u_s‖) / 2)) (r_gap / 2)
        have htlim0 : 0 < t_lim := lt_min (lt_min (half_pos hrnar0) (by linarith only [hu_s_lt1])) (half_pos hrgap0)
        refine ⟨t_lim, htlim0, fun t ht0 ht_le => ?_⟩
        have ht_nar : t < r_nar := lt_of_le_of_lt (ht_le.trans ((min_le_left _ _).trans (min_le_left _ _)))
          (half_lt_self hrnar0)
        have ht_1 : t < 1 - ‖u_s‖ := lt_of_le_of_lt (ht_le.trans ((min_le_left _ _).trans (min_le_right _ _)))
          (by linarith only [hu_s_lt1])
        have ht_gap : t < r_gap := lt_of_le_of_lt (ht_le.trans (min_le_right _ _)) (half_lt_self hrgap0)
        have hut_lt1 : ‖u_s + t • z_s.1‖ < 1 := by
          have htri := norm_add_le u_s (t • z_s.1)
          rw [norm_smul, Real.norm_of_nonneg ht0.le, norm_eq_one_of_boundaryS1 z_s, mul_one] at htri
          linarith only [htri, ht_1]
        have hut_ret : ∀ m : Fin (S1.C k).g, (S1.δ k).1 m < ‖(u_s + t • z_s.1) - (S1.C k).u m‖ := fun m => by
          by_cases hmj : m = j
          · subst hmj
            have heq : (u_s + t • z_s.1) - (S1.C k).u m = ((S1.δ k).1 m + t) • z_s.1 := by
              dsimp only [u_s]; module
            rw [heq, norm_smul, Real.norm_of_nonneg (by linarith only [ht0, (S1.C k).size_pos (S1.δ k) m]),
              norm_eq_one_of_boundaryS1 z_s, mul_one]
            linarith only [ht0]
          · have htri := norm_sub_norm_le (u_s - (S1.C k).u m) (-(t • z_s.1))
            rw [show (u_s - (S1.C k).u m) - -(t • z_s.1) = (u_s + t • z_s.1) - (S1.C k).u m by abel,
              norm_neg, norm_smul, Real.norm_of_nonneg ht0.le, norm_eq_one_of_boundaryS1 z_s, mul_one] at htri
            linarith only [htri, hrgap m hmj, ht_gap]
        have hut_notNar : u_s + t • z_s.1 ∉ G_k.D_nar.disc :=
          hrnar_sub (by
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg ht0.le, norm_eq_one_of_boundaryS1 z_s, mul_one]
            exact ht_nar)
        refine ⟨fun v => ⟨hBase_avoid_Kext _ hut_lt1 hut_ret hut_notNar v, ?_⟩, ?_⟩
        · refine hS1_shell (hRet_sub_S1 ?_)
          let p_t : StandardHandle := (⟨u_s + t • z_s.1, mem_closedBall_zero_iff.mpr hut_lt1.le⟩, v)
          exact ⟨handleToEuc4 p_t, ⟨p_t, fun m => (hut_ret m).le, rfl⟩, rfl⟩
        · exact sub24_stage1_base_meridian_cap_avoid_disc Qv hLift S1 k sph_k G_k.D_nar
            G_k.hNar_sub G_k.hNar_punc_dichot hKext_cl hU_open hKext_disj_sph hSph_shell
            hNar_miss_sph hBase_avoid_Kext (hRet_sub_S1.trans hS1_shell) G_k.hx_not_Bnar
            hut_lt1 hut_ret hut_notNar)
  -- Step 5: Pick compact neighborhood margins `(δ_u, ε)` for `A` avoiding `K_cur ∪ K_col` and staying in `U_shell` & `r_inj`.
  let W_ok : Set (Euc 2 × Euc 2) :=
    euc2ProdToEuc4 ⁻¹' (U_Ψ ∩ Ψ ⁻¹' (U_shell ∩ (K_cur ∪ K_col)ᶜ))
  have hWok_open : IsOpen W_ok :=
    (hΨ_cd.continuousOn.isOpen_inter_preimage hUΨ_open
      (hU_open.inter (hKcur_cl.union hKcol_cl).isOpen_compl)).preimage euc2ProdToEuc4CLM.continuous
  obtain ⟨δ_ok, hδok0, hδok_sub⟩ :=
    (hA_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).exists_thickening_subset_open hWok_open
      (by
        rintro ⟨q, v⟩ ⟨hq, hv⟩
        have hv1 := mem_closedBall_zero_iff.mp hv
        have hq_lo : 1 / 4 < ‖q‖ := by linarith only [hq.1, hηg_pos]
        have hq_hi : ‖q‖ < 9 / 32 := by linarith only [hq.2, hηg_pos]
        have hmem_punc := sub24Prot_torusChordMap_mem_modelPunc hq_lo.le (by linarith only [hq_hi]) hv1
        refine ⟨hKfirst_sub ⟨(q, v), ⟨hA_sub_full hq, hv⟩, rfl⟩,
          hS1_shell (hTor_sub_S1 ⟨_, hmem_punc, rfl⟩), fun hKC => hKC.elim
            (hKcur_disj_firstOpen q v hq_lo hq_hi hv1)
            (fun hC => Set.disjoint_left.mp hKcol_disj_S1 hC (hTor_sub_S1 ⟨_, hmem_punc, rfl⟩))⟩)
  let δ_u : ℝ := min (min (δ_ok / 4) (r_inj / 8)) (η_g / 8)
  let ε : ℝ := min (min (δ_ok / 4) (r_inj / 8)) (min (η_g0 / 4) ε_tor)
  have hδu0 : 0 < δ_u := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hε0 : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) hεtor0)
  have hδu_ok : δ_u ≤ δ_ok / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδu_inj : δ_u ≤ r_inj / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_ok : ε ≤ δ_ok / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_inj : ε ≤ r_inj / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_g0 : ε ≤ η_g0 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_tor : ε ≤ ε_tor := (min_le_right _ _).trans (min_le_right _ _)
  have hCth_sub_Wok : ∀ u ∈ Metric.cthickening δ_u A, ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε → (u, v) ∈ W_ok := by
    intro u hu v hv
    obtain ⟨w, hw, hduw⟩ := hA_cpt.exists_infDist_eq_dist hA_ne u
    have hduw_le : dist u w ≤ δ_u := by
      rw [← hduw]; exact ENNReal.toReal_le_of_le_ofReal hδu0.le (Metric.mem_cthickening_iff.mp hu)
    obtain ⟨v', hv'1, hdv⟩ := sub24Prot_p2b_radial_proj_unit_dist v (2 * ε) (by positivity) hv
    refine hδok_sub (Metric.mem_thickening_iff.mpr ⟨(w, v'), ⟨hw, mem_closedBall_zero_iff.mpr hv'1⟩, ?_⟩)
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_le_of_lt hduw_le (by linarith only [hδu_ok, hδok0]),
      lt_of_le_of_lt hdv (by linarith only [hε_ok, hδok0])⟩
  have hFull_sub_inj : euc2ProdToEuc4 '' ((A_full ∪ Metric.cthickening δ_u A) ×ˢ
      Metric.closedBall (0 : Euc 2) (1 + 2 * ε)) ⊆ Metric.thickening r_inj K_first := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    obtain ⟨v', hv'1, hdv⟩ :=
      sub24Prot_p2b_radial_proj_unit_dist v (2 * ε) (by positivity) (mem_closedBall_zero_iff.mp hv)
    have hu_near : ∃ w ∈ A_full, dist u w ≤ δ_u := by
      rcases hu with huF | huC
      · exact ⟨u, huF, by rw [dist_self]; exact hδu0.le⟩
      · obtain ⟨w, hw, hduw⟩ := hA_cpt.exists_infDist_eq_dist hA_ne u
        exact ⟨w, hA_sub_full hw, by rw [← hduw]; exact ENNReal.toReal_le_of_le_ofReal hδu0.le (Metric.mem_cthickening_iff.mp huC)⟩
    obtain ⟨w, hwF, hduw⟩ := hu_near
    refine Metric.mem_thickening_iff.mpr
      ⟨euc2ProdToEuc4 (w, v'), ⟨(w, v'), ⟨hwF, mem_closedBall_zero_iff.mpr hv'1⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm, sub24Prot_p2b_euc2Prod_sub]
    calc ‖euc2ProdToEuc4 (u - w, v - v')‖
        ≤ ‖u - w‖ + ‖v - v'‖ := sub24Prot_p2b_norm_euc2Prod_le _ _
      _ = dist u w + dist v v' := by rw [dist_eq_norm, dist_eq_norm]
      _ ≤ δ_u + 2 * ε := add_le_add hduw hdv
      _ < r_inj := by linarith only [hδu_inj, hε_inj, hrinj0]
  -- Guard compactum `K_guard := Ψ '' (B_guard × closedBall 0 (1 + 2 * ε))` misses `K_img ∪ K_col`!
  have hBguard_sub_Wguard : ∀ q ∈ B_guard, ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε → (q, v) ∈ W_guard := by
    intro q hq v hv
    obtain ⟨v', hv'1, hdv⟩ := sub24Prot_p2b_radial_proj_unit_dist v (2 * ε) (by positivity) hv
    have hq_near : ∃ q' ∈ R_bdy, dist q q' ≤ η_g := by
      rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hqpos : 0 < ‖q‖ := by linarith only [h1]
        refine ⟨((1 / 4 : ℝ) * ‖q‖⁻¹) • q, Or.inl ?_, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hqpos.le)),
            mul_assoc, inv_mul_cancel₀ hqpos.ne', mul_one]
        · rw [dist_eq_norm, show q - ((1 / 4 : ℝ) * ‖q‖⁻¹) • q = (1 - (1 / 4 : ℝ) * ‖q‖⁻¹) • q by module,
            norm_smul, Real.norm_of_nonneg (by
              have : (1 / 4 : ℝ) * ‖q‖⁻¹ ≤ 1 := by
                rw [mul_inv_le_iff₀ hqpos]; linarith only [h1]
              linarith only [this]),
            sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hqpos.ne', mul_one]
          linarith only [h2]
      · have hqpos : 0 < ‖q‖ := by linarith only [h1, hηg_le_256]
        refine ⟨((9 / 32 : ℝ) * ‖q‖⁻¹) • q, Or.inr ?_, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hqpos.le)),
            mul_assoc, inv_mul_cancel₀ hqpos.ne', mul_one]
        · rw [dist_eq_norm, show q - ((9 / 32 : ℝ) * ‖q‖⁻¹) • q = -((9 / 32 : ℝ) * ‖q‖⁻¹ - 1) • q by module,
            norm_smul, norm_neg, Real.norm_of_nonneg (by
              have : (1 : ℝ) ≤ (9 / 32 : ℝ) * ‖q‖⁻¹ := by
                rw [le_mul_inv_iff₀ hqpos]; linarith only [h2]
              linarith only [this]),
            sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hqpos.ne', mul_one]
          linarith only [h1]
    obtain ⟨q', hq'R, hdq⟩ := hq_near
    refine hηg0_sub (Metric.mem_thickening_iff.mpr ⟨(q', v'), ⟨hq'R, mem_closedBall_zero_iff.mpr hv'1⟩, ?_⟩)
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_le_of_lt hdq (by linarith only [hηg_le_g0, hηg0]),
      lt_of_le_of_lt hdv (by linarith only [hε_g0, hηg0])⟩
  let K_guard : Set M := Ψ '' (euc2ProdToEuc4 '' (B_guard ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε)))
  have hKguard_cl : IsClosed K_guard := by
    have hCpt : IsCompact (euc2ProdToEuc4 '' (B_guard ×ˢ Metric.closedBall (0 : Euc 2) (1 + 2 * ε))) :=
      (hBguard_cpt.prod (isCompact_closedBall (0 : Euc 2) (1 + 2 * ε))).image euc2ProdToEuc4CLM.continuous
    refine (hCpt.image_of_continuousOn (hΨ_cd.continuousOn.mono ?_)).isClosed
    rintro _ ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩
    exact (hBguard_sub_Wguard q hq v (mem_closedBall_zero_iff.mp hv)).1
  have hKguard_disj_img : Disjoint K_img K_guard := by
    rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩, rfl⟩
    exact (hBguard_sub_Wguard q hq v (mem_closedBall_zero_iff.mp hv)).2 (Or.inl hy)
  have hKguard_disj_col : Disjoint K_col K_guard := by
    rw [Set.disjoint_left]; rintro y hy ⟨_, ⟨⟨q, v⟩, ⟨hq, hv⟩, rfl⟩, rfl⟩
    exact (hBguard_sub_Wguard q hq v (mem_closedBall_zero_iff.mp hv)).2 (Or.inr hy)
  -- Step 6: Smooth transversality re-smoothing on `A` preserving `K_cur ∪ K_guard`!
  let g : Euc 2 → M := fun q => Ψ (euc2ProdToEuc4 (q, 0))
  let U_g : Set (Euc 2) := (fun q : Euc 2 => euc2ProdToEuc4 (q, 0)) ⁻¹' U_Ψ
  have hUg_open : IsOpen U_g :=
    hUΨ_open.preimage (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  have hg_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g U_g :=
    hΨ_cd.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffOn
      fun _ hq => hq
  have hA_sub_Ug : A ⊆ U_g := fun q hq =>
    (hCth_sub_Wok q (Metric.self_subset_cthickening A hq) 0 (by simp; positivity)).1
  obtain ⟨B_tr, surf_tr, hsurf_sm, hsurf_cov⟩ :=
    r2b_chart_local_transv_cover hUg_open hA_cpt hA_sub_Ug hg_cd
  let Q_core : Set M := g '' A
  have hQcore_cl : IsClosed Q_core :=
    (hA_cpt.image_of_continuousOn (hg_cd.continuousOn.mono hA_sub_Ug)).isClosed
  have hΦ'_disj_Q : Disjoint (Φ_col '' Metric.thickening ρ' parabLensBdry4D) Q_core := by
    rw [Set.disjoint_left]; rintro y hy ⟨q, hq, rfl⟩
    exact (hCth_sub_Wok q (Metric.self_subset_cthickening A hq) 0 (by simp; positivity)).2.2
      (Or.inr (Set.image_mono hth'_sub hy))
  obtain ⟨f_sm, U_f, hUf_open, hLens_Uf, hf_cd, hf_sm_bdry, hf_sm_disj, hf_sm_shell, hf_sm_tr, -⟩ :=
    s32c_resmooth_transv_on_lens P.continuous_r hc hL hcL hη_lip (hKcur_cl.union hKguard_cl)
      hρ'0 hρ'1
      (hΦ_sm.mono (hth'_sub.trans hcth_sub))
      (hΦ_inj.mono (hth'_sub.trans hcth_sub))
      (fun z hz => hΦ_bij z (hcth_sub (hth'_sub hz)))
      (Disjoint.union_right (hKcol_disj_K.mono_left (Set.image_mono hth'_sub))
        (hKguard_disj_col.mono_left (Set.image_mono hth'_sub)))
      (fun y hy => hΦ_shell y (Set.image_mono (hth'_sub.trans hcth_sub) hy))
      hf_cont hf_bdry
      (Disjoint.union_right hf_disj_K hKguard_disj_img)
      hf_shell
      zero_lt_one hQcore_cl hΦ'_disj_Q hsurf_sm
  -- Step 7: Instantiate fixed cap `D_0` at `(q₀, 1 + ε)` and slide to any `x ∈ interior A`!
  obtain ⟨D_0, hD0_bdy, hD0_avoid_ext, hD0_shell⟩ := hDtor ε hε0 hε_tor
  have hD0_bdy_Ψ : ∀ z : BoundaryS1, D_0 (boundaryS1ToD2 z) = Ψ (euc2ProdToEuc4 (q₀, (1 + ε) • z.1)) :=
    fun z => by
      rw [hD0_bdy z, hγ_chord 0 ((1 + ε) • z.1)]
      have h0 : (1 - ((0 : unitInterval) : ℝ)) * (17 / 64) + ((0 : unitInterval) : ℝ) * (1 / 4) = 17 / 64 := by
        norm_num
      rw [h0]
  have hD0_avoid : Disjoint (Set.range D_0) (K_cur ∪ Ψ '' (euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2))) := by
    refine hD0_avoid_ext.mono_right ?_
    rintro y (hKc | ⟨_, ⟨⟨q, v⟩, ⟨⟨h1, h2⟩, hv⟩, rfl⟩, rfl⟩)
    · exact hKcur_sub_ext hKc
    · exact Or.inr (hTor_sub_S1 ⟨_, sub24Prot_torusChordMap_mem_modelPunc h1 (by linarith only [h2])
        (mem_closedBall_zero_iff.mp hv), rfl⟩)
  -- Step 8: Single-chart guarded transverse push-down on `Ψ_neck`!
  obtain ⟨f', hf'_cont, hf'_bdry, hf'_disj, hf'_shell⟩ :=
    s32c_single_chart_pushdown_with_u_guard hUΨ_open hΨ_cd hΨ_bij
      hA_cpt hA_ne hA_sub_full hFull_sdiff hδu0 hε0
      (by rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact (hCth_sub_Wok u hu v (mem_closedBall_zero_iff.mp hv)).1)
      (hrinj.mono hFull_sub_inj)
      hUf_open hLens_Uf hf_cd
      (hf_sm_disj.mono_right Set.subset_union_left)
      (U_shell := U_shell)
      (by rintro _ ⟨p, hp, rfl⟩; exact hf_sm_shell p hp)
      (by
        rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ hK
        exact (hCth_sub_Wok u hu v (mem_closedBall_zero_iff.mp hv)).2.2 (Or.inl hK))
      (by
        rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
        exact (hCth_sub_Wok u hu v (mem_closedBall_zero_iff.mp hv)).2.1)
      (fun p hp u hu v hv hEq =>
        Set.disjoint_left.mp (hf_sm_disj.mono_right Set.subset_union_right) ⟨p, hp, rfl⟩
          ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨hu, mem_closedBall_zero_iff.mpr hv⟩, rfl⟩, hEq.symm⟩)
      (by
        rw [Set.disjoint_left]; rintro y ⟨p, hp, rfl⟩ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, hEq⟩
        have hcol : f_sm p ∈ K_col := by
          rw [hf_sm_bdry p hp]
          exact ⟨_, Metric.self_subset_cthickening parabLensBdry4D ⟨by simp, by simp, hp.1, hp.2⟩, rfl⟩
        rw [← hEq] at hcol
        exact (hCth_sub_Wok u hu v (mem_closedBall_zero_iff.mp hv)).2.2 (Or.inr hcol))
      (fun p hp x hx hfx => by
        have hx1_lt : 1 / 4 + η_g / 2 < ‖x‖ := lt_of_le_of_ne hx.1 fun hEq =>
          Set.disjoint_left.mp (hf_sm_disj.mono_right Set.subset_union_right) ⟨p, hp, rfl⟩
            ⟨euc2ProdToEuc4 (x, 0), ⟨(x, 0), ⟨Or.inl ⟨by linarith only [hEq, hηg_pos], by linarith only [hEq, hηg_pos]⟩,
              mem_closedBall_zero_iff.mpr (by simp; positivity)⟩, rfl⟩, hfx.symm⟩
        have hx2_lt : ‖x‖ < 9 / 32 - η_g / 2 := lt_of_le_of_ne hx.2 fun hEq =>
          Set.disjoint_left.mp (hf_sm_disj.mono_right Set.subset_union_right) ⟨p, hp, rfl⟩
            ⟨euc2ProdToEuc4 (x, 0), ⟨(x, 0), ⟨Or.inr ⟨by linarith only [hEq, hηg_pos], by linarith only [hEq, hηg_pos]⟩,
              mem_closedBall_zero_iff.mpr (by simp; positivity)⟩, rfl⟩, hfx.symm⟩
        exact mem_interior.mpr
          ⟨{q : Euc 2 | 1 / 4 + η_g / 2 < ‖q‖ ∧ ‖q‖ < 9 / 32 - η_g / 2},
           fun _ hq => ⟨hq.1.le, hq.2.le⟩,
           (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const),
           ⟨hx1_lt, hx2_lt⟩⟩)
      (fun p hp x hx hfx =>
        hsurf_cov f_sm p (hf_sm_tr p hp ⟨x, hx, hfx.symm⟩) x hx)
      (fun x hxInt => by
        have hxA : x ∈ A := interior_subset hxInt
        obtain ⟨α, hα0, hα1, hαA⟩ :=
          sub24Prot_annulus_path_to_center (r_mid := 17 / 64)
            (by linarith only [hηg_pos] : 0 < 1 / 4 + η_g / 2)
            (by linarith only [hηg_le_256]) (by linarith only [hηg_le_256]) hxA.1 hxA.2
        have hTube_pt : ∀ (t : unitInterval) (z : BoundaryS1),
            euc2ProdToEuc4 (α t, (1 + ε) • z.1) ∈ U_Ψ ∧
            Ψ (euc2ProdToEuc4 (α t, (1 + ε) • z.1)) ∉ K_cur ∪ Ψ '' (euc2ProdToEuc4 '' (A_full ×ˢ ClosedD2)) ∧
            Ψ (euc2ProdToEuc4 (α t, (1 + ε) • z.1)) ∈ U_shell := fun t z => by
          have hv_norm : ‖(1 + ε) • z.1‖ = 1 + ε := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith only [hε0]), norm_eq_one_of_boundaryS1 z, mul_one]
          have hwok := hCth_sub_Wok (α t) (Metric.self_subset_cthickening A (hαA t))
            ((1 + ε) • z.1) (by linarith only [hv_norm, hε0])
          refine ⟨hwok.1, fun hBad => hBad.elim (fun hK => hwok.2.2 (Or.inl hK)) ?_, hwok.2.1⟩
          rintro ⟨_, ⟨⟨q', v'⟩, ⟨hq'F, hv'⟩, rfl⟩, hEq⟩
          have h1 := hFull_sub_inj ⟨(q', v'), ⟨Or.inl hq'F, mem_closedBall_zero_iff.mpr
            (by linarith only [mem_closedBall_zero_iff.mp hv', hε0])⟩, rfl⟩
          have h2 := hFull_sub_inj ⟨(α t, (1 + ε) • z.1),
            ⟨Or.inr (Metric.self_subset_cthickening A (hαA t)),
             mem_closedBall_zero_iff.mpr (by linarith only [hv_norm, hε0])⟩, rfl⟩
          have hpeq := hrinj h1 h2 hEq
          have hveq : v' = (1 + ε) • z.1 := by
            simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun p => (euc4ToEuc2Prod p).2) hpeq
          have hv'1 := mem_closedBall_zero_iff.mp hv'
          rw [hveq, hv_norm] at hv'1
          linarith only [hv'1, hε0]
        let H_slide : C(unitInterval × BoundaryS1, M) :=
          ⟨fun p => Ψ (euc2ProdToEuc4 (α p.1, (1 + ε) • p.2.1)),
           hΨ_cd.continuousOn.comp_continuous
             (euc2ProdToEuc4CLM.continuous.comp
               ((α.continuous.comp continuous_fst).prodMk
                 ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε))))
             fun p => (hTube_pt p.1 p.2).1⟩
        let γ₀ : C(BoundaryS1, M) :=
          ⟨fun z => Ψ (euc2ProdToEuc4 (x, (1 + ε) • z.1)),
           (H_slide.continuous.comp (continuous_const.prodMk continuous_id)).congr fun z => by
             change Ψ (euc2ProdToEuc4 (α 0, (1 + ε) • z.1)) = _; rw [hα0]⟩
        obtain ⟨D_mer, hDmer_bdy, hDmer_sub⟩ :=
          SwarmV5.swarm_glue_disc_and_boundary_homotopy D_0 γ₀ H_slide
            (fun z => by change Ψ (euc2ProdToEuc4 (α 0, (1 + ε) • z.1)) = _; rw [hα0]; rfl)
            (fun z => by change Ψ (euc2ProdToEuc4 (α 1, (1 + ε) • z.1)) = _; rw [hα1, ← hD0_bdy_Ψ z])
        refine ⟨D_mer, hDmer_bdy, ?_, ?_⟩
        · rw [Set.disjoint_left]; rintro _ ⟨w, rfl⟩ hBad
          rcases hDmer_sub w with hD | ⟨⟨t, z⟩, hEq⟩
          · exact Set.disjoint_left.mp hD0_avoid hD hBad
          · rw [← hEq] at hBad; exact (hTube_pt t z).2.1 hBad
        · rintro _ ⟨w, rfl⟩
          rcases hDmer_sub w with hD | ⟨⟨t, z⟩, hEq⟩
          · exact hD0_shell hD
          · rw [← hEq]; exact (hTube_pt t z).2.2)
  refine ⟨f', hf'_cont, fun p hp => (hf'_bdry p hp).trans (hf_sm_bdry p hp), ?_,
    fun p hp => hf'_shell ⟨p, hp, rfl⟩⟩
  rw [Set.disjoint_left]
  rintro y hy (hKc | ⟨z, hz, rfl⟩)
  · exact Set.disjoint_left.mp hf'_disj hy (Or.inl hKc)
  · by_cases h932 : z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 9 / 32
    · obtain ⟨hqlo, hvle⟩ := sub24Prot_p2b_modelPunc_chord_bounds hz h932.1
      have hqA : (euc4ToEuc2Prod (torusChordInv z)).1 ∈ A_full := ⟨hqlo, h932.2.le⟩
      have hEq : Ψ (torusChordInv z) = (S1.t k).torusMap j z := by
        dsimp only [Ψ]; rw [torusChordMap_torusChordInv h932.1]
      exact Set.disjoint_left.mp hf'_disj hy (Or.inr
        ⟨torusChordInv z, ⟨euc4ToEuc2Prod (torusChordInv z),
          ⟨hqA, mem_closedBall_zero_iff.mpr hvle⟩, euc2ProdToEuc4_euc4ToEuc2Prod _⟩, hEq⟩)
    · exact Set.disjoint_left.mp hf'_disj hy (Or.inl (hSec_sub_Kcur ⟨z, ⟨hz, h932⟩, rfl⟩))

end Pass2BSingleParTorus

/-! ## Section 3: Full Pass-2B Driver & `S24CStepCClearedFills` / `Extra05Round1SeparatedCapsV2` -/

section Pass2BFullDriver

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1800000 in
/-- **Single-Lens Pass 2B (`sub24Prot_pass2B_clear_all_parTorus`)**:
Takes Pass 2A's `f₂` (`< 7/20 * R`, avoiding `s24cBaseObs Qv (1/256) ∪ s24cLocalFillUnion S1 ∪
⋃ l, S1.B.swarmRetainedBase S1.ρ l`) and clears ALL `.parallelTorus` Stage-1 tori across every
label inside `< 2/5 * R`, yielding full `s24cStage1Obs Qv hLift S1 (sub24NarrowClosedShellUnionC Qv (1 / 512))`
avoidance! -/
theorem sub24Prot_pass2B_clear_all_parTorus
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε_s1 : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε_s1 Z_extra S1)
    (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (hCL : V0Stage1ClosedLocalFillClear S1)
    (hHalfway : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (G_all : ∀ l : Qv.Q.S.κ, Sub24Pass2ANarrowGuardData Qv hLift S1 (1 / 256) l (sph l).x_hit.1 (Set.range (sph l).sphere.core))
    (hPar_disj_Dnar : ∀ k (j : Fin (S1.C k).g), S1.isParTorus k j →
      Disjoint (G_all k).D_nar.disc (Metric.closedBall ((S1.C k).u j) ((S1.δ k).1 j)))
    {p₀ : M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_disj : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv)))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀))
    {f₂ : Euc 2 → M}
    (hf₂_cont : ContinuousOn f₂ parabLens2D)
    (hf₂_bdry : ∀ p ∈ parabLensBdry2D, f₂ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf₂_disj : Disjoint (f₂ '' parabLens2D)
      (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv (1 / 256)) ∪
        s24cLocalFillUnion S1 ∪
        ⋃ l : Qv.Q.S.κ, S1.B.swarmRetainedBase S1.ρ l))
    (hf₂_shell : ∀ p ∈ parabLens2D,
      dist (r p₀) (r (f₂ p)) < (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) :
    ∃ f₃ : Euc 2 → M,
      ContinuousOn f₃ parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f₃ p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f₃ '' parabLens2D)
        (s24cStage1Obs Qv hLift S1 (sub24NarrowClosedShellUnionC Qv (1 / 512))) ∧
      (∀ p ∈ parabLens2D,
        dist (r p₀) (r (f₃ p)) < (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill (r p₀)) := by
  classical
  let R := extra05_r1SlabClearRadius η_fill (r p₀)
  have hR : 0 < R := (extra05_r1SlabClearRadius η_fill).pos (r p₀)
  let K_nar512 : Set M := sub24NarrowClosedShellUnionC Qv (1 / 512)
  have hK512_cl : IsClosed K_nar512 := sub24_narrowClosedShellUnionC_isClosed Qv (1 / 512) hFull.cornerChart_lf
  have hK512_sub256 : K_nar512 ⊆ sub24NarrowClosedShellUnionC Qv (1 / 256) :=
    sub24_narrowClosedShellUnionC_mono Qv (by norm_num)
  have hK512_subShell : K_nar512 ⊆ s24cParTorusShellUnion Qv :=
    sub24_narrowClosedShellUnionC_sub_shell Qv (1 / 512)
  have hK0_cl : IsClosed (s24cBaseObs Qv K_nar512 ∪ s24cLocalFillUnion S1) :=
    (s24cBaseObs_isClosed Qv hLift hFull hK512_cl).union (s24cLocalFillUnion_isClosed S1)
  let L_fin : Finset Qv.Q.S.κ := (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (2 / 5)).toFinset
  let PIdx := Σ k : Qv.Q.S.κ, Fin (S1.C k).g
  let S_par : Finset PIdx :=
    (L_fin.sigma fun k => (Finset.univ : Finset (Fin (S1.C k).g))).filter fun x => S1.isParTorus x.1 x.2
  have hRet_cl (m : Qv.Q.S.κ) : IsClosed (S1.B.swarmRetainedBase S1.ρ m) := by
    have hA_cpt := r2b_stage1_Aret_isCompact Qv hLift S1 m
    have hEq : S1.B.swarmRetainedBase S1.ρ m =
        (S1.B.base m).F (S1.ρ m) '' (euc2ProdToEuc4 ''
          ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C m).g, (S1.δ m).1 j ≤ ‖u - (S1.C m).u j‖} ×ˢ
            Metric.closedBall (0 : Euc 2) 1)) := by
      ext y; constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨handleToEuc4 p, ⟨(p.1.1, p.2.1), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, p.2.2⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨⟨u, v⟩, ⟨⟨hu1, huret⟩, hv⟩, rfl⟩, rfl⟩
        exact ⟨euc2ProdToEuc4 (u, v), ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨v, hv⟩), huret, rfl⟩, rfl⟩
    rw [hEq]
    exact (((hA_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous).image
      (s24c_baseF_continuous S1 m)).isClosed
  have hTor_cl (x : PIdx) : IsClosed ((S1.t x.1).torusMap x.2 '' modelPuncturedTorus4D) :=
    (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
      (((S1.t x.1).htor_cd x.2).continuousOn.mono ((S1.t x.1).htor_dom x.2))).isClosed
  have hRet_sub_T (m : Qv.Q.S.κ) : S1.B.swarmRetainedBase S1.ρ m ⊆ (S1.T m).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq m]; exact Set.subset_union_left
  have hTor_sub_T (x : PIdx) :
      (S1.t x.1).torusMap x.2 '' modelPuncturedTorus4D ⊆ (S1.T x.1).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq x.1]
    exact (Set.subset_iUnion (fun j' => (S1.t x.1).torusMap j' '' modelPuncturedTorus4D) x.2).trans
      Set.subset_union_right
  have hTor_disj_ne (x₁ x₂ : PIdx) (hne : x₁ ≠ x₂) :
      Disjoint ((S1.t x₁.1).torusMap x₁.2 '' modelPuncturedTorus4D)
        ((S1.t x₂.1).torusMap x₂.2 '' modelPuncturedTorus4D) := by
    rcases x₁ with ⟨k₁, j₁⟩
    rcases x₂ with ⟨k₂, j₂⟩
    by_cases hk : k₁ = k₂
    · subst hk
      have hj : j₁ ≠ j₂ := fun h => hne (by subst h; rfl)
      exact (S1.t k₁).htor_pw hj
    · exact (S1.stage1_pw hk).mono (hTor_sub_T ⟨k₁, j₁⟩) (hTor_sub_T ⟨k₂, j₂⟩)
  have hBase512_sub256 : s24cBaseObs Qv K_nar512 ⊆ s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv (1 / 256)) := by
    rintro y ((h1 | h2) | h3)
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr (hK512_sub256 h3)
  have hBase512_subShell : s24cBaseObs Qv K_nar512 ⊆ s24cBaseObs Qv (s24cParTorusShellUnion Qv) := by
    rintro y ((h1 | h2) | h3)
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr (hK512_subShell h3)
  have hSph_disj_K0 (k : Qv.Q.S.κ) :
      Disjoint (Set.range (sph k).sphere.core) (s24cBaseObs Qv K_nar512 ∪ s24cLocalFillUnion S1) := by
    rw [Set.disjoint_left]; rintro y hy (((hV | hCr) | hP) | hloc)
    · exact Set.disjoint_left.mp (sph k).clear_stage4Obs hy hV
    · rcases Set.mem_iUnion.mp hCr with ⟨m, hm⟩
      exact Set.disjoint_left.mp ((sph k).clear_crescent m) hy hm
    · rcases Set.mem_iUnion.mp (hK512_subShell hP) with ⟨m, hm⟩
      exact Set.disjoint_left.mp ((sph k).clear_parTorusShell m) hy hm
    · rcases Set.mem_iUnion.mp hloc with ⟨m, hm⟩
      rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
      cases hk' : S1.kind m j with
      | parallelTorus => simp [hk'] at hj
      | localFill =>
        simp only [hk'] at hj
        have hnot : ¬ S1.isParTorus m j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk']
        exact Set.disjoint_left.mp ((sph k).clear_allLocalFill m j hnot) hy hj
  have hFirst_disj_K0 (x : PIdx) (hpar : S1.isParTorus x.1 x.2) :
      ∀ q v : Euc 2, 1 / 4 ≤ ‖q‖ → ‖q‖ ≤ 9 / 32 → ‖v‖ ≤ 1 →
        (S1.t x.1).torusMap x.2 (torusChordMap (euc2ProdToEuc4 (q, v))) ∉
          s24cBaseObs Qv K_nar512 ∪ s24cLocalFillUnion S1 := fun q v hq1 hq2 hv hMem => by
    have hz_punc := sub24Prot_torusChordMap_mem_modelPunc hq1 (by linarith only [hq2]) hv
    obtain ⟨hcd, hinv⟩ := torusChordInv_torusChordMap (w := euc2ProdToEuc4 (q, v))
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hq2])
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hv])
    have hq_inv : (euc4ToEuc2Prod (torusChordInv (torusChordMap (euc2ProdToEuc4 (q, v))))).1 = q := by
      rw [hinv, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hKn_mem : ∃ K_n : Set M, Disjoint K_n (Z_extra ∪
        (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) ∪
        (⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
          Set.range (Qv.capSmooth m c).disc.framing)) ∧
        (S1.t x.1).torusMap x.2 (torusChordMap (euc2ProdToEuc4 (q, v))) ∈ K_n := by
      have hSp := hSplit x.1 x.2
      cases hk : S1.kind x.1 x.2 with
      | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
      | parallelTorus =>
        rw [hk] at hSp
        obtain ⟨K_n, _, hKn_disj, hKn_split⟩ := hSp
        exact ⟨K_n, hKn_disj, (hKn_split _ hz_punc).1 ⟨hcd, by rw [hq_inv]; linarith only [hq2]⟩⟩
    rcases hMem with (((((hW | hCol) | hCap) | hNS) | hCr) | h512) | hLoc
    · exact Set.disjoint_left.mp ((S1.t x.1).htor_K x.2) ⟨_, hz_punc, rfl⟩ hW
    · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
      by_cases hmx : m = x.1
      · subst hmx
        exact Set.disjoint_left.mp (S1.torus_own_collar x.1 x.2) ⟨_, hz_punc, rfl⟩ hm
      · exact Set.disjoint_left.mp (S1.torus_foreign_collar x.1 m (Ne.symm hmx) x.2) ⟨_, hz_punc, rfl⟩
          (Set.image_subset_range _ _ hm)
    · obtain ⟨K_n, hKn_disj, hIn⟩ := hKn_mem
      rcases Set.mem_iUnion.mp hCap with ⟨m, hA | hB⟩
      · rcases hA with ⟨pa, hpa⟩
        have hmem : (S1.t x.1).torusMap x.2 (torusChordMap (euc2ProdToEuc4 (q, v))) ∈
            outCaps.toF3S2.clean.carrierUnion :=
          Set.mem_iUnion.mpr ⟨m, Or.inl ⟨pa.1, ((outCaps.toF3S2.clean.capA m).disc.agrees_boundary pa).trans hpa⟩⟩
        exact Set.disjoint_left.mp hKn_disj hIn (Or.inl (Or.inl (hCar_sub hmem)))
      · rcases hB with ⟨pa, hpa⟩
        have hmem : (S1.t x.1).torusMap x.2 (torusChordMap (euc2ProdToEuc4 (q, v))) ∈
            outCaps.toF3S2.clean.carrierUnion :=
          Set.mem_iUnion.mpr ⟨m, Or.inr ⟨pa.1, ((outCaps.toF3S2.clean.capB m).disc.agrees_boundary pa).trans hpa⟩⟩
        exact Set.disjoint_left.mp hKn_disj hIn (Or.inl (Or.inl (hCar_sub hmem)))
    · obtain ⟨K_n, hKn_disj, hIn⟩ := hKn_mem
      exact Set.disjoint_left.mp hKn_disj hIn (Or.inl (Or.inr hNS))
    · obtain ⟨K_n, hKn_disj, hIn⟩ := hKn_mem
      exact Set.disjoint_left.mp hKn_disj hIn (Or.inl (Or.inl (hCresc_sub hCr)))
    · exact hHalfway.firstHalf_avoid_512 x.1 x.2 hpar _ hz_punc hcd (by rw [hq_inv]; exact hq2) h512
    · rcases Set.mem_iUnion.mp hLoc with ⟨m, hm⟩
      rcases Set.mem_iUnion.mp hm with ⟨j', hj'⟩
      cases hk' : S1.kind m j' with
      | parallelTorus => simp [hk'] at hj'
      | localFill =>
        simp only [hk'] at hj'
        have hnot : ¬ S1.isParTorus m j' := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk']
        by_cases hmx : m = x.1
        · subst hmx
          exact Set.disjoint_left.mp (hCL.hLoc_disj_own_parTor x.1 j' x.2 hnot hpar) hj' ⟨_, hz_punc, rfl⟩
        · exact Set.disjoint_left.mp (hCL.hLoc_disj_foreign_stage1 m j' x.1 hnot (Ne.symm hmx)) hj'
            (hTor_sub_T x ⟨_, hz_punc, rfl⟩)
  -- Helper: open first half `1/4 < ‖q‖ ≤ 9/32` misses own `S1.B.swarmRetainedBase S1.ρ k`!
  have hFirstOpen_disj_ownRet (x : PIdx) (hpar : S1.isParTorus x.1 x.2) :
      ∀ q v : Euc 2, 1 / 4 < ‖q‖ → ‖q‖ ≤ 9 / 32 → ‖v‖ ≤ 1 →
        (S1.t x.1).torusMap x.2 (torusChordMap (euc2ProdToEuc4 (q, v))) ∉ S1.B.swarmRetainedBase S1.ρ x.1 :=
    fun q v hq_gt hq_le hv hRet => by
      have hz_punc := sub24Prot_torusChordMap_mem_modelPunc hq_gt.le (by linarith only [hq_le]) hv
      have hinter : (S1.t x.1).torusMap x.2 (torusChordMap (euc2ProdToEuc4 (q, v))) ∈
          (S1.B.swarmRetainedBase S1.ρ x.1) ∩ ((S1.t x.1).torusMap x.2 '' modelPuncturedTorus4D) :=
        ⟨hRet, _, hz_punc, rfl⟩
      rw [P1ASeparatedBaseFamilies_piece_v5.swarmRetainedBase, (S1.t x.1).hbase_inter_torus x.2] at hinter
      rcases hinter with ⟨_, ⟨p, hpj, rfl⟩, hEq⟩
      obtain ⟨b_q, hb_q⟩ := hHalfway.outer_collar_eq x.1 x.2 hpar
      have hδpos : 0 < (S1.δ x.1).1 x.2 := (S1.C x.1).size_pos (S1.δ x.1) x.2
      let s_u : Euc 2 := ((S1.δ x.1).1 x.2)⁻¹ • (p.1.1 - (S1.C x.1).u x.2)
      have hs_norm : ‖s_u‖ = 1 := by
        dsimp only [s_u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδpos.le), hpj,
          inv_mul_cancel₀ hδpos.ne']
      let q_s : Euc 2 := (1 / 4 : ℝ) • tgReflX2D b_q s_u
      have hqs_norm : ‖q_s‖ = 1 / 4 := by
        dsimp only [q_s]
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), tgReflX2D_norm, hs_norm, mul_one]
      have hneck_s : swarmNeckU b_q q_s = s_u := by
        unfold swarmNeckU
        rw [hqs_norm]; dsimp only [q_s]
        rw [map_smul, map_smul, tgReflX2D_invol, smul_smul]; norm_num
      have hu_s : (S1.C x.1).u x.2 + (S1.δ x.1).1 x.2 • swarmNeckU b_q q_s = p.1.1 := by
        rw [hneck_s]; dsimp only [s_u]
        rw [smul_smul, mul_inv_cancel₀ hδpos.ne', one_smul, add_sub_cancel]
      have hcol := hb_q q_s p.2.1 (by linarith only [hqs_norm]) (by linarith only [hqs_norm])
        (by linarith only [mem_closedBall_zero_iff.mp p.2.2])
      rw [hu_s] at hcol
      have htor_eq : (S1.t x.1).torusMap x.2 (torusChordMap (euc2ProdToEuc4 (q_s, p.2.1))) =
          (S1.t x.1).torusMap x.2 (torusChordMap (euc2ProdToEuc4 (q, v))) :=
        hcol.trans hEq
      have hqs_punc := sub24Prot_torusChordMap_mem_modelPunc hqs_norm.ge (by linarith only [hqs_norm])
        (mem_closedBall_zero_iff.mp p.2.2)
      have htc_eq := (S1.t x.1).htor_inj x.2 hqs_punc hz_punc htor_eq
      have hinv1 := (torusChordInv_torusChordMap (w := euc2ProdToEuc4 (q_s, p.2.1))
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hqs_norm])
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [mem_closedBall_zero_iff.mp p.2.2])).2
      have hinv2 := (torusChordInv_torusChordMap (w := euc2ProdToEuc4 (q, v))
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hq_le])
        (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hv])).2
      have hqe : q_s = q := by
        have := congrArg (fun z => (euc4ToEuc2Prod (torusChordInv z)).1) htc_eq
        simpa [hinv1, hinv2, euc4ToEuc2Prod_euc2ProdToEuc4] using this
      rw [← hqe, hqs_norm] at hq_gt
      exact lt_irrefl _ hq_gt
  -- Main `Finset.induction_on` over `s ⊆ S_par`!
  have hInd : ∀ s : Finset PIdx, s ⊆ S_par →
      ∃ f : Euc 2 → M,
        ContinuousOn f parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        Disjoint (f '' parabLens2D)
          ((s24cBaseObs Qv K_nar512 ∪ s24cLocalFillUnion S1) ∪
            (⋃ m ∈ L_fin, S1.B.swarmRetainedBase S1.ρ m) ∪
            (⋃ x ∈ s, (S1.t x.1).torusMap x.2 '' modelPuncturedTorus4D) ∪
            (⋃ x ∈ S_par \ s, sub24ProtParTorusSecondPiece S1 x.1 x.2)) ∧
        (∀ x ∈ S_par \ s, ∀ y ∈ f '' parabLens2D ∩ ((S1.t x.1).torusMap x.2 '' modelPuncturedTorus4D),
          dist (r p₀) (r y) < (7 / 20 : ℝ) * R) ∧
        (∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < (2 / 5 : ℝ) * R) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f₂, hf₂_cont, hf₂_bdry, ?_, fun x _ y hy => ?_, fun p hp => ?_⟩
      · rw [Set.disjoint_left]; rintro y hy ((((hB | hL) | hR') | hD) | hSec)
        · exact Set.disjoint_left.mp hf₂_disj hy (Or.inl (Or.inl (hBase512_sub256 hB)))
        · exact Set.disjoint_left.mp hf₂_disj hy (Or.inl (Or.inr hL))
        · rcases Set.mem_iUnion₂.mp hR' with ⟨m, _, hm⟩
          exact Set.disjoint_left.mp hf₂_disj hy (Or.inr (Set.mem_iUnion.mpr ⟨m, hm⟩))
        · simp at hD
        · rcases Set.mem_iUnion₂.mp hSec with ⟨x, hx, hyx⟩
          have hxP : S1.isParTorus x.1 x.2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
          exact Set.disjoint_left.mp hf₂_disj hy
            (Or.inl (Or.inl (Or.inr (sub24ProtParTorusSecondPiece_subset_narrow256 S1 hClear hSplit hHalfway x.1 x.2 hxP hyx))))
      · rcases hy.1 with ⟨p, hp, rfl⟩; exact hf₂_shell p hp
      · exact (hf₂_shell p hp).trans (by dsimp only [R]; linarith only [hR])
    | @insert x s hx_not ih =>
      intro hsub
      have hxS : x ∈ S_par := hsub (Finset.mem_insert_self x s)
      have hsS : s ⊆ S_par := fun y hy => hsub (Finset.mem_insert_of_mem hy)
      have hx_par : S1.isParTorus x.1 x.2 := (Finset.mem_filter.mp hxS).2
      have hx_L : x.1 ∈ L_fin := (Finset.mem_sigma.mp (Finset.mem_filter.mp hxS).1).1
      obtain ⟨f, hf_c, hf_b, hf_d, hf_far, hf_s⟩ := ih hsS
      by_cases hAlready : Disjoint (f '' parabLens2D) ((S1.t x.1).torusMap x.2 '' modelPuncturedTorus4D)
      · refine ⟨f, hf_c, hf_b, ?_, fun x' hx' => hf_far x' (by
            have h := Finset.mem_sdiff.mp hx'
            exact Finset.mem_sdiff.mpr ⟨h.1, fun h1 => h.2 (Finset.mem_insert_of_mem h1)⟩), hf_s⟩
        rw [Set.disjoint_left]; rintro y hy ((((hB | hL) | hR') | hD) | hSec)
        · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inl (Or.inl (Or.inl hB))))
        · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inl (Or.inl (Or.inr hL))))
        · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inl (Or.inr hR')))
        · rcases Set.mem_iUnion₂.mp hD with ⟨x', hx', hyx'⟩
          rcases Finset.mem_insert.mp hx' with rfl | hx's
          · exact Set.disjoint_left.mp hAlready hy hyx'
          · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨x', hx's, hyx'⟩)))
        · rcases Set.mem_iUnion₂.mp hSec with ⟨x', hx', hyx'⟩
          have h := Finset.mem_sdiff.mp hx'
          exact Set.disjoint_left.mp hf_d hy
            (Or.inr (Set.mem_iUnion₂.mpr ⟨x', Finset.mem_sdiff.mpr ⟨h.1, fun h1 => h.2 (Finset.mem_insert_of_mem h1)⟩, hyx'⟩))
      · obtain ⟨y₁, hy₁_f, hy₁_T⟩ := Set.not_disjoint_iff.mp hAlready
        have hSh := sub24Prot_pass2B_shell_35_to_40 Qv hLift S1 sph x.1 (hTor_sub_T x hy₁_T)
          (hf_far x (Finset.mem_sdiff.mpr ⟨hxS, hx_not⟩) y₁ ⟨hy₁_f, hy₁_T⟩)
        let K_far : Set M :=
          (⋃ x' ∈ S_par \ insert x s, (S1.t x'.1).torusMap x'.2 '' modelPuncturedTorus4D) ∩
            {y : M | (7 / 20 : ℝ) * R ≤ dist (r p₀) (r y)}
        let K_cur : Set M :=
          (s24cBaseObs Qv K_nar512 ∪ s24cLocalFillUnion S1) ∪
            (⋃ m ∈ L_fin, S1.B.swarmRetainedBase S1.ρ m) ∪
            (⋃ x' ∈ s, (S1.t x'.1).torusMap x'.2 '' modelPuncturedTorus4D) ∪
            (⋃ x' ∈ S_par \ s, sub24ProtParTorusSecondPiece S1 x'.1 x'.2) ∪
            K_far
        let K_ext : Set M :=
          (s24cBaseObs Qv K_nar512 ∪ s24cLocalFillUnion S1) ∪
            (⋃ m ∈ L_fin.erase x.1, (S1.T m).stage.toThickened.thickening)
        have hKcur_cl : IsClosed K_cur :=
          (((hK0_cl.union (L_fin.finite_toSet.isClosed_biUnion fun m _ => hRet_cl m)).union
            (s.finite_toSet.isClosed_biUnion fun x' _ => hTor_cl x')).union
            ((S_par \ s).finite_toSet.isClosed_biUnion fun x' _ => sub24ProtParTorusSecondPiece_isClosed S1 x'.1 x'.2)).union
            (((S_par \ insert x s).finite_toSet.isClosed_biUnion fun x' _ => hTor_cl x').inter
              (isClosed_le continuous_const (continuous_const.dist P.continuous_r)))
        have hKext_cl : IsClosed K_ext :=
          hK0_cl.union ((L_fin.erase x.1).finite_toSet.isClosed_biUnion fun m _ => sub24Prot_p2b_stage1T_isClosed S1 m)
        have hKcur_sub_ext : K_cur ⊆ K_ext ∪ (S1.T x.1).stage.toThickened.thickening := by
          rintro y ((((h0 | hR') | hS') | hSec) | hF)
          · exact Or.inl (Or.inl h0)
          · rcases Set.mem_iUnion₂.mp hR' with ⟨m, hmL, hym⟩
            by_cases hmx : m = x.1
            · exact Or.inr (hmx ▸ hRet_sub_T m hym)
            · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, Finset.mem_erase.mpr ⟨hmx, hmL⟩, hRet_sub_T m hym⟩))
          · rcases Set.mem_iUnion₂.mp hS' with ⟨x', hx's, hyx'⟩
            have hx'L : x'.1 ∈ L_fin := (Finset.mem_sigma.mp (Finset.mem_filter.mp (hsS hx's)).1).1
            by_cases hmx : x'.1 = x.1
            · exact Or.inr (hmx ▸ hTor_sub_T x' hyx')
            · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨x'.1, Finset.mem_erase.mpr ⟨hmx, hx'L⟩, hTor_sub_T x' hyx'⟩))
          · rcases Set.mem_iUnion₂.mp hSec with ⟨x', hx', hyx'⟩
            have hx'L : x'.1 ∈ L_fin := (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx').1).1).1
            have hyT := hTor_sub_T x' (sub24ProtParTorusSecondPiece_subset_torus S1 x'.1 x'.2 hyx')
            by_cases hmx : x'.1 = x.1
            · exact Or.inr (hmx ▸ hyT)
            · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨x'.1, Finset.mem_erase.mpr ⟨hmx, hx'L⟩, hyT⟩))
          · rcases Set.mem_iUnion₂.mp hF.1 with ⟨x', hx', hyx'⟩
            have hx'L : x'.1 ∈ L_fin := (Finset.mem_sigma.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx').1).1).1
            by_cases hmx : x'.1 = x.1
            · exact Or.inr (hmx ▸ hTor_sub_T x' hyx')
            · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨x'.1, Finset.mem_erase.mpr ⟨hmx, hx'L⟩, hTor_sub_T x' hyx'⟩))
        have hKcur_disj_firstOpen : ∀ q v : Euc 2, 1 / 4 < ‖q‖ → ‖q‖ < 9 / 32 → ‖v‖ ≤ 1 →
            (S1.t x.1).torusMap x.2 (torusChordMap (euc2ProdToEuc4 (q, v))) ∉ K_cur := fun q v hq1 hq2 hv hMem => by
          have hz_punc := sub24Prot_torusChordMap_mem_modelPunc hq1.le (by linarith only [hq2]) hv
          have hy_tor : (S1.t x.1).torusMap x.2 (torusChordMap (euc2ProdToEuc4 (q, v))) ∈
              (S1.t x.1).torusMap x.2 '' modelPuncturedTorus4D := ⟨_, hz_punc, rfl⟩
          rcases hMem with ((((h0 | hR') | hS') | hSec) | hF)
          · exact hFirst_disj_K0 x hx_par q v hq1.le hq2.le hv h0
          · rcases Set.mem_iUnion₂.mp hR' with ⟨m, _, hym⟩
            by_cases hmx : m = x.1
            · subst hmx; exact hFirstOpen_disj_ownRet x hx_par q v hq1 hq2.le hv hym
            · exact Set.disjoint_left.mp (S1.stage1_pw (Ne.symm hmx)) (hTor_sub_T x hy_tor) (hRet_sub_T m hym)
          · rcases Set.mem_iUnion₂.mp hS' with ⟨x', hx's, hyx'⟩
            have hne : x' ≠ x := fun h => hx_not (h ▸ hx's)
            exact Set.disjoint_left.mp (hTor_disj_ne x' x hne) hyx' hy_tor
          · rcases Set.mem_iUnion₂.mp hSec with ⟨x', _, hyx'⟩
            by_cases heq : x' = x
            · subst heq
              rcases hyx' with ⟨z', ⟨hz', hnot932⟩, hEqz⟩
              have hz_eq := (S1.t x'.1).htor_inj x'.2 hz' hz_punc hEqz
              rw [hz_eq] at hnot932
              obtain ⟨hcd, hinv⟩ := torusChordInv_torusChordMap (w := euc2ProdToEuc4 (q, v))
                (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hq2])
                (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hv])
              exact hnot932 ⟨hcd, by rw [hinv, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hq2⟩
            · exact Set.disjoint_left.mp (hTor_disj_ne x' x heq)
                (sub24ProtParTorusSecondPiece_subset_torus S1 x'.1 x'.2 hyx') hy_tor
          · rcases Set.mem_iUnion₂.mp hF.1 with ⟨x', hx', hyx'⟩
            have hne : x' ≠ x := fun h => (Finset.mem_sdiff.mp hx').2 (h ▸ Finset.mem_insert_self x s)
            exact Set.disjoint_left.mp (hTor_disj_ne x' x hne) hyx' hy_tor
        have hKext_disj_first : ∀ q v : Euc 2, 1 / 4 ≤ ‖q‖ → ‖q‖ ≤ 9 / 32 → ‖v‖ ≤ 1 →
            (S1.t x.1).torusMap x.2 (torusChordMap (euc2ProdToEuc4 (q, v))) ∉ K_ext := fun q v hq1 hq2 hv hMem => by
          rcases hMem with h0 | hFor
          · exact hFirst_disj_K0 x hx_par q v hq1 hq2 hv h0
          · rcases Set.mem_iUnion₂.mp hFor with ⟨m, hm, hym⟩
            have hmx : m ≠ x.1 := (Finset.mem_erase.mp hm).1
            exact Set.disjoint_left.mp (S1.stage1_pw hmx) hym
              (hTor_sub_T x ⟨_, sub24Prot_torusChordMap_mem_modelPunc hq1 (by linarith only [hq2]) hv, rfl⟩)
        have hKext_disj_sph : Disjoint (Set.range (sph x.1).sphere.core) K_ext := by
          rw [Set.disjoint_left]; rintro y hy (h0 | hFor)
          · exact Set.disjoint_left.mp (hSph_disj_K0 x.1) hy h0
          · rcases Set.mem_iUnion₂.mp hFor with ⟨m, hm, hym⟩
            have hmx : m ≠ x.1 := (Finset.mem_erase.mp hm).1
            rw [S1.stage1_thickening_eq m] at hym
            rcases hym with hRet | hTor
            · exact Set.disjoint_left.mp ((sph x.1).clear_foreignRetBase m hmx.symm) hy hRet
            · rcases Set.mem_iUnion.mp hTor with ⟨j', hj'⟩
              exact Set.disjoint_left.mp ((sph x.1).clear_stage1Tor m j') hy hj'
        have hKext_inter_ret : K_ext ∩ S1.B.swarmRetainedBase S1.ρ x.1 ⊆
            s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv (1 / 256)) ∪ s24cLocalFillAt S1 x.1 := by
          rintro y ⟨(hB | hL) | hFor, hyR⟩
          · exact Or.inl (hBase512_sub256 hB)
          · rcases Set.mem_iUnion.mp hL with ⟨m, hm⟩
            by_cases hmx : m = x.1
            · subst hmx; exact Or.inr hm
            · rcases Set.mem_iUnion.mp hm with ⟨j', hj'⟩
              cases hk' : S1.kind m j' with
              | parallelTorus => simp [hk'] at hj'
              | localFill =>
                simp only [hk'] at hj'
                have hnp : ¬ S1.isParTorus m j' := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk']
                exact False.elim (Set.disjoint_left.mp
                  (hCL.hLoc_disj_foreign_stage1 m j' x.1 hnp (Ne.symm hmx)) hj' (hRet_sub_T x.1 hyR))
          · rcases Set.mem_iUnion₂.mp hFor with ⟨m, hm, hym⟩
            have hmx : m ≠ x.1 := (Finset.mem_erase.mp hm).1
            exact False.elim (Set.disjoint_left.mp (S1.stage1_pw hmx) hym (hRet_sub_T x.1 hyR))
        have hΦ_disj_K : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
            (K_cur ∪ (S1.T x.1).stage.toThickened.thickening) := by
          rw [Set.disjoint_left]; rintro y hy (hKc | hTx)
          · rcases hKcur_sub_ext hKc with ((hB | hL) | hFor) | hTx'
            · exact Set.disjoint_left.mp hΦ_disj hy (Or.inl (Or.inl (hBase512_subShell hB)))
            · exact Set.disjoint_left.mp hΦ_disj hy (Or.inr hL)
            · rcases Set.mem_iUnion₂.mp hFor with ⟨m, _, hym⟩
              exact Set.disjoint_left.mp hΦ_disj hy (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hym⟩)))
            · exact Set.disjoint_left.mp hΦ_disj hy (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨x.1, hTx'⟩)))
          · exact Set.disjoint_left.mp hΦ_disj hy (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨x.1, hTx⟩)))
        have hf_disj_Kcur : Disjoint (f '' parabLens2D) K_cur := by
          rw [Set.disjoint_left]; rintro y hy ((((h0 | hR') | hS') | hSec) | hF)
          · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inl (Or.inl h0)))
          · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inl (Or.inr hR')))
          · exact Set.disjoint_left.mp hf_d hy (Or.inl (Or.inr hS'))
          · exact Set.disjoint_left.mp hf_d hy (Or.inr hSec)
          · rcases Set.mem_iUnion₂.mp hF.1 with ⟨x', hx', hyx'⟩
            have h := Finset.mem_sdiff.mp hx'
            have hlt := hf_far x' (Finset.mem_sdiff.mpr ⟨h.1, fun h1 => h.2 (Finset.mem_insert_of_mem h1)⟩)
              y ⟨hy, hyx'⟩
            have hge : (7 / 20 : ℝ) * R ≤ dist (r p₀) (r y) := hF.2
            linarith only [hlt, hge]
        obtain ⟨f', hf'_c, hf'_b, hf'_d, hf'_s⟩ :=
          sub24Prot_pass2B_parTorus_step Qv hLift outCaps probe hCar_sub hProbe_sub hCresc_sub
            S1 hClear hSplit hCL hHalfway x.1 x.2 hx_par (sph x.1) (G_all x.1)
            (hPar_disj_Dnar x.1 x.2 hx_par) p₀ hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_shell
            hSh.1 hSh.2 hKcur_cl hKext_cl hKcur_sub_ext
            (fun y hy => Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨x.1, hx_L, hy⟩)))))
            (fun y hy => Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxS, hx_not⟩, hy⟩)))
            hKcur_disj_firstOpen hKext_disj_first hKext_disj_sph hKext_inter_ret hΦ_disj_K
            hf_c hf_b hf_disj_Kcur hf_s
        refine ⟨f', hf'_c, hf'_b, ?_, fun x' hx' y hy => ?_, hf'_s⟩
        · rw [Set.disjoint_left]; rintro y hy (((h0 | hR') | hD) | hSec)
          · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h0)))))
          · exact Set.disjoint_left.mp hf'_d hy (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hR')))))
          · rcases Set.mem_iUnion₂.mp hD with ⟨x', hx', hyx'⟩
            rcases Finset.mem_insert.mp hx' with rfl | hx's
            · exact Set.disjoint_left.mp hf'_d hy (Or.inr hyx')
            · exact Set.disjoint_left.mp hf'_d hy
                (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨x', hx's, hyx'⟩)))))
          · rcases Set.mem_iUnion₂.mp hSec with ⟨x', hx', hyx'⟩
            have h := Finset.mem_sdiff.mp hx'
            exact Set.disjoint_left.mp hf'_d hy
              (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr
                ⟨x', Finset.mem_sdiff.mpr ⟨h.1, fun h1 => h.2 (Finset.mem_insert_of_mem h1)⟩, hyx'⟩))))
        · by_contra hge; push Not at hge
          exact Set.disjoint_left.mp hf'_d hy.1
            (Or.inl (Or.inr ⟨Set.mem_iUnion₂.mpr ⟨x', hx', hy.2⟩, hge⟩))
  obtain ⟨f₃, hf₃_c, hf₃_b, hf₃_d, _, hf₃_s⟩ := hInd S_par (Finset.Subset.refl _)
  refine ⟨f₃, hf₃_c, hf₃_b, ?_, hf₃_s⟩
  rw [Set.disjoint_left]
  rintro y hy ((hBase | hT) | hLoc)
  · exact Set.disjoint_left.mp hf₃_d hy (Or.inl (Or.inl (Or.inl (Or.inl hBase))))
  · rcases Set.mem_iUnion.mp hT with ⟨m, hm⟩
    rcases hy with ⟨p, hp, rfl⟩
    have hmL : m ∈ L_fin := (s24c_finite_stage1_in_shell Qv hLift S1 p₀ (2 / 5)).mem_toFinset.mpr
      ⟨f₃ p, Or.inl hm, (hf₃_s p hp).le⟩
    rw [S1.stage1_thickening_eq m] at hm
    rcases hm with hRet | hTor
    · exact Set.disjoint_left.mp hf₃_d ⟨p, hp, rfl⟩
        (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hmL, hRet⟩))))
    · rcases Set.mem_iUnion.mp hTor with ⟨j, hj⟩
      by_cases hpar : S1.isParTorus m j
      · have hxS : (⟨m, j⟩ : PIdx) ∈ S_par :=
          Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨hmL, Finset.mem_univ j⟩, hpar⟩
        exact Set.disjoint_left.mp hf₃_d ⟨p, hp, rfl⟩
          (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨⟨m, j⟩, hxS, hj⟩)))
      · have hb := cdx24_localFill_torus_sub_closedBall S1 m j hpar hj
        have hLocMem : f₃ p ∈ s24cLocalFillUnion S1 := by
          refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
          cases hk' : S1.kind m j with
          | parallelTorus => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk'] at hpar
          | localFill => exact hb
        exact Set.disjoint_left.mp hf₃_d ⟨p, hp, rfl⟩ (Or.inl (Or.inl (Or.inl (Or.inr hLocMem))))
  · exact Set.disjoint_left.mp hf₃_d hy (Or.inl (Or.inl (Or.inl (Or.inr hLoc))))

/-- **Family Wrapper of Pass 2B (`sub24Prot_pass2B_stepC_of_pass2A`)**:
Upgrades Pass 2A's family `f₂` directly into literal
`S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B (sub24NarrowClosedShellUnionC Qv (1 / 512))`! -/
theorem sub24Prot_pass2B_stepC_of_pass2A
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε_s1 : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε_s1 Z_extra S1)
    (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (hCL : V0Stage1ClosedLocalFillClear S1)
    (hHalfway : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (G_all : ∀ l : Qv.Q.S.κ, Sub24Pass2ANarrowGuardData Qv hLift S1 (1 / 256) l (sph l).x_hit.1 (Set.range (sph l).sphere.core))
    (hPar_disj_Dnar : ∀ k (j : Fin (S1.C k).g), S1.isParTorus k j →
      Disjoint (G_all k).D_nar.disc (Metric.closedBall ((S1.C k).u j) ((S1.δ k).1 j)))
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    (f₂ : B.Idx → Euc 2 → M)
    (hf₂_cont : ∀ i, ContinuousOn (f₂ i) parabLens2D)
    (hf₂_bdry : ∀ i p, p ∈ parabLensBdry2D →
      f₂ i p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf₂_disj : ∀ i, Disjoint (f₂ i '' parabLens2D)
      (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv (1 / 256)) ∪
        s24cLocalFillUnion S1 ∪
        ⋃ l : Qv.Q.S.κ, S1.B.swarmRetainedBase S1.ρ l))
    (hf₂_shell : ∀ i p, p ∈ parabLens2D →
      dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f₂ i p)) <
        (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill
          (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) :
    Nonempty (S24CStepCClearedFills η_fill Qv hLift outCaps S1 Z_slab C0 B
      (sub24NarrowClosedShellUnionC Qv (1 / 512))) := by
  have hEach : ∀ i : B.Idx, ∃ f : Euc 2 → M,
      ContinuousOn f parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f '' parabLens2D)
        (s24cStage1Obs Qv hLift S1 (sub24NarrowClosedShellUnionC Qv (1 / 512))) ∧
      (∀ p ∈ parabLens2D,
        dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f p)) <
          (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := fun i => by
    have hth_sub : Metric.thickening (B.ρ_c i) parabLensBdry4D ⊆
        Metric.thickening (B.ρ_hi i) parabLensBdry4D :=
      Metric.thickening_mono (B.hρc_lt_hi i).le _
    exact sub24Prot_pass2B_clear_all_parTorus Qv hLift hFull outCaps probe
      hCar_sub hProbe_sub hCresc_sub S1 hClear hSplit hCL hHalfway sph G_all hPar_disj_Dnar
      (B.hρc0 i) ((B.hρc_lt_hi i).trans (B.hρhi_lt i))
      ((B.hΦ_sm i).mono hth_sub) ((B.hΦ_inj i).mono hth_sub)
      (fun z hz => B.hΦ_bij i z (hth_sub hz))
      ((B.hCol_disj_stage1Obs i).mono_left (Set.image_mono hth_sub))
      (fun y hy => (B.hCol_shell i y (Set.image_mono hth_sub hy)).trans (by
        have hpos := (extra05_r1SlabClearRadius η_fill).pos
          (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))
        linarith only [hpos]))
      (hf₂_cont i) (hf₂_bdry i) (hf₂_disj i) (hf₂_shell i)
  choose f hf₁ hf₂ hf₃ hf₄ using hEach
  exact ⟨{ f_core := f, hf_cont := hf₁, hf_bdry := hf₂, hf_disj := hf₃, hf_shell := hf₄ }⟩

/-- **Exact Round-1 Separated Caps from Pass 2A + Pass 2B (`sub24Prot_exact_sep_of_pass2A`)**:
One-line composition of `sub24Prot_pass2B_stepC_of_pass2A` with
`Sub24_06B.sub24_exact_sep_of_narrowShellC_stepC` (`1 / 5120 ≤ 1 / 512`)! -/
theorem sub24Prot_exact_sep_of_pass2A
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε_s1 : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCar_sub : outCaps.toF3S2.clean.carrierUnion ⊆ Z_extra)
    (hProbe_sub : probe.Z_probe ⊆ Z_extra)
    (hCresc_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε_s1 Z_extra S1)
    (hSplit : V0Stage1NeckSplit516 Z_extra S1)
    (hCL : V0Stage1ClosedLocalFillClear S1)
    (hHalfway : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (sph : ∀ m : Qv.Q.S.κ, S24CRound1SphereOne Qv hLift S1 m ∅)
    (G_all : ∀ l : Qv.Q.S.κ, Sub24Pass2ANarrowGuardData Qv hLift S1 (1 / 256) l (sph l).x_hit.1 (Set.range (sph l).sphere.core))
    (hPar_disj_Dnar : ∀ k (j : Fin (S1.C k).g), S1.isParTorus k j →
      Disjoint (G_all k).D_nar.disc (Metric.closedBall ((S1.C k).u j) ((S1.δ k).1 j)))
    {Z_slab : Set M}
    (hZsl_cl : IsClosed Z_slab) (hZsl_disj : Disjoint Z_slab (extra05_bodyAndNeckSlabObs Qv))
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    (f₂ : B.Idx → Euc 2 → M)
    (hf₂_cont : ∀ i, ContinuousOn (f₂ i) parabLens2D)
    (hf₂_bdry : ∀ i p, p ∈ parabLensBdry2D →
      f₂ i p = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf₂_disj : ∀ i, Disjoint (f₂ i '' parabLens2D)
      (s24cBaseObs Qv (sub24NarrowClosedShellUnionC Qv (1 / 256)) ∪
        s24cLocalFillUnion S1 ∪
        ⋃ l : Qv.Q.S.κ, S1.B.swarmRetainedBase S1.ρ l))
    (hf₂_shell : ∀ i p, p ∈ parabLens2D →
      dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f₂ i p)) <
        (7 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill
          (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) :
    Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) := by
  obtain ⟨SC⟩ := sub24Prot_pass2B_stepC_of_pass2A Qv hLift hFull outCaps probe
    hCar_sub hProbe_sub hCresc_sub S1 hClear hSplit hCL hHalfway sph G_all hPar_disj_Dnar
    C0 B f₂ hf₂_cont hf₂_bdry hf₂_disj hf₂_shell
  exact sub24_exact_sep_of_narrowShellC_stepC hFull (extra05E_stage1Clear_mono_Z hCar_sub hClear)
    hZsl_cl hZsl_disj (by norm_num : (1 / 5120 : ℝ) ≤ 1 / 512) SC

end Pass2BFullDriver

#print axioms sub24Prot_pass2B_shell_35_to_40
#print axioms sub24Prot_pass2B_parTorus_step
#print axioms sub24Prot_pass2B_clear_all_parTorus
#print axioms sub24Prot_pass2B_stepC_of_pass2A
#print axioms sub24Prot_exact_sep_of_pass2A

end Poincare4DModern.Core
