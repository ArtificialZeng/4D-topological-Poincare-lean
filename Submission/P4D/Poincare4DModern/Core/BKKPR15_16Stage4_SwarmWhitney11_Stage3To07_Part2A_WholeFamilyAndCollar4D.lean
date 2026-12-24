import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney11_Stage3To07_Part1_PreFillAndSubdisc4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04H_ThinF_TwistedCharts4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_Close2_02_SmoothCollarAndCorner4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #2 Direct Seal (`04G + 04H_ThinF + 06C + 07 + 08 + 09B`), Part 2A:
# Foreign-Arc-Avoiding Whole Family, Clean Corner Charts, `04H_ThinF` Collar & Excision

Constructs the complete pre-Stage-3 geometric bundle `SwarmW11PreStage3Bundle A`:
1. **Section 1 — Core Parameter & Sub-Lens Geometry**:
   - `swarmW11_coreParam_zero`: `swarmW04GCoreParam r_e 0 = 0`.
   - `swarmW11_connected_subset_coreParam_ball`: any connected subset of
     `parabLensInt2D \ thickening (r_e / 2) parabLensBdry2D` containing `0` lies inside
     `swarmW04GCoreParam r_e '' Metric.ball 0 (3 / 8)`.
   - `swarmW11_lensInnerMap_sub_coreParam_ball` & `swarmW11_lensInnerMap_disj_corner`:
     places `lensInnerMap ε_lens '' closedBall 0 (1 + ε_lens² / 8)` strictly inside
     `swarmW04GCoreParam r_e '' ball 0 (3 / 8)` AND completely disjoint from the corner chart!
2. **Section 2 — Foreign-Guide-Avoiding `SwarmW04GWholeFamily`**:
   - `swarmW11_exists_wholeFamily_avoidForeignArcs`: enhances `04G`'s `SwarmW04GWholeFamily` by
     passing all nearby foreign Whitney guide arcs `D.sideArc l b` (`l ≠ k`) into the `curve`
     parameter of `exists_framed_whitney_disc_on_collar_band_margin_4d`, achieving literal
     `Disjoint ((F.W k).wCore '' parabLens2D) (F.D.image l)` for all `k ≠ l`!
3. **Section 3 — Pre-Stage-3 Bundle (`CF`, `F`, Clean Corner Charts `C_k`, `col`, `R`, `excision`, `D₀`)**:
   - Builds clean corner charts `C_k` (valid on ALL of `closedBall 0 4`, avoiding `CF.Z_fill`,
     foreign `F.W l`, and all other `A.F` double points!),
   - Calls `swarmW04H_thinF_exists_collarData_of_wholeFamily` with `r_cap k` strictly below
     `ε_c k / 64`, `r_env k / 4`, `δ_dp k / 2`, AND the sub-lens margin `r_lens k / 2`,
   - Builds `excision : P1ARelativeCollarExcision` via `close2_relativeCollarExcision`,
   - Builds the raw inner framed discs `D₀ k` matching `col.outerCollar k` on `{1/2 ≤ ‖p.1‖}`,
     injective on `{3/8 ≤ ‖p.1‖}`, satisfying `SwarmW04EDiscGP0 A (D₀ k)`, with EVERY self-dp,
     `A.F`-hit, `A.G`-hit, and foreign `F.W l`-hit strictly inside
     `lensInnerMap (ε_lens k) '' Metric.ball 0 (1 - (ε_lens k) ^ 2)`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Stage3MixedWhitneyArcs (stripLine endParam stripClock)
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Section 1: Core Parameter at Zero, Connectedness Pullback, & Sub-Lens Separation -/

section CoreParamAndSubLens

lemma swarmW11_coreParam_zero {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) :
    swarmW04GCoreParam r_e 0 = 0 := by
  obtain ⟨hα, _, hα₂, _, hδ0, hδ1, hε0, hε1, _⟩ := close2Params_pos hr hr4
  unfold swarmW04GCoreParam
  rw [smul_zero]
  have hrad0 : close2RadU 0 = 0 := by simp [close2RadU]
  rw [hrad0]
  unfold close2Psi2
  have hH0 : close2SlopeH 0 = 1 := by
    have h := close2SlopeH_mul_sub 0
    have hst1 : Real.smoothTransition (1 : ℝ) = 1 := Real.smoothTransition.one_of_one_le le_rfl
    have harg : (1 : ℝ) - 0 / 2 = 1 := by norm_num
    rw [harg, hst1] at h
    linarith
  have hS0 : close2SlopeS (close2Alpha r_e) 0 = 2 := by
    rw [close2SlopeS_eq_inner (by linarith : 2 * (0 : ℝ) ^ 2 ≤ 1 + close2Alpha r_e)]
    have harg : (2 : ℝ) * 0 ^ 2 = 0 := by norm_num
    rw [harg, hH0]; norm_num
  have hG0 : close2G0 0 = 1 / 2 := by
    unfold close2G0
    have harg : (1 : ℝ) - 0 ^ 2 = 1 := by norm_num
    rw [harg, Real.smoothTransition.one_of_one_le le_rfl]; norm_num
  have hpre0 : close2Psi2Pre (close2Alpha r_e) 0 = 0 := by
    ext i; fin_cases i
    · change close2Phi1 (close2Alpha r_e) 0 = 0
      exact close2Phi1_zero hα
    · change (1 - close2Phi1 (close2Alpha r_e) 0 ^ 2) +
          close2SlopeS (close2Alpha r_e) 0 * (0 - close2G0 0) = 0
      rw [close2Phi1_zero hα, hS0, hG0]; norm_num
  rw [hpre0]
  have hoc0 : close2OuterCompress (close2Alpha2 r_e) 0 = 0 :=
    close2OuterCompress_eq_self_of_le (by simp; linarith)
  rw [hoc0]
  ext i; fin_cases i
  · change Real.sqrt _ * (0 : Euc 2) 0 = 0; simp
  · change _ * (0 : Euc 2) 1 = 0; simp

lemma swarmW11_coreParam_ge_threeEighths_mem_thickening {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {u : Euc 2} (hu : (3 / 8 : ℝ) ≤ ‖u‖) :
    swarmW04GCoreParam r_e u ∈ Metric.thickening (r_e / 2) parabLensBdry2D := by
  have h12 : (3 / 16 : ℝ) ≤ ‖(1 / 2 : ℝ) • u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  obtain ⟨q, hq, hd⟩ := close2Psi2_mem_thickening hr hr4 (norm_close2RadU_quarter_ge h12)
  exact Metric.mem_thickening_iff.mpr ⟨q, hq, hd⟩

lemma swarmW11_isOpen_coreParam_image {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {U : Set (Euc 2)} (hU : IsOpen U) :
    IsOpen (swarmW04GCoreParam r_e '' U) := by
  have hcd := swarmW04G_contDiff_coreParam hr hr4
  have hbij := fun u => (swarmW04G_bijective_fderiv_coreParam hr hr4 u).2
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u, hu, rfl⟩
  have hstrict : HasStrictFDerivAt (swarmW04GCoreParam r_e) (fderiv ℝ (swarmW04GCoreParam r_e) u) u :=
    (hcd.contDiffAt.hasStrictFDerivAt_fderiv (by simp))
  let L : Euc 2 ≃L[ℝ] Euc 2 := ContinuousLinearEquiv.ofBijective
    (fderiv ℝ (swarmW04GCoreParam r_e) u)
    (LinearMap.ker_eq_bot.mpr (hbij u).1) (LinearMap.range_eq_top.mpr (hbij u).2)
  have hstrictL : HasStrictFDerivAt (swarmW04GCoreParam r_e) (L : Euc 2 →L[ℝ] Euc 2) u := hstrict
  have hnhds : swarmW04GCoreParam r_e '' U ∈ 𝓝 (swarmW04GCoreParam r_e u) :=
    (hstrictL.map_nhds_eq_of_equiv).symm ▸ Filter.image_mem_map (hU.mem_nhds hu)
  exact hnhds

/-- Any connected set `S ⊆ Euc 2` containing `0` and disjoint from
`Metric.thickening (r_e / 2) parabLensBdry2D` is contained in
`swarmW04GCoreParam r_e '' Metric.ball 0 (3 / 8)`! -/
theorem swarmW11_connected_subset_coreParam_ball {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {S : Set (Euc 2)} (hS : IsConnected S) (h0 : (0 : Euc 2) ∈ S)
    (hdisj : Disjoint S (Metric.thickening (r_e / 2) parabLensBdry2D)) :
    S ⊆ swarmW04GCoreParam r_e '' Metric.ball (0 : Euc 2) (3 / 8) := by
  let U₁ : Set (Euc 2) := swarmW04GCoreParam r_e '' Metric.ball (0 : Euc 2) (3 / 8)
  let K₁ : Set (Euc 2) := swarmW04GCoreParam r_e '' Metric.closedBall (0 : Euc 2) (3 / 8)
  have hU₁_open : IsOpen U₁ := swarmW11_isOpen_coreParam_image hr hr4 Metric.isOpen_ball
  have hK₁_cl : IsClosed K₁ :=
    ((isCompact_closedBall (0 : Euc 2) (3 / 8)).image
      (swarmW04G_contDiff_coreParam hr hr4).continuous).isClosed
  have hcov : S ⊆ U₁ ∪ K₁ᶜ := by
    intro p hp
    by_cases hK : p ∈ K₁
    · obtain ⟨u, hu, rfl⟩ := hK
      rw [mem_closedBall_zero_iff] at hu
      have hlt : ‖u‖ < 3 / 8 := lt_of_le_of_ne hu fun heq =>
        Set.disjoint_left.mp hdisj hp
          (swarmW11_coreParam_ge_threeEighths_mem_thickening hr hr4 heq.ge)
      exact Or.inl ⟨u, mem_ball_zero_iff.mpr hlt, rfl⟩
    · exact Or.inr hK
  have hne1 : (S ∩ U₁).Nonempty :=
    ⟨0, h0, ⟨0, Metric.mem_ball_self (by norm_num), swarmW11_coreParam_zero hr hr4⟩⟩
  have hS_not_compl : S ∩ K₁ᶜ = ∅ := by
    by_contra hne
    obtain ⟨w, hwS, hwU₁, hwK₁⟩ :=
      hS.2 U₁ K₁ᶜ hU₁_open hK₁_cl.isOpen_compl hcov hne1 (Set.nonempty_iff_ne_empty.mpr hne)
    exact hwK₁ (Set.image_mono Metric.ball_subset_closedBall hwU₁)
  intro p hp
  rcases hcov hp with hU | hC
  · exact hU
  · exact False.elim ((Set.eq_empty_iff_forall_notMem.mp hS_not_compl p) ⟨hp, hC⟩)

lemma swarmW11_lensInnerMap_zero (ε : ℝ) : lensInnerMap ε 0 = 0 := by
  ext i; fin_cases i <;> simp [lensInnerMap]

/-- For `0 < ε < 1 / 8`, `lensInnerMap ε '' Metric.closedBall 0 (1 + ε ^ 2 / 8)` lies in
`parabLensInt2D` at a strictly positive distance `r_lens > 0` from `parabLensBdry2D`! -/
theorem swarmW11_exists_lensInnerMap_margin {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε < 1 / 8) :
    ∃ r_lens : ℝ, 0 < r_lens ∧
      Disjoint (lensInnerMap ε '' Metric.closedBall (0 : Euc 2) (1 + ε ^ 2 / 8))
        (Metric.thickening r_lens parabLensBdry2D) ∧
      lensInnerMap ε '' Metric.closedBall (0 : Euc 2) (1 + ε ^ 2 / 8) ⊆ parabLensInt2D := by
  have hεsq : ε ^ 2 < 1 / 64 := by nlinarith
  have hdom : ∀ u ∈ Metric.closedBall (0 : Euc 2) (1 + ε ^ 2 / 8), u 0 ^ 2 < 1 + ε ^ 2 := fun u hu => by
    have hnorm : ‖u‖ ≤ 1 + ε ^ 2 / 8 := mem_closedBall_zero_iff.mp hu
    have h0 : |u 0| ≤ 1 + ε ^ 2 / 8 :=
      ((Real.norm_eq_abs (u 0)).symm.trans_le (PiLp.norm_apply_le u (0 : Fin 2))).trans hnorm
    rw [← sq_abs (u 0)]
    nlinarith [abs_nonneg (u 0), sq_pos_of_pos hε0]
  have hint : lensInnerMap ε '' Metric.closedBall (0 : Euc 2) (1 + ε ^ 2 / 8) ⊆ parabLensInt2D := by
    rintro _ ⟨u, hu, rfl⟩
    have hnorm : ‖u‖ ≤ 1 + ε ^ 2 / 8 := mem_closedBall_zero_iff.mp hu
    have hsq : u 0 ^ 2 + u 1 ^ 2 ≤ (1 + ε ^ 2 / 8) ^ 2 := by
      have h2 : ‖u‖ ^ 2 ≤ (1 + ε ^ 2 / 8) ^ 2 := by nlinarith [norm_nonneg u, sq_nonneg ε]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h2
      simpa [Real.norm_eq_abs, sq_abs] using h2
    have hu0_abs : |u 0| ≤ 1 + ε ^ 2 / 8 :=
      ((Real.norm_eq_abs (u 0)).symm.trans_le (PiLp.norm_apply_le u (0 : Fin 2))).trans hnorm
    have hp0_abs : |(1 - ε) * u 0| < 1 := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - ε)]
      nlinarith [abs_nonneg (u 0)]
    have hs_lt1 : ((1 - ε) * u 0) ^ 2 < 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((1 - ε) * u 0)]
    have hden_rad : 0 < 1 - u 0 ^ 2 + ε ^ 2 := by linarith [hdom u hu]
    have hden_pos : 0 < Real.sqrt (1 - u 0 ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr hden_rad
    have hu1_sq_lt : u 1 ^ 2 < 1 - u 0 ^ 2 + ε ^ 2 := by nlinarith [sq_pos_of_pos hε0]
    have hu1_lt : |u 1| < Real.sqrt (1 - u 0 ^ 2 + ε ^ 2) := by
      have h2 : |u 1| ^ 2 < (Real.sqrt (1 - u 0 ^ 2 + ε ^ 2)) ^ 2 := by
        rw [sq_abs, Real.sq_sqrt hden_rad.le]; exact hu1_sq_lt
      nlinarith [abs_nonneg (u 1), hden_pos]
    have hfrac_lt1 : |u 1| / Real.sqrt (1 - u 0 ^ 2 + ε ^ 2) < 1 := (div_lt_one hden_pos).mpr hu1_lt
    have hp1_abs : |lensInnerMap ε u 1| < 1 - ((1 - ε) * u 0) ^ 2 := by
      change |(1 - ε) * (1 - ((1 - ε) * u 0) ^ 2) / Real.sqrt (1 - u 0 ^ 2 + ε ^ 2) * u 1| < _
      rw [abs_mul, abs_div, abs_mul, abs_of_pos (by linarith : 0 < 1 - ε),
        abs_of_pos (by linarith : 0 < 1 - ((1 - ε) * u 0) ^ 2), abs_of_pos hden_pos]
      have hEq : (1 - ε) * (1 - ((1 - ε) * u 0) ^ 2) / Real.sqrt (1 - u 0 ^ 2 + ε ^ 2) * |u 1| =
          (1 - ε) * (1 - ((1 - ε) * u 0) ^ 2) * (|u 1| / Real.sqrt (1 - u 0 ^ 2 + ε ^ 2)) := by ring
      rw [hEq]
      have hA : 0 < 1 - ((1 - ε) * u 0) ^ 2 := by linarith
      have hB : 0 < (1 - ε) * (1 - ((1 - ε) * u 0) ^ 2) := mul_pos (by linarith) hA
      have h1 : (1 - ε) * (1 - ((1 - ε) * u 0) ^ 2) * (|u 1| / Real.sqrt (1 - u 0 ^ 2 + ε ^ 2)) ≤
          (1 - ε) * (1 - ((1 - ε) * u 0) ^ 2) := by nlinarith
      nlinarith
    have hp0_eq : lensInnerMap ε u 0 = (1 - ε) * u 0 := rfl
    exact ⟨hp0_abs, by rw [hp0_eq]; linarith [(abs_lt.mp hp1_abs).1],
      by rw [hp0_eq]; linarith [(abs_lt.mp hp1_abs).2]⟩
  have hK_cpt : IsCompact (lensInnerMap ε '' Metric.closedBall (0 : Euc 2) (1 + ε ^ 2 / 8)) :=
    (isCompact_closedBall _ _).image_of_continuousOn ((lensInnerMap_contDiffOn hε0).continuousOn.mono hdom)
  have hBdry_sub : parabLensBdry2D ⊆ (lensInnerMap ε '' Metric.closedBall (0 : Euc 2) (1 + ε ^ 2 / 8))ᶜ := by
    intro q hq hmem
    have hi := hint hmem
    rcases hq.2 with hF | hG
    · linarith [hi.2.1]
    · linarith [hi.2.2]
  obtain ⟨r_lens, hr0, hrsub⟩ :=
    swarmW04G_isCompact_parabLensBdry2D.exists_thickening_subset_open hK_cpt.isClosed.isOpen_compl hBdry_sub
  exact ⟨r_lens, hr0, Set.disjoint_left.mpr fun p hp hth => hrsub hth hp, hint⟩

/-- When `20 * ε_c < ε` (`0 < ε < 1 / 8`, `0 < ε_c ≤ 1 / 64`), the sub-lens
`lensInnerMap ε '' closedBall 0 (1 + ε ^ 2 / 8)` is completely disjoint from
`close2CornerEmbedUnit true '' (ε_c • closedBall 0 5)` under `swarmW04LensLift`! -/
lemma swarmW11_lensInnerMap_disj_corner {ε ε_c : ℝ}
    (hε0 : 0 < ε) (hε8 : ε < 1 / 8) (hεc0 : 0 < ε_c) (_hεc64 : ε_c ≤ 1 / 64)
    (hsep : 20 * ε_c < ε) :
    Disjoint (swarmW04LensLift '' (lensInnerMap ε '' Metric.closedBall (0 : Euc 2) (1 + ε ^ 2 / 8)))
      (close2CornerEmbedUnit true '' ((fun z : Euc4 => ε_c • z) '' Metric.closedBall (0 : Euc4) 5)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ ⟨_, ⟨z, hz, rfl⟩, hEq⟩
  have hnorm : ‖u‖ ≤ 1 + ε ^ 2 / 8 := mem_closedBall_zero_iff.mp hu
  have hu0 : |u 0| ≤ 1 + ε ^ 2 / 8 :=
    ((Real.norm_eq_abs (u 0)).symm.trans_le (PiLp.norm_apply_le u (0 : Fin 2))).trans hnorm
  have hL1 : |swarmW04LensLift (lensInnerMap ε u) 1| ≤ (1 - ε) * (1 + ε ^ 2 / 8) := by
    change |(1 - ε) * u 0| ≤ _
    rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - ε)]
    exact mul_le_mul_of_nonneg_left hu0 (by linarith)
  have hR1_lo : 1 - 10 * ε_c ≤ close2CornerEmbedUnit true (ε_c • z) 1 := by
    have hz5 : ‖z‖ ≤ 5 := mem_closedBall_zero_iff.mp hz
    have hc0 : |z 0| ≤ 5 := ((Real.norm_eq_abs (z 0)).symm.trans_le (PiLp.norm_apply_le z (0 : Fin 4))).trans hz5
    have hc2 : |z 2| ≤ 5 := ((Real.norm_eq_abs (z 2)).symm.trans_le (PiLp.norm_apply_le z (2 : Fin 4))).trans hz5
    have hrad : (1 - 10 * ε_c) ^ 2 ≤ 1 - (ε_c * z 0 + ε_c * z 2) := by
      have h0 := (abs_le.mp hc0).2; have h2 := (abs_le.mp hc2).2
      nlinarith [sq_nonneg ε_c]
    change 1 - 10 * ε_c ≤ (1 : ℝ) * Real.sqrt (1 - (ε_c * z 0 + ε_c * z 2))
    rw [one_mul]
    exact (Real.le_sqrt (by linarith) (by linarith [sq_nonneg (1 - 10 * ε_c)])).mpr hrad
  have h1eq : close2CornerEmbedUnit true (ε_c • z) 1 = swarmW04LensLift (lensInnerMap ε u) 1 :=
    congrArg (fun v : Euc4 => v 1) hEq
  have hle := (abs_le.mp hL1).2
  rw [← h1eq] at hle
  nlinarith [sq_nonneg ε]

end CoreParamAndSubLens

/-! ## Section 2: Foreign-Guide-Avoiding `SwarmW04GWholeFamily` -/

section ForeignArcAvoidingWholeFamily

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
private lemma swarmW11_GPlus_core_mem {G : CInfFramedSphere M K} (u : Euc 2) :
    swarmW04EGPlus G u ∈ Set.range G.core :=
  ⟨⟨sphereS2HemispherePlus u, sphereS2HemispherePlus_mem_sphere u⟩,
    (G.extMap_eq ⟨_, sphereS2HemispherePlus_mem_sphere u⟩ ⟨0, mem_closedBall_self zero_le_one⟩).symm⟩

omit [SecondCountableTopology M] in
private lemma swarmW11_GMinus_core_mem {G : CInfFramedSphere M K} (u : Euc 2) :
    swarmW04EGMinus G u ∈ Set.range G.core :=
  ⟨⟨sphereS2HemisphereMinusOriented u, sphereS2HemisphereMinusOriented_mem_sphere u⟩,
    (G.extMap_eq ⟨_, sphereS2HemisphereMinusOriented_mem_sphere u⟩
      ⟨0, mem_closedBall_self zero_le_one⟩).symm⟩

omit [SecondCountableTopology M] in
private lemma swarmW11_sphereLocalCore_mem {G : CInfFramedSphere M K} (s : SphereS2) (u : Euc 2) :
    sphereLocalCoreMap4D G s u ∈ Set.range G.core := by
  rw [swarmW04E_sphereLocalCoreMap4D_eq]
  split_ifs
  · exact swarmW11_GPlus_core_mem u
  · exact swarmW11_GMinus_core_mem u

set_option maxHeartbeats 1400000 in
/-- **Foreign-Guide-Avoiding `SwarmW04GWholeFamily`**:
Constructs a `SwarmW04GWholeFamily A` whose Whitney disc interiors AND boundaries avoid every
foreign Whitney guide circle `F.D.image l` (`l ≠ k`)! -/
theorem swarmW11_exists_wholeFamily_avoidForeignArcs {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    ∃ F : SwarmW04GWholeFamily A,
      ∀ k l : F.D.κ, k ≠ l → Disjoint ((F.W k).wCore '' parabLens2D) (F.D.image l) := by
  classical
  let δW := p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill)
  obtain ⟨D⟩ := exists_stage3_disc_whitney_arcs_A4 A
  obtain ⟨N, hNcpt, hIN, hNavoid, hNpw, hNlf, hNsmall⟩ :=
    D.exists_control_neighborhoods_A4 δW (fun _ => le_rfl)
  have hgeom : ∀ t, p1aPieceInputRadius η_fill t ≤ stage3WhitneyLoopRadius δW t :=
    fun t => p1aPreparedGeometricRadius_le_discLoop (stage4PieceRadius_A3 η_fill) t
  have hz0 : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈ parabLensBdry4D := by
    refine ⟨by simp [parabSheetF], by simp [parabSheetF], by simp [parabSheetF], Or.inl ?_⟩
    simp [parabSheetF]
  have hz1 : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈ parabLens4D := by
    refine ⟨by simp [parabSheetF], by simp [parabSheetF], by simp [parabSheetF],
      by simp [parabSheetF], by simp [parabSheetF]⟩
  set Q_fg : Set M := (⋃ i, Set.range (A.F i).core) ∪ ⋃ i, Set.range (A.G i).core with hQ_fg_def
  have hQ_fg_closed : IsClosed Q_fg := swarmW04E_isClosed_ZFG A
  have hW_ex : ∀ k : D.κ, ∃ (b : Bool) (ρ : ℝ) (Φ : Euc4 → M)
      (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ)
      (c ρ_cl : ℝ),
      0 < ρ ∧ ρ < 1 / 4 ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (Metric.thickening ρ parabLensBdry4D) ∧
      Set.InjOn Φ (Metric.thickening ρ parabLensBdry4D) ∧
      (∀ z ∈ Metric.thickening ρ parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)) ∧
      Φ '' Metric.thickening ρ parabLensBdry4D ⊆ interior (N k) ∧
      (∀ s t : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
        Φ (parabSheetF (WithLp.toLp 2 ![s, t])) =
          D.orientedFirstStripMap k b (WithLp.toLp 2 ![s, t, (0 : ℝ), 0])) ∧
      (∀ t s : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
        Φ (parabSheetG (WithLp.toLp 2 ![t, s])) =
          D.secondStripMap k (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])) ∧
      0 < c ∧ c ≤ ρ / 16 ∧ 0 < ρ_cl ∧ ρ_cl ≤ ρ ∧
      (∀ s t : ℝ, |s| < 1 + 4 * c → |t| < c →
        Φ (parabSheetF (WithLp.toLp 2 ![s, t])) ∈ Set.range (A.F (D.pair k).firstDisc).core) ∧
      (∀ s t : ℝ, |s| < 1 + 4 * c → |t| < c →
        Φ (parabSheetG (WithLp.toLp 2 ![t, s])) ∈ Set.range (A.F (D.pair k).secondDisc).core) ∧
      (∀ z ∈ swarmW04BModelObstacle c, Φ z ∈ stage3WhitneyObstacle P A.F) ∧
      (∀ z ∈ Metric.thickening ρ_cl parabLensBdry4D,
        Φ z ∈ stage3WhitneyObstacle P A.F ↔ z ∈ swarmW04BModelObstacle c) ∧
      (∀ z ∈ Metric.thickening ρ_cl parabLensBdry4D,
        Φ z ∈ stage3WhitneyObstacle P A.F ↔ z ∈ Set.range parabSheetF ∪ Set.range parabSheetG) ∧
      (∀ i, ∀ p ∈ swarmW04InnerDisc W.ε, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (A.F i)) p y) ∧
      {q : Euc 2 × ι × Euc 2 | q.1 ∈ swarmW04InnerDisc W.ε ∧
        q.2.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        W.wCore q.1 = discCoreMap4D (A.F q.2.1) q.2.2}.Finite ∧
      (∀ i (s : SphereS2), ∀ p ∈ swarmW04InnerDisc W.ε, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (A.G i) s) p u) ∧
      {q : Euc 2 × ι × SphereS2 | q.1 ∈ swarmW04InnerDisc W.ε ∧
        W.wCore q.1 = (A.G q.2.1).core q.2.2}.Finite ∧
      (∀ p ∈ swarmW04InnerDisc W.ε, ∀ a b : SheetDom ι, a ≠ b →
        sheetCore A.F A.G a = sheetCore A.F A.G b → W.wCore p ≠ sheetCore A.F A.G a) ∧
      (∀ i, ∀ p ∈ parabLensInt2D, ∀ y : ClosedD2,
        IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (A.F i)) p y.1) ∧
      (∀ i (s : SphereS2), ∀ p ∈ parabLensInt2D, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (A.G i) s) p u) ∧
      (∀ p ∈ parabLensInt2D, ∀ a b : SheetDom ι, a ≠ b →
        sheetCore A.F A.G a = sheetCore A.F A.G b → W.wCore p ≠ sheetCore A.F A.G a) ∧
      (∃ I : Set ι, I.Finite ∧ ∀ i, ∀ p ∈ parabLensInt2D,
        W.wCore p ∈ Set.range (A.F i).framing ∪ Set.range (A.G i).framing → i ∈ I) ∧
      (∀ l : D.κ, k ≠ l → Disjoint (W.wCore '' parabLens2D) (D.image l)) := fun k => by
    obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ y ∈ N k, (r y).1 ≤ R := by
      obtain ⟨R, hR⟩ := ((hNcpt k).image (continuous_subtype_val.comp P.continuous_r)).bddAbove
      exact ⟨R, fun y hy => hR ⟨y, hy, rfl⟩⟩
    obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic δW R
    let Q_env : Set M := {x | (r x).1 ≤ R + C}
    have hQ_env : IsCompact Q_env := isCompact_preimage_halfLine_Iic P.continuous_r P.proper_r _
    let I : Set ι := {i | ((Set.range (A.F i).framing ∪ Set.range (A.G i).framing) ∩ Q_env).Nonempty}
    have hIfin : I.Finite := A.FG_lf.finite_nonempty_inter_compact hQ_env
    let L : List ι := hIfin.toFinset.toList
    let Ls : List (Euc 2 → M) := L.flatMap fun i =>
      [discCoreMap4D (A.F i), swarmW04EGPlus (A.G i), swarmW04EGMinus (A.G i)]
    have hLs_sm : ∀ j : Fin Ls.length, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (Ls.get j) := fun j => by
      have hmem : Ls.get j ∈ Ls := List.get_mem _ _
      obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with h | h | h <;> rw [h]
      · exact swarmW03_contMDiff_discCoreMap4D _
      · exact swarmW04E_contMDiff_GPlus _
      · exact swarmW04E_contMDiff_GMinus _
    have hLs_mem : ∀ i ∈ I, ∀ f ∈ [discCoreMap4D (A.F i), swarmW04EGPlus (A.G i),
        swarmW04EGMinus (A.G i)], ∃ j : Fin Ls.length, Ls.get j = f := fun i hi f hf =>
      List.mem_iff_get.mp (List.mem_flatMap.mpr
        ⟨i, Finset.mem_toList.mpr (hIfin.mem_toFinset.mpr hi), hf⟩)
    -- Finite foreign Whitney guide curves intersecting `Q_env`:
    let K_env : Set D.κ := {l | l ≠ k ∧ (N l ∩ Q_env).Nonempty}
    have hK_env_fin : K_env.Finite :=
      (hNlf.finite_nonempty_inter_compact hQ_env).subset fun _ hl => hl.2
    let L_for : List (D.κ × Bool) :=
      hK_env_fin.toFinset.toList.flatMap fun l => [(l, true), (l, false)]
    let K_arc1 : Set (Euc 1) := {t : Euc 1 | t 0 ∈ Set.Icc (0 : ℝ) 1}
    have hK_arc1_cpt : IsCompact K_arc1 := by
      let e1 : ℝ ≃ₜ Euc 1 :=
        { toFun := fun s => WithLp.toLp 2 ![s]
          invFun := fun t => t 0
          left_inv := fun _ => rfl
          right_inv := fun t => by ext i; fin_cases i; rfl
          continuous_toFun := (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
            (continuous_pi fun i => by fin_cases i; exact continuous_id)
          continuous_invFun := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous }
      have heq : K_arc1 = e1 '' Set.Icc (0 : ℝ) 1 := by
        ext t; constructor
        · intro ht; exact ⟨t 0, ht, e1.right_inv t⟩
        · rintro ⟨s, hs, rfl⟩; exact hs
      rw [heq]; exact isCompact_Icc.image e1.continuous
    let curveFor (j : Fin L_for.length) (t : Euc 1) : M :=
      let lb := L_for.get j
      discCoreMap4D (A.F (pairArcIndex A D.pair lb))
        (D.stripMap lb.1 lb.2 (WithLp.toLp 2 ![-(1 / 4 : ℝ) + (t 0) / 2, D.stripY lb.1 lb.2]))
    have hcurve_sm : ∀ j : Fin L_for.length, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curveFor j) := fun j => by
      let lb := L_for.get j
      have hline : ContDiff ℝ ∞ (fun t : Euc 1 =>
          (WithLp.toLp 2 ![-(1 / 4 : ℝ) + (t 0) / 2, D.stripY lb.1 lb.2] : Euc 2)) := by
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
        fin_cases i
        · exact contDiff_const.add (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).div_const 2)
        · exact contDiff_const
      exact (swarmW03_contMDiff_discCoreMap4D _).comp ((D.stripSmooth lb.1 lb.2).comp hline).contMDiff
    -- Step 1: get oriented collar chart and shrink to clean collar radius `ρ`
    obtain ⟨b, ρ₀, Φ, hρ₀0, hρ₀lt, hsm₀, hinj₀, hbij₀, hsub₀, hF₀, hG₀⟩ :=
      D.exists_oriented_controlled_collar_on_disc_strips_A4 k (hIN k)
    obtain ⟨c₀, ρ₁, hc₀0, hc₀le, hρ₁0, hρ₁le, hFc₀, hGc₀, himg₀, hclean₀⟩ :=
      swarmW04B_exists_cleanCollar D k hρ₀0 hρ₀lt hsm₀.continuousOn hinj₀ hsub₀
        (((hNavoid k).mono_left interior_subset).mono_right Set.subset_union_left) hF₀ hG₀
    let ρ : ℝ := min ρ₁ (min (D.stripRadius k) c₀)
    have hρ0 : 0 < ρ := lt_min hρ₁0 (lt_min (D.stripRadius_pos k) hc₀0)
    have hρ_ρ₁ : ρ ≤ ρ₁ := min_le_left _ _
    have hρ_sr : ρ ≤ D.stripRadius k := (min_le_right _ _).trans (min_le_left _ _)
    have hρ_c₀ : ρ ≤ c₀ := (min_le_right _ _).trans (min_le_right _ _)
    have hρ_ρ₀ : ρ ≤ ρ₀ := hρ_ρ₁.trans hρ₁le
    have hρlt : ρ < 1 / 4 := lt_of_le_of_lt hρ_ρ₀ hρ₀lt
    have hsub_th := Metric.thickening_mono hρ_ρ₀ parabLensBdry4D
    have hsm := hsm₀.mono hsub_th
    have hinj := hinj₀.mono hsub_th
    have hbij : ∀ z ∈ Metric.thickening ρ parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z) := fun z hz => hbij₀ z (hsub_th hz)
    have hsubN : Φ '' Metric.thickening ρ parabLensBdry4D ⊆ interior (N k) :=
      (Set.image_mono hsub_th).trans hsub₀
    have hF : ∀ s t : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
        Φ (parabSheetF (WithLp.toLp 2 ![s, t])) =
          D.orientedFirstStripMap k b (WithLp.toLp 2 ![s, t, (0 : ℝ), 0]) :=
      fun s t hs ht => hF₀ s t (by linarith) (by linarith)
    have hG : ∀ t s : ℝ, |s| ≤ 1 + ρ / 4 → |t| < ρ / 4 →
        Φ (parabSheetG (WithLp.toLp 2 ![t, s])) =
          D.secondStripMap k (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]) :=
      fun t s hs ht => hG₀ t s (by linarith) (by linarith)
    let c : ℝ := ρ / 16
    let ρ_cl : ℝ := ρ / 16
    have hc0 : 0 < c := by positivity
    have hcle : c ≤ ρ / 16 := le_rfl
    have hc_c₀ : c ≤ c₀ := by dsimp [c]; linarith
    have hρcl0 : 0 < ρ_cl := by positivity
    have hρcl_le : ρ_cl ≤ ρ := by dsimp [ρ_cl]; linarith
    have hclean_ρ : ∀ z ∈ Metric.thickening ρ parabLensBdry4D,
        Φ z ∈ stage3WhitneyObstacle P A.F ↔ z ∈ Set.range parabSheetF ∪ Set.range parabSheetG := by
      intro z hz
      rw [hclean₀ z (Metric.thickening_mono hρ_ρ₁ _ hz),
        swarmW06C_mem_modelObstacle_iff_sheets hc₀0 (Metric.thickening_mono hρ_c₀ _ hz)]
    have hclean_cl_sheets : ∀ z ∈ Metric.thickening ρ_cl parabLensBdry4D,
        Φ z ∈ stage3WhitneyObstacle P A.F ↔ z ∈ Set.range parabSheetF ∪ Set.range parabSheetG :=
      fun z hz => hclean_ρ z (Metric.thickening_mono hρcl_le _ hz)
    have hclean_cl : ∀ z ∈ Metric.thickening ρ_cl parabLensBdry4D,
        Φ z ∈ stage3WhitneyObstacle P A.F ↔ z ∈ swarmW04BModelObstacle c := by
      intro z hz
      rw [hclean_cl_sheets z hz, swarmW06C_mem_modelObstacle_iff_sheets hc0 hz]
    have hQ_clear : ∀ p ∈ parabLensInt2D,
        (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ parabLensBdry4D →
        Φ (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ Q_fg := by
      intro p hp hz hmem
      rcases hmem with hFmem | hGmem
      · have hobs : Φ (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∈ stage3WhitneyObstacle P A.F := Or.inr hFmem
        rcases (hclean_ρ _ hz).mp hobs with ⟨q, hq⟩ | ⟨q, hq⟩
        · have h1 : q 0 = p 0 := by simpa [parabSheetF] using congrArg (fun v : Euc4 => v 1) hq
          have h2 : q 0 ^ 2 - 1 = p 1 := by simpa [parabSheetF] using congrArg (fun v : Euc4 => v 2) hq
          rw [h1] at h2; linarith [hp.2.1]
        · have h1 : q 1 = p 0 := by simpa [parabSheetG] using congrArg (fun v : Euc4 => v 1) hq
          have h2 : 1 - q 1 ^ 2 = p 1 := by simpa [parabSheetG] using congrArg (fun v : Euc4 => v 2) hq
          rw [h1] at h2; linarith [hp.2.2]
      · exact Set.disjoint_left.mp (hNavoid k) (interior_subset (hsubN ⟨_, hz, rfl⟩)) (Or.inr hGmem)
    -- Step 2: Call `exists_framed_whitney_disc_on_collar_band_margin_4d` WITH foreign guide curves!
    obtain ⟨W, τ, hτlo, hτhi, hlamε, hlamρ, hsurf, hpts, hcurves, hband, houter⟩ :=
      exists_framed_whitney_disc_on_collar_band_margin_4d P.continuous_r
        (fun t => chainControlRadius_le_self _ (by omega) t)
        (fun _ => le_rfl) (fun _ => le_rfl)
        P.isClosed_K_union_bdy (stage3_whitney_one_connected P δW hgeom)
        hρ0 hρlt hsm hinj hbij ((hNsmall k).mono (hsubN.trans interior_subset))
        (((hNavoid k).mono_right Set.subset_union_left).mono_left (hsubN.trans interior_subset))
        hQ_fg_closed hQ_clear hLs_sm (swarmW04E_cassonDP_finite A hIfin)
        (C := L_for.length) (K_c := fun _ => K_arc1) (curve := curveFor) (fun _ => hK_arc1_cpt) hcurve_sm
    have hz_col : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈ Metric.thickening ρ parabLensBdry4D :=
      Metric.self_subset_thickening hρ0 _ hz0
    have hz_W : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈ Metric.thickening W.r_W parabLens4D :=
      Metric.self_subset_thickening W.hrW_pos _ hz1
    have hEqA : W.Ψ_W (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])) =
        Φ (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])) :=
      W.eq_parabSheetF 0 0 (by norm_num; linarith [W.hrtop_pos]) (by norm_num; linarith [W.hrtop_pos])
    have hanchor : (N k ∩ W.Ψ_W '' Metric.thickening W.r_W parabLens4D).Nonempty :=
      ⟨Φ (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])),
        interior_subset (hsubN ⟨_, hz_col, rfl⟩), ⟨_, hz_W, hEqA⟩⟩
    have hXQ : W.Ψ_W '' Metric.thickening W.r_W parabLens4D ⊆ Q_env :=
      swarmW04_subset_envelope hR hC W.small hanchor
    have hε0 : 0 < W.ε := W.hε_pos
    have hε1 : W.ε < 1 / 4 := lt_of_le_of_lt (W.hε_le.trans (min_le_right _ _)) (by norm_num)
    have hInt_th : ∀ p ∈ parabLensInt2D, swarmW04LensLift p ∈ Metric.thickening W.r_W parabLens4D :=
      fun p hp => Metric.self_subset_thickening W.hrW_pos _ ⟨rfl, rfl, hp.1.le, hp.2.1.le, hp.2.2.le⟩
    have hwQ_int : ∀ p ∈ parabLensInt2D, W.wCore p ∈ Q_env := fun p hp => hXQ ⟨_, hInt_th p hp, rfl⟩
    have hIdx_int : ∀ i, ∀ p ∈ parabLensInt2D,
        W.wCore p ∈ Set.range (A.F i).framing ∪ Set.range (A.G i).framing → i ∈ I :=
      fun i p hp hm => ⟨W.wCore p, hm, hwQ_int p hp⟩
    have hτ_sub_int : lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ ⊆ parabLensInt2D := by
      rintro _ ⟨u, hu, rfl⟩
      exact lensInnerMap_mem_intLens hε0 hε1
        (Metric.closedBall_subset_closedBall (by nlinarith [sq_nonneg W.ε, hτhi]) hu)
    have hinner_sub_τ : swarmW04InnerDisc W.ε ⊆ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ :=
      Set.image_mono (Metric.closedBall_subset_closedBall hτlo.le)
    have hFmem : ∀ i, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        discCoreMap4D (A.F i) u ∈ Set.range (A.F i).framing ∪ Set.range (A.G i).framing :=
      fun i u hu => Or.inl (by rw [discCoreMap4D_eq_core (A.F i) ⟨u, hu⟩]; exact (A.F i).range_core_subset ⟨_, rfl⟩)
    have htr_τ : ∀ (i : ι) (f : Euc 2 → M), (∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        f u ∈ Set.range (A.F i).framing ∪ Set.range (A.G i).framing) →
        (i ∈ I → ∃ j : Fin Ls.length, Ls.get j = f) →
        ∀ p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ,
          ∀ y ∈ Metric.closedBall (0 : Euc 2) 1, IsManifoldTransverseAt 4 W.wCore f p y := by
      intro i f hf hj p hp y hy
      by_cases hi : i ∈ I
      · obtain ⟨j, hj⟩ := hj hi; have h := hsurf j p hp y hy; rwa [hj] at h
      · intro hEq; exact absurd (hIdx_int i p (hτ_sub_int hp) (hEq ▸ hf y hy)) hi
    have hwhole_F_tr : ∀ i, ∀ p ∈ parabLensInt2D, ∀ y : ClosedD2,
        IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (A.F i)) p y.1 := by
      intro i p hp y
      by_cases hin : p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)
      · by_cases hτ : p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ
        · exact htr_τ i _ (hFmem i) (fun hi => hLs_mem i hi _ (by simp)) p hτ y.1 y.2
        · intro hEq
          exact False.elim (hband p hin hτ (Or.inl (mem_iUnion.mpr
            ⟨i, y, (hEq.trans (discCoreMap4D_eq_core (A.F i) y)).symm⟩)))
      · intro hEq
        have hEq' : W.wCore p = (A.F i).core y := hEq.trans (discCoreMap4D_eq_core (A.F i) y)
        have hct := W.core_outer_eq_collarTwist p (parabLensInt2D_subset_parabLens2D hp) hin
        have hct_th := houter p (parabLensInt2D_subset_parabLens2D hp) hin
        have hobs : Φ (collarTwistMap W.m W.lam_box (swarmW04LensLift p)) ∈ stage3WhitneyObstacle P A.F := by
          change Φ (collarTwistMap W.m W.lam_box !₂[0, p 0, p 1, 0]) ∈ stage3WhitneyObstacle P A.F
          rw [← hct]
          change W.wCore p ∈ stage3WhitneyObstacle P A.F
          rw [hEq']; exact Or.inr (mem_iUnion.mpr ⟨i, y, rfl⟩)
        rcases (hclean_ρ _ hct_th).mp hobs with ⟨q, hq⟩ | ⟨q, hq⟩
        · exact False.elim ((collarTwistMap_core_meet_sheets W.m W.hlam_pos W.hlam_lt
            hp.1 hp.2.1 hp.2.2).1 q hq.symm)
        · obtain ⟨j, hp0, hp1⟩ := (collarTwistMap_core_meet_sheets W.m W.hlam_pos W.hlam_lt
            hp.1 hp.2.1 hp.2.2).2.mp ⟨q, hq.symm⟩
          have hp_eq : p = WithLp.toLp 2 ![-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (W.m.natAbs : ℝ)),
              1 - (-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (W.m.natAbs : ℝ))) ^ 2 - W.lam_box] := by
            ext l; fin_cases l
            · exact hp0
            · simpa [hp0] using hp1
          obtain ⟨-, -, -, htr_slot, huniq⟩ :=
            swarmW04G_outer_twist_slot D k W hρ0 hρlt hρ_sr hsm hbij hG hlamε hlamρ j
          obtain ⟨hi_eq, hy_eq⟩ := huniq i y (hp_eq ▸ hEq')
          rw [hi_eq, hy_eq, hp_eq]
          exact htr_slot (by rw [← hp_eq, ← hi_eq, ← hy_eq]; exact hEq)
    have hwhole_G_tr : ∀ i (s : SphereS2), ∀ p ∈ parabLensInt2D, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (A.G i) s) p u := by
      intro i s p hp u hu
      by_cases hin : p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)
      · by_cases hτ : p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ
        · rw [swarmW04E_sphereLocalCoreMap4D_eq]
          split_ifs
          · exact htr_τ i _ (fun v _ => Or.inr (swarmW04E_GPlus_mem _ v))
              (fun hi => hLs_mem i hi _ (by simp)) p hτ u hu
          · exact htr_τ i _ (fun v _ => Or.inr (swarmW04E_GMinus_mem _ v))
              (fun hi => hLs_mem i hi _ (by simp)) p hτ u hu
        · intro hEq
          exact False.elim (hband p hin hτ (Or.inr (mem_iUnion.mpr
            ⟨i, hEq ▸ swarmW11_sphereLocalCore_mem s u⟩)))
      · intro hEq
        have hct := W.core_outer_eq_collarTwist p (parabLensInt2D_subset_parabLens2D hp) hin
        have hct_th := houter p (parabLensInt2D_subset_parabLens2D hp) hin
        have hNmem : W.wCore p ∈ N k := by
          change W.Ψ_W !₂[0, p 0, p 1, 0] ∈ N k
          rw [hct]; exact interior_subset (hsubN ⟨_, hct_th, rfl⟩)
        exact False.elim (Set.disjoint_left.mp (hNavoid k) hNmem
          (Or.inr (mem_iUnion.mpr ⟨i, hEq ▸ swarmW11_sphereLocalCore_mem s u⟩)))
    have hwhole_avoid_dp : ∀ p ∈ parabLensInt2D, ∀ a b' : SheetDom ι, a ≠ b' →
        sheetCore A.F A.G a = sheetCore A.F A.G b' → W.wCore p ≠ sheetCore A.F A.G a := by
      intro p hp a b' hab hEq hW
      by_cases hin : p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)
      · by_cases hτ : p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ
        · have hIdxS : ∀ s : SheetDom ι, W.wCore p = sheetCore A.F A.G s → swarmW04ESheetIdx s ∈ I := by
            rintro (⟨i, x⟩ | ⟨i, u⟩) hs
            · exact hIdx_int i p hp (Or.inl (by rw [hs]; exact (A.F i).range_core_subset ⟨x, rfl⟩))
            · exact hIdx_int i p hp (Or.inr (by rw [hs]; exact (A.G i).range_core_subset ⟨u, rfl⟩))
          exact hpts p hτ ⟨a, b', hab, hIdxS a hW, hIdxS b' (hW.trans hEq), hW.symm, (hW.trans hEq).symm⟩
        · apply hband p hin hτ
          rcases a with ⟨i, x⟩ | ⟨i, u⟩
          · exact Or.inl (mem_iUnion.mpr ⟨i, x, hW.symm⟩)
          · exact Or.inr (mem_iUnion.mpr ⟨i, u, hW.symm⟩)
      · have hct := W.core_outer_eq_collarTwist p (parabLensInt2D_subset_parabLens2D hp) hin
        have hct_th := houter p (parabLensInt2D_subset_parabLens2D hp) hin
        have hNmem : W.wCore p ∈ N k := by
          change W.Ψ_W !₂[0, p 0, p 1, 0] ∈ N k
          rw [hct]; exact interior_subset (hsubN ⟨_, hct_th, rfl⟩)
        have hnotG : ∀ (i : ι) (u : SphereS2), W.wCore p ≠ (A.G i).core u := fun i u h =>
          Set.disjoint_left.mp (hNavoid k) hNmem (Or.inr (mem_iUnion.mpr ⟨i, u, h.symm⟩))
        rcases a with ⟨i, x⟩ | ⟨i, u⟩
        · rcases b' with ⟨i', x'⟩ | ⟨i', u'⟩
          · have hobs : Φ (collarTwistMap W.m W.lam_box (swarmW04LensLift p)) ∈ stage3WhitneyObstacle P A.F := by
              change Φ (collarTwistMap W.m W.lam_box !₂[0, p 0, p 1, 0]) ∈ stage3WhitneyObstacle P A.F
              rw [← hct]
              change W.wCore p ∈ stage3WhitneyObstacle P A.F
              rw [hW]; exact Or.inr (mem_iUnion.mpr ⟨i, x, rfl⟩)
            rcases (hclean_ρ _ hct_th).mp hobs with ⟨q, hq⟩ | ⟨q, hq⟩
            · exact (collarTwistMap_core_meet_sheets W.m W.hlam_pos W.hlam_lt hp.1 hp.2.1 hp.2.2).1 q hq.symm
            · obtain ⟨j, hp0, hp1⟩ := (collarTwistMap_core_meet_sheets W.m W.hlam_pos W.hlam_lt
                hp.1 hp.2.1 hp.2.2).2.mp ⟨q, hq.symm⟩
              have hp_eq : p = WithLp.toLp 2 ![-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (W.m.natAbs : ℝ)),
                  1 - (-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (W.m.natAbs : ℝ))) ^ 2 - W.lam_box] := by
                ext l; fin_cases l
                · exact hp0
                · simpa [hp0] using hp1
              obtain ⟨-, -, -, -, huniq⟩ :=
                swarmW04G_outer_twist_slot D k W hρ0 hρlt hρ_sr hsm hbij hG hlamε hlamρ j
              obtain ⟨hi1, hx1⟩ := huniq i x (hp_eq ▸ hW)
              obtain ⟨hi2, hx2⟩ := huniq i' x' (hp_eq ▸ (hW.trans hEq))
              exact hab (congrArg Sum.inl (Prod.ext (hi1.trans hi2.symm) (Subtype.ext (hx1.trans hx2.symm))))
          · exact hnotG i' u' (hW.trans hEq)
        · exact hnotG i u hW
    -- Foreign guide-circle avoidance on ALL of `parabLens2D`!
    have hdisj_for : ∀ l : D.κ, k ≠ l → Disjoint (W.wCore '' parabLens2D) (D.image l) := by
      intro l hkl
      rw [Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ hmem_l
      have hNl : W.wCore p ∈ N l := interior_subset (hIN l hmem_l)
      by_cases hin : p ∈ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)
      · by_cases hτ : p ∈ lensInnerMap W.ε '' Metric.closedBall (0 : Euc 2) τ
        · have hp_int : p ∈ parabLensInt2D := hτ_sub_int hτ
          have hl_env : l ∈ K_env := ⟨hkl.symm, ⟨W.wCore p, hNl, hwQ_int p hp_int⟩⟩
          have hside_hit : ∃ (sb : Bool) (t : unitInterval), W.wCore p = D.sideArc l sb t := by
            rcases hmem_l with ⟨t, ht⟩ | ⟨t, ht⟩
            · exact ⟨true, t, ht.symm⟩
            · exact ⟨false, t, ht.symm⟩
          obtain ⟨sb, t, htEq⟩ := hside_hit
          have hmem_list : (l, sb) ∈ L_for :=
            List.mem_flatMap.mpr ⟨l, Finset.mem_toList.mpr (hK_env_fin.mem_toFinset.mpr hl_env),
              by cases sb <;> simp⟩
          obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmem_list
          have ht1 : (WithLp.toLp 2 ![t.1] : Euc 1) ∈ K_arc1 := t.2
          have hcur_eq : curveFor j (WithLp.toLp 2 ![t.1]) = D.sideArc l sb t := by
            dsimp only [curveFor]
            rw [hj]
            change discCoreMap4D (A.F (pairArcIndex A D.pair (l, sb)))
              (D.stripMap l sb (WithLp.toLp 2 ![-(1 / 4 : ℝ) + t.1 / 2, D.stripY l sb])) =
              (A.F (pairArcIndex A D.pair (l, sb))).core (D.sideParam l sb t)
            rw [← discCoreMap4D_eq_core]; rfl
          exact hcurves j p hτ (WithLp.toLp 2 ![t.1]) ht1 (htEq.trans hcur_eq.symm)
        · apply hband p hin hτ
          rcases hmem_l with ⟨t, ht⟩ | ⟨t, ht⟩
          · exact Or.inl (mem_iUnion.mpr ⟨pairArcIndex A D.pair (l, true), D.sideParam l true t, ht⟩)
          · exact Or.inl (mem_iUnion.mpr ⟨pairArcIndex A D.pair (l, false), D.sideParam l false t, ht⟩)
      · have hct := W.core_outer_eq_collarTwist p hp hin
        have hct_th := houter p hp hin
        have hNk : W.wCore p ∈ N k := by
          change W.Ψ_W !₂[0, p 0, p 1, 0] ∈ N k
          rw [hct]; exact interior_subset (hsubN ⟨_, hct_th, rfl⟩)
        exact Set.disjoint_left.mp (hNpw hkl) hNk hNl
    -- Remaining `SwarmW04EGPFamily` fields (verbatim from `04G`):
    have hKA_sub : swarmW04InnerDisc W.ε ⊆ swarmW04LensLift ⁻¹' Metric.thickening W.r_W parabLens4D :=
      fun p hp => hInt_th p (hτ_sub_int (hinner_sub_τ hp))
    have htrF_in : ∀ i, ∀ p ∈ swarmW04InnerDisc W.ε, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (discCoreMap4D (A.F i)) p y :=
      fun i p hp y hy => hwhole_F_tr i p (hτ_sub_int (hinner_sub_τ hp)) ⟨y, hy⟩
    have htrG_in : ∀ i (s : SphereS2), ∀ p ∈ swarmW04InnerDisc W.ε,
        ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
          IsManifoldTransverseAt 4 W.wCore (sphereLocalCoreMap4D (A.G i) s) p u :=
      fun i s p hp u hu => hwhole_G_tr i s p (hτ_sub_int (hinner_sub_τ hp)) u hu
    have htrGP_in' : ∀ i, ∀ p ∈ swarmW04InnerDisc W.ε, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (swarmW04EGPlus (A.G i)) p y :=
      fun i p hp y hy => htr_τ i _ (fun u _ => Or.inr (swarmW04E_GPlus_mem _ u))
        (fun hi => hLs_mem i hi _ (by simp)) p (hinner_sub_τ hp) y hy
    have htrGM_in' : ∀ i, ∀ p ∈ swarmW04InnerDisc W.ε, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 W.wCore (swarmW04EGMinus (A.G i)) p y :=
      fun i p hp y hy => htr_τ i _ (fun u _ => Or.inr (swarmW04E_GMinus_mem _ u))
        (fun hi => hLs_mem i hi _ (by simp)) p (hinner_sub_τ hp) y hy
    have hfin_of : ∀ f : Euc 2 → M, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f →
        (∀ p ∈ swarmW04InnerDisc W.ε, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
          IsManifoldTransverseAt 4 W.wCore f p y) →
        {pq : Euc 2 × Euc 2 | pq.1 ∈ swarmW04InnerDisc W.ε ∧
          pq.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧ W.wCore pq.1 = f pq.2}.Finite :=
      fun f hf htr =>
        finite_manifold_transverse_intersections (rfl : 2 + 2 = 4)
          (swarmW04_isCompact_innerDisc hε0)
          (Metric.isOpen_thickening.preimage swarmW04_contDiff_lensLift.continuous) hKA_sub
          (swarmW04_wCore_contMDiffOn W) (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _)
          hf.contMDiffOn (fun x hx y hy => htr x hx y hy)
    have hfinF_in : {q : Euc 2 × ι × Euc 2 | q.1 ∈ swarmW04InnerDisc W.ε ∧
        q.2.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
        W.wCore q.1 = discCoreMap4D (A.F q.2.1) q.2.2}.Finite := by
      refine (hIfin.biUnion fun i _ =>
        (hfin_of _ (swarmW03_contMDiff_discCoreMap4D _) (htrF_in i)).image
          (fun pq : Euc 2 × Euc 2 => (pq.1, i, pq.2))).subset ?_
      rintro ⟨p, i, y⟩ ⟨hp, hy, hEq⟩
      have hi : i ∈ I := hIdx_int i p (hτ_sub_int (hinner_sub_τ hp)) (hEq ▸ hFmem i y hy)
      exact Set.mem_iUnion₂.mpr ⟨i, hi, ⟨(p, y), ⟨hp, hy, hEq⟩, rfl⟩⟩
    have hfinG_in : {q : Euc 2 × ι × SphereS2 | q.1 ∈ swarmW04InnerDisc W.ε ∧
        W.wCore q.1 = (A.G q.2.1).core q.2.2}.Finite := by
      refine (hIfin.biUnion fun i _ =>
        ((hfin_of _ (swarmW04E_contMDiff_GPlus _) (htrGP_in' i)).image
          (fun pq : Euc 2 × Euc 2 => ((pq.1, i,
            (⟨sphereS2HemispherePlus pq.2, sphereS2HemispherePlus_mem_sphere _⟩ : SphereS2)) :
              Euc 2 × ι × SphereS2))).union
        ((hfin_of _ (swarmW04E_contMDiff_GMinus _) (htrGM_in' i)).image
          (fun pq : Euc 2 × Euc 2 => ((pq.1, i,
            (⟨sphereS2HemisphereMinusOriented pq.2,
              sphereS2HemisphereMinusOriented_mem_sphere _⟩ : SphereS2)) :
              Euc 2 × ι × SphereS2)))).subset ?_
      rintro ⟨p, i, y⟩ ⟨hp, hEq⟩
      have hi : i ∈ I :=
        hIdx_int i p (hτ_sub_int (hinner_sub_τ hp)) (Or.inr (hEq ▸ (A.G i).range_core_subset ⟨y, rfl⟩))
      refine Set.mem_iUnion₂.mpr ⟨i, hi, ?_⟩
      have hcore := swarmW04E_core_eq_hemi (A.G i) y
      have hpar := sphereLocalParam4D_sphereLocalCoord4D y
      have hu := swarmW04E_sphereLocalCoord4D_norm_le y
      unfold sphereLocalParam4D at hpar
      by_cases hy2 : 0 ≤ (y : Euc 3) 2
      · rw [ite_eq_left hy2] at hcore hpar
        exact Or.inl ⟨(p, sphereLocalCoord4D y), ⟨hp, mem_closedBall_zero_iff.mpr hu, hEq.trans hcore⟩,
          by simp only [Prod.mk.injEq, true_and]; exact Subtype.ext hpar⟩
      · rw [ite_eq_right hy2] at hcore hpar
        exact Or.inr ⟨(p, sphereLocalCoord4D y), ⟨hp, mem_closedBall_zero_iff.mpr hu, hEq.trans hcore⟩,
          by simp only [Prod.mk.injEq, true_and]; exact Subtype.ext hpar⟩
    exact ⟨b, ρ, Φ, W, c, ρ_cl, hρ0, hρlt, hsm, hinj, hbij, hsubN, hF, hG,
      hc0, hcle, hρcl0, hρcl_le,
      fun s t hs ht => hFc₀ s t (by linarith) (by linarith),
      fun s t hs ht => hGc₀ s t (by linarith) (by linarith),
      fun z hz => by
        obtain ⟨s, t, hs, ht, rfl | rfl⟩ := hz
        · exact himg₀ _ ⟨s, t, by linarith, by linarith, Or.inl rfl⟩
        · exact himg₀ _ ⟨s, t, by linarith, by linarith, Or.inr rfl⟩,
      hclean_cl, hclean_cl_sheets, htrF_in, hfinF_in, htrG_in, hfinG_in,
      fun p hp => hwhole_avoid_dp p (hτ_sub_int (hinner_sub_τ hp)),
      hwhole_F_tr, hwhole_G_tr, hwhole_avoid_dp, ⟨I, hIfin, hIdx_int⟩, hdisj_for⟩
  choose b ρ Φ W c ρ_cl hρ0 hρlt hsm hinj hbij hsubN hF hG hc0 hcle hρcl0 hρcl_le
    hFc hGc himg hclean hclean_sh htrF_in hfinF_in htrG_in hfinG_in havoid_in
    hwholeF hwholeG hwholeDP henv hdisj_for using hW_ex
  have hW_lf : LocallyFinite (fun k => (W k).Ψ_W '' Metric.thickening (W k).r_W parabLens4D) := by
    let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    refine stage3_locallyFinite_anchored_carriers P.continuous_r P.proper_r
      (B := N) (W := fun k => (W k).Ψ_W '' Metric.thickening (W k).r_W parabLens4D)
      hNlf (fun k => ?_) δW (fun k => (W k).small)
    have hz_col : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈ Metric.thickening (ρ k) parabLensBdry4D :=
      Metric.self_subset_thickening (hρ0 k) _ hz0
    have hz_W : parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0]) ∈ Metric.thickening (W k).r_W parabLens4D :=
      Metric.self_subset_thickening (W k).hrW_pos _ hz1
    have hEq : (W k).Ψ_W (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])) =
        Φ k (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])) :=
      (W k).eq_parabSheetF 0 0 (by norm_num; linarith [(W k).hrtop_pos]) (by norm_num; linarith [(W k).hrtop_pos])
    exact ⟨Φ k (parabSheetF (WithLp.toLp 2 ![(0 : ℝ), 0])),
      interior_subset (hsubN k ⟨_, hz_col, rfl⟩), ⟨_, hz_W, hEq⟩⟩
  exact ⟨{
    D := D, N := N, orient := b, ρ_c := ρ, Φ_col := Φ, W := W, c := c, ρ_cl := ρ_cl
    N_compact := hNcpt, image_sub := hIN, N_avoid := hNavoid, N_pw := hNpw
    N_lf := hNlf, N_small := hNsmall, ρ_c_pos := hρ0, ρ_c_lt := hρlt
    Φ_smooth := hsm, Φ_inj := hinj, Φ_bij := hbij, Φ_sub := hsubN
    Φ_F := hF, Φ_G := hG, W_lf := hW_lf, inner_transverse := htrF_in
    inner_finite := hfinF_in, c_pos := hc0, c_le := hcle, ρ_cl_pos := hρcl0
    ρ_cl_le := hρcl_le, model_F_core := hFc, model_G_core := hGc
    model_in_obstacle := himg, clean := hclean, G_transverse := htrG_in
    G_finite := hfinG_in, avoid_dp := havoid_in
    whole_F_tr := hwholeF, whole_G_tr := hwholeG, whole_avoid_dp := hwholeDP
    clean_sheets := hclean_sh, env_finite := henv }, hdisj_for⟩

end ForeignArcAvoidingWholeFamily

/-! ## Section 3: Pre-Stage-3 Bundle (`CF`, `F`, Clean Corner Charts `C_k`, `col`, `R`, `excision`, `D₀`) -/

section PreStage3Bundle

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- **Complete Pre-Stage-3 Geometric Bundle**:
Packages `CF` (pre-collar `Z_fill`), foreign-arc-avoiding `F : SwarmW04GWholeFamily A`,
clean corner charts `cornerChart k` (valid on `closedBall 0 4`, disjoint from `CF.Z_fill` and
foreign `F.W l`, with `no_other_dp` and exact quarter-plane agreement), `04H_ThinF` collar `col`
and reframed family `R`, relative collar `excision`, sub-lens radii `ε_lens k`, AND raw inner
Whitney discs `D₀ k`! -/
structure SwarmW11PreStage3Bundle
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) where
  CF : SwarmW11CanonicalGFillings A
  F : SwarmW04GWholeFamily A
  F_avoid_foreign : ∀ k l : F.D.κ, k ≠ l → Disjoint ((F.W k).wCore '' parabLens2D) (F.D.image l)
  -- Clean corner charts `cornerChart k` on `closedBall 0 4` (with `cornerSide = true`):
  ε_c : F.D.κ → ℝ
  hε_c_pos : ∀ k, 0 < ε_c k
  hε_c_le : ∀ k, ε_c k ≤ 1 / 64
  cornerChart : ∀ k : F.D.κ, SmoothTransverseChart r (stage4PieceRadius_A3 η_fill) K
    (Set.range (A.F (F.D.pair k).firstDisc).core)
    (Set.range (A.F (F.D.pair k).secondDisc).core)
    ((A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint true))
  corner_scaledEmbed_eq : ∀ k, ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
    (cornerChart k).chart.scaledEmbed z = F.Φ_col k (close2CornerEmbedUnit true (ε_c k • z))
  corner_imgBall_sub_N : ∀ k, (cornerChart k).chart.imgBall ⊆ interior (F.N k)
  corner_obs_iff : ∀ k, ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
    (cornerChart k).chart.scaledEmbed z ∈ stage3WhitneyObstacle P A.F ↔ z ∈ PlaneA ∪ PlaneB
  corner_planeA_ball4 : ∀ k, ∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ∈ PlaneA →
    (cornerChart k).chart.scaledEmbed z ∈ Set.range (A.F (F.D.pair k).firstDisc).core
  corner_planeB_ball4 : ∀ k, ∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ∈ PlaneB →
    (cornerChart k).chart.scaledEmbed z ∈ Set.range (A.F (F.D.pair k).secondDisc).core
  corner_no_other_dp : ∀ k, ∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ≠ 0 →
    ∀ i j (x y : ClosedD2), (i, x) ≠ (j, y) →
      (A.F i).core x = (cornerChart k).chart.scaledEmbed z →
      (A.F j).core y ≠ (cornerChart k).chart.scaledEmbed z
  corner_disj_Z_fill : ∀ k, Disjoint (cornerChart k).chart.imgBall CF.Z_fill
  corner_disj_foreign_W : ∀ k l, k ≠ l →
    Disjoint (cornerChart k).chart.imgBall ((F.W l).wCore '' parabLens2D)
  corner_whitneyQuarter_eq : ∀ k, ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
    z ∈ ModelWhitneyQuarter →
    (cornerChart k).chart.scaledEmbed z = (F.W k).Ψ_W (close2CornerEmbedUnit true (ε_c k • z))
  corner_strip_sub : ∀ k i (x : ClosedD2), (A.F i).core x ∈ (cornerChart k).chart.imgBall →
    ∃ b : Bool, pairArcIndex A F.D.pair (k, b) = i ∧
      |((F.D.stripMap k b).symm x.1) 0| ≤ 1 / 4 + F.D.stripMargin k b / 2 ∧
      |((F.D.stripMap k b).symm x.1) 1 - F.D.stripY k b| ≤ F.D.stripMargin k b / 2
  -- Inner clean-margin `δ_in k` and sub-lens parameter `ε_lens k`:
  δ_in : F.D.κ → ℝ
  hδ_in_pos : ∀ k, 0 < δ_in k
  ε_lens : F.D.κ → ℝ
  hε_lens_pos : ∀ k, 0 < ε_lens k
  hε_lens_lt : ∀ k, ε_lens k < 1 / 8
  hε_lens_15 : ∀ k, 15 * ε_lens k < δ_in k
  hε_c_sep_lens : ∀ k, 20 * ε_c k < ε_lens k
  -- `04H_ThinF` collar data, reframed family `R`, and relative collar excision:
  col : SwarmW04HCollarData A
  col_D_eq : col.D = F.D
  col_N_eq : ∀ k, col.N (col_D_eq ▸ k) = F.N k
  col_Φ_eq : ∀ k, col.Φ_col (col_D_eq ▸ k) = F.Φ_col k
  col_r_e_lt_corner : ∀ k, col.r_e (col_D_eq ▸ k) < ε_c k / 16
  col_r_e_le_top : ∀ k, col.r_e (col_D_eq ▸ k) ≤ (F.W k).r_top
  col_collarExt_eq_W : ∀ k, ∀ z ∈ close2CollarDomain,
    col.collarExt (col_D_eq ▸ k) z = (F.W k).Ψ_W (close2CollarEmbed (col.r_e (col_D_eq ▸ k)) z)
  col_sub_lens_coreParam : ∀ k,
    lensInnerMap (ε_lens k) '' Metric.closedBall (0 : Euc 2) (1 + ε_lens k ^ 2 / 8) ⊆
      swarmW04GCoreParam (col.r_e (col_D_eq ▸ k)) '' Metric.ball (0 : Euc 2) (3 / 8)
  col_disj_foreign_W : ∀ k l, k ≠ l →
    Disjoint (Set.range (col.outerCollar (col_D_eq ▸ k)).collarMap) ((F.W l).wCore '' parabLens2D)
  col_tubNhd_disj_collar : ∀ k l,
    Disjoint ((cornerChart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1)
      (Set.range (col.outerCollar (col_D_eq ▸ l)).collarMap)
  col_strip_sub : ∀ k i (x : ClosedD2), (A.F i).core x ∈ Set.range (col.outerCollar (col_D_eq ▸ k)).collarMap →
    ∃ b : Bool, pairArcIndex A F.D.pair (k, b) = i ∧
      |((F.D.stripMap k b).symm x.1) 0| ≤ 1 / 4 + F.D.stripMargin k b / 2 ∧
      |((F.D.stripMap k b).symm x.1) 1 - F.D.stripY k b| ≤ F.D.stripMargin k b / 2
  R : SwarmW04HThinFReframedFamily col
  excision : P1ARelativeCollarExcision
    (fun k => (col.outerCollar k).collarMap '' outerCollarClosedHalf) r η_fill
    (stage3WhitneyObstacle P A.F)
  -- Raw inner Whitney discs `D₀ k` matching `col.b_W k` and `col.outerCollar k`:
  b₀ : F.D.κ → FramedDiskBoundary M K
  b₀_map_eq : ∀ k, (b₀ k).map = (col.b_W (col_D_eq ▸ k)).map
  D₀ : ∀ k, CInfFramedDisc (b₀ k)
  D₀_core_eq : ∀ k (x : ClosedD2), (D₀ k).core x =
    (F.W k).wCore (swarmW04GCoreParam (col.r_e (col_D_eq ▸ k)) x)
  D₀_range_sub_W : ∀ k, Set.range (D₀ k).framing ⊆
    (F.W k).Ψ_W '' Metric.thickening (F.W k).r_W parabLens4D
  D₀_inner_match : ∀ k (p : outerCollarAnnulus) (hp : ‖(p.1.1 : Euc 2)‖ ≤ 1 / 2),
    (col.outerCollar (col_D_eq ▸ k)).collarMap p = (D₀ k).framing (preparedInnerHandle p hp)
  D₀_band_inj : ∀ k (p q : StandardHandle),
    (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → (7 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖ →
    (D₀ k).framing p = (D₀ k).framing q → p = q
  D₀_band_own_clear : ∀ k (p : StandardHandle),
    (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
    (D₀ k).framing p ∉ (col.outerCollar (col_D_eq ▸ k)).collarMap '' outerCollarClosedHalf
  D₀_band_foreign_clear : ∀ k l, k ≠ l → ∀ p : StandardHandle,
    (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (D₀ k).framing p ∉ Set.range (col.outerCollar (col_D_eq ▸ l)).collarMap
  D₀_band_disj_other_D₀ : ∀ k l, k ≠ l → ∀ (x : ClosedD2),
    (7 / 16 : ℝ) ≤ ‖(x : Euc 2)‖ → (D₀ k).core x ∉ Set.range (D₀ l).core
  D₀_band_eq_collarExt : ∀ k (p : StandardHandle),
    (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (D₀ k).framing p = col.collarExt (col_D_eq ▸ k) (euc2ProdToEuc4 ((1 / 2 : ℝ) • (p.1 : Euc 2), (p.2 : Euc 2)))
  corner_disj_own_subLens : ∀ k,
    Disjoint (cornerChart k).chart.imgBall
      ((F.W k).wCore '' (lensInnerMap (ε_lens k) '' Metric.closedBall (0 : Euc 2) (1 + ε_lens k ^ 2 / 8)))
  col_disj_own_subLens : ∀ k,
    Disjoint (Set.range (col.outerCollar (col_D_eq ▸ k)).collarMap)
      ((F.W k).wCore '' (lensInnerMap (ε_lens k) '' Metric.closedBall (0 : Euc 2) (1 + ε_lens k ^ 2 / 8)))
  D₀_band_disj_own_subLens : ∀ k (p : StandardHandle),
    (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (D₀ k).framing p ∉
      (F.W k).wCore '' (lensInnerMap (ε_lens k) '' Metric.closedBall (0 : Euc 2) (1 + ε_lens k ^ 2 / 8))
  col_tw_inj : ∀ k,
    Set.InjOn (fun z : Euc4 => F.Φ_col k (topTwistDiffeo (F.W k).m z))
      (Metric.thickening (δ_in k) parabLensBdry4D)
  col_W_eq_topTwist : ∀ k, ∀ z ∈ Metric.thickening (δ_in k) parabLensBdry4D,
    (F.W k).Ψ_W z = F.Φ_col k (topTwistDiffeo (F.W k).m z)
  col_r_e_lt_δin : ∀ k, col.r_e (col_D_eq ▸ k) < δ_in k / 2
  hε_c_lt_δin : ∀ k, 16 * ε_c k < δ_in k
  D₀_GP0 : ∀ k, SwarmW04EDiscGP0 A (D₀ k)
  -- ALL self-dp, `A.F`-hits, `A.G`-hits, and foreign `F.W l`-hits of `D₀ k` lie strictly inside the sub-lens `ball 0 (1 - ε_lens^2)`!
  D₀_hits_in_subLens : ∀ k (x : ClosedD2),
    ((∃ y : ClosedD2, y ≠ x ∧ (D₀ k).core x = (D₀ k).core y) ∨
     (D₀ k).core x ∈ (⋃ i, Set.range (A.F i).core) ∨
     (D₀ k).core x ∈ (⋃ i, Set.range (A.G i).core) ∨
     (∃ l : F.D.κ, l ≠ k ∧ (D₀ k).core x ∈ (F.W l).wCore '' parabLens2D)) →
    swarmW04GCoreParam (col.r_e (col_D_eq ▸ k)) x ∈
      lensInnerMap (ε_lens k) '' Metric.ball (0 : Euc 2) (1 - ε_lens k ^ 2)

omit [SecondCountableTopology M] in
private lemma swarmW11_tr_transport (orient : SmoothOrientation4D M) {δW : ControlRadius}
    {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW K_fill ρ_c Φ_col)
    {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {β : Euc 2 → M} {z y : Euc 2} (hz : ‖z‖ ≤ 1)
    (hEq : W.wCore (swarmW04GCoreParam r_e z) = β y)
    (htr : IsManifoldTransverseAt 4 W.wCore β (swarmW04GCoreParam r_e z) y) :
    manifoldTransverseSign4D orient (fun v => W.wCore (swarmW04GCoreParam r_e v)) β z y ≠ 0 := by
  obtain ⟨hd, hb⟩ := swarmW04G_bijective_fderiv_coreParam hr hr4 z
  have hint := swarmW04G_coreParam_mem_intLens hr hr4 hz
  have hlens : swarmW04LensLift (swarmW04GCoreParam r_e z) ∈ Metric.thickening W.r_W parabLens4D :=
    Metric.self_subset_thickening W.hrW_pos _ ⟨rfl, rfl, hint.1.le, hint.2.1.le, hint.2.2.le⟩
  have hfun : (fun v => W.wCore (swarmW04GCoreParam r_e v)) = W.wCore ∘ swarmW04GCoreParam r_e := rfl
  rw [hfun, manifoldTransverseSign4D_comp_diffeo_left orient
    (h := swarmW04GCoreParam r_e) (x := z)
    (swarmW04E_wCore_chart_diff W hlens) hd (det_ne_zero_of_bijective_euc2 hb)]
  refine mul_ne_zero ?_ ((manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mpr htr)
  split_ifs <;> norm_num

omit [SecondCountableTopology M] in
private lemma swarmW11_bij_comp_euc4 {Φ : Euc4 → M} {g : Euc4 → Euc4} {U V : Set Euc4}
    (hU : IsOpen U) (hV : IsOpen V)
    (hΦ : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ V)
    (hg : ContDiffOn ℝ ∞ g U) (hmap : Set.MapsTo g U V)
    (hΦ_bij : ∀ y ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hg_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ g z))
    {z : Euc4} (hz : z ∈ U) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 ((Φ ∘ g) z) ∘ (Φ ∘ g)) z) :=
  swarmW04D_bij_comp (hΦ.contMDiffAt (hV.mem_nhds (hmap hz))) (hΦ_bij _ (hmap hz))
    ((hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) (hg_bij z hz)

private lemma swarmW11_parabLensBdry4D_sub_image
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04GWholeFamily A) (k : F.D.κ) :
    F.Φ_col k '' parabLensBdry4D ⊆ F.D.image k := by
  rintro _ ⟨z, ⟨hz0, hz3, hz1, hzF | hzG⟩, rfl⟩
  · have hpt : z = parabSheetF (WithLp.toLp 2 ![z 1, (0 : ℝ)]) := by
      ext i; fin_cases i <;> simp [parabSheetF, hz0, hz3, hzF]
    rw [hpt, F.Φ_F k (z 1) 0 (by linarith [F.ρ_c_pos k]) (by rw [abs_zero]; exact div_pos (F.ρ_c_pos k) (by norm_num))]
    let s : ℝ := (1 + z 1) / 2
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [s]; exact ⟨by linarith [(abs_le.mp hz1).1], by linarith [(abs_le.mp hz1).2]⟩
    refine Or.inl ⟨⟨s, hs_mem⟩, ?_⟩
    have hbase : F.D.firstStripBase k (flipEuc2 (F.orient k) (WithLp.toLp 2 ![z 1, (0 : ℝ)])) =
        ((F.D.sideParam k true ⟨s, hs_mem⟩ : ClosedD2) : Euc 2) := by
      change F.D.stripMap k true (stage3ArcAffine (F.D.stripY k true) false
        (flipEuc2 (F.orient k) (WithLp.toLp 2 ![z 1, (0 : ℝ)]))) =
        F.D.stripMap k true (stripLine (F.D.stripY k true) ⟨s, hs_mem⟩)
      congr 1
      ext j; fin_cases j <;>
        (unfold stage3ArcAffine flipEuc2 stripLine; dsimp only [s];
          cases F.orient k <;> simp <;> ring)
    have hz4 : (WithLp.toLp 2 ![z 1, (0 : ℝ), 0, 0] : Euc4) =
        euc2ProdToEuc4 (WithLp.toLp 2 ![z 1, (0 : ℝ)], 0) := by ext j; fin_cases j <;> rfl
    unfold Stage3DiscWhitneyArcs_A4.orientedFirstStripMap Stage3DiscWhitneyArcs_A4.firstStripMap
      stage3StripBaseLift Stage3DiscWhitneyArcs_A4.sideArc
    rw [hz4]; simp only [Function.comp_apply, ContinuousMap.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    have harg : euc2ProdToEuc4 (F.D.firstStripBase k (flipEuc2 (F.orient k) (WithLp.toLp 2 ![z 1, (0 : ℝ)])), 0) =
        handleToEuc4 (F.D.sideParam k true ⟨s, hs_mem⟩, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      rw [hbase]; rfl
    rw [harg]
    exact ((A.F (F.D.pair k).firstDisc).extMap_eq _).symm
  · have hpt : z = parabSheetG (WithLp.toLp 2 ![(0 : ℝ), z 1]) := by
      ext i; fin_cases i <;> simp [parabSheetG, hz0, hz3, hzG]
    rw [hpt, F.Φ_G k 0 (z 1) (by linarith [F.ρ_c_pos k]) (by rw [abs_zero]; exact div_pos (F.ρ_c_pos k) (by norm_num))]
    let s : ℝ := (1 + z 1) / 2
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp only [s]; exact ⟨by linarith [(abs_le.mp hz1).1], by linarith [(abs_le.mp hz1).2]⟩
    refine Or.inr ⟨⟨s, hs_mem⟩, ?_⟩
    have hbase : F.D.secondStripBase k (WithLp.toLp 2 ![(0 : ℝ), z 1]) =
        ((F.D.sideParam k false ⟨s, hs_mem⟩ : ClosedD2) : Euc 2) := by
      change F.D.stripMap k false (stage3ArcAffine (F.D.stripY k false) true (WithLp.toLp 2 ![(0 : ℝ), z 1])) =
        F.D.stripMap k false (stripLine (F.D.stripY k false) ⟨s, hs_mem⟩)
      congr 1; dsimp only [s]; ext j; fin_cases j <;> simp [stage3ArcAffine, stripLine] <;> ring
    have hz4 : (WithLp.toLp 2 ![(0 : ℝ), z 1, 0, 0] : Euc4) =
        euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), z 1], 0) := by ext j; fin_cases j <;> rfl
    unfold Stage3DiscWhitneyArcs_A4.secondStripMap stage3StripBaseLift Stage3DiscWhitneyArcs_A4.sideArc
    rw [hz4]; simp only [Function.comp_apply, ContinuousMap.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    have harg : euc2ProdToEuc4 (F.D.secondStripBase k (WithLp.toLp 2 ![(0 : ℝ), z 1]), 0) =
        handleToEuc4 (F.D.sideParam k false ⟨s, hs_mem⟩, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      rw [hbase]; rfl
    rw [harg]
    exact ((A.F (F.D.pair k).secondDisc).extMap_eq _).symm

private lemma swarmW11_exists_subLens_return_margin
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (F : SwarmW04GWholeFamily A) (k : F.D.κ) {ε δ_dp : ℝ}
    (hε0 : 0 < ε) (hε8 : ε < 1 / 8) (hδ0 : 0 < δ_dp)
    (hsub_int : lensInnerMap ε '' Metric.closedBall (0 : Euc 2) (1 + ε ^ 2 / 8) ⊆ parabLensInt2D)
    (hδ_dp : ∀ p ∈ Metric.thickening δ_dp parabLensBdry2D, p ∈ parabLens2D →
      ∀ q ∈ parabLens2D, p ≠ q → (F.W k).wCore p ≠ (F.W k).wCore q) :
    ∃ r_ret ρ'' : ℝ, 0 < r_ret ∧ r_ret ≤ F.ρ_cl k ∧ 0 < ρ'' ∧
      topTwistDiffeo (F.W k).m '' Metric.thickening ρ'' parabLensBdry4D ⊆
        Metric.thickening r_ret parabLensBdry4D ∧
      Disjoint (F.Φ_col k '' Metric.thickening r_ret parabLensBdry4D)
        ((F.W k).wCore '' (lensInnerMap ε '' Metric.closedBall (0 : Euc 2) (1 + ε ^ 2 / 8))) := by
  have hεsq : ε ^ 2 < 1 / 64 := by nlinarith
  have hdom : ∀ u ∈ Metric.closedBall (0 : Euc 2) (1 + ε ^ 2 / 8), u 0 ^ 2 < 1 + ε ^ 2 := fun u hu => by
    have h0 : |u 0| ≤ 1 + ε ^ 2 / 8 :=
      ((Real.norm_eq_abs (u 0)).symm.trans_le (PiLp.norm_apply_le u (0 : Fin 2))).trans (mem_closedBall_zero_iff.mp hu)
    rw [← sq_abs (u 0)]; nlinarith [abs_nonneg (u 0), sq_pos_of_pos hε0]
  have hL_cpt : IsCompact (lensInnerMap ε '' Metric.closedBall (0 : Euc 2) (1 + ε ^ 2 / 8)) :=
    (isCompact_closedBall _ _).image_of_continuousOn ((lensInnerMap_contDiffOn hε0).continuousOn.mono hdom)
  let K_sub : Set M := (F.W k).wCore '' (lensInnerMap ε '' Metric.closedBall (0 : Euc 2) (1 + ε ^ 2 / 8))
  have hK_cl : IsClosed K_sub :=
    (hL_cpt.image_of_continuousOn
      ((swarmW04_wCore_contMDiffOn (F.W k)).continuousOn.mono fun p hp =>
        let hpi := parabLensInt2D_subset_parabLens2D (hsub_int hp)
        Metric.self_subset_thickening (F.W k).hrW_pos _ ⟨rfl, rfl, hpi.1, hpi.2.1, hpi.2.2⟩)).isClosed
  have hopen : IsOpen (Metric.thickening (F.ρ_cl k) parabLensBdry4D ∩ (F.Φ_col k) ⁻¹' K_subᶜ) :=
    ((F.Φ_smooth k).mono (Metric.thickening_mono (F.ρ_cl_le k) _)).continuousOn.isOpen_inter_preimage
      Metric.isOpen_thickening hK_cl.isOpen_compl
  have hbdry_in : parabLensBdry4D ⊆ Metric.thickening (F.ρ_cl k) parabLensBdry4D ∩ (F.Φ_col k) ⁻¹' K_subᶜ := by
    intro z hz
    refine ⟨Metric.self_subset_thickening (F.ρ_cl_pos k) _ hz, ?_⟩
    rintro ⟨p, hp, hEq⟩
    let q : Euc 2 := WithLp.toLp 2 ![z 1, z 2]
    have hqb : q ∈ parabLensBdry2D := ⟨hz.2.2.1, hz.2.2.2⟩
    have hq_lens : q ∈ parabLens2D := by
      have hz1sq : z 1 ^ 2 ≤ 1 := by rw [← sq_abs (z 1)]; nlinarith [abs_nonneg (z 1), hz.2.2.1]
      rcases hz.2.2.2 with hF | hG
      · exact ⟨hz.2.2.1, hF.ge, by change z 2 ≤ 1 - z 1 ^ 2; linarith⟩
      · exact ⟨hz.2.2.1, by change z 1 ^ 2 - 1 ≤ z 2; linarith, hG.le⟩
    have hlift : swarmW04LensLift q = z := by ext i; fin_cases i <;> simp [swarmW04LensLift, q, hz.1, hz.2.1]
    have htw_z : topTwistDiffeo (F.W k).m z = z := by
      rcases hz.2.2.2 with hF | hG
      · have : z = parabSheetF (WithLp.toLp 2 ![z 1, (0 : ℝ)]) := by
          ext i; fin_cases i <;> simp [parabSheetF, hz.1, hz.2.1, hF]
        rw [this]; exact topTwistDiffeo_fixes_parabSheetF _ _ _
      · have : z = parabSheetG (WithLp.toLp 2 ![(0 : ℝ), z 1]) := by
          ext i; fin_cases i <;> simp [parabSheetG, hz.1, hz.2.1, hG]
        rw [this]; exact topTwistDiffeo_fixes_parabSheetG _ _ _
    have hWq : (F.W k).wCore q = F.Φ_col k z := by
      change (F.W k).Ψ_W (swarmW04LensLift q) = _
      rw [hlift, (F.W k).eq_topTwist_near_bdry z (Metric.self_subset_thickening (F.W k).hrtop_pos _ hz), htw_z]
    have hpi := hsub_int hp
    have hqp : q ≠ p := fun h => by
      subst h
      rcases hqb.2 with hF | hG <;> linarith [hpi.2.1, hpi.2.2]
    exact hδ_dp q (Metric.self_subset_thickening hδ0 _ hqb) hq_lens p (parabLensInt2D_subset_parabLens2D hpi)
      hqp (hWq.trans hEq.symm)
  obtain ⟨r₀, hr₀0, hr₀sub⟩ := isCompact_parabLensBdry4D.exists_thickening_subset_open hopen hbdry_in
  let r_ret := min r₀ (F.ρ_cl k)
  have hr_ret0 : 0 < r_ret := lt_min hr₀0 (F.ρ_cl_pos k)
  have hr_ret_le : r_ret ≤ F.ρ_cl k := min_le_right _ _
  have hdisj : Disjoint (F.Φ_col k '' Metric.thickening r_ret parabLensBdry4D) K_sub := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hm
    exact (hr₀sub (Metric.thickening_mono (min_le_left _ _) _ hz)).2 hm
  obtain ⟨ρ'', hρ''0, _, hmaps, _, _⟩ := topTwistDiffeo_inv_on_thickening (F.W k).m
    (lt_min hr_ret0 (by norm_num : (0 : ℝ) < 1 / 8))
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num : (1 / 8 : ℝ) < 1 / 4))
  exact ⟨r_ret, ρ'', hr_ret0, hr_ret_le, hρ''0, hmaps.trans (Metric.thickening_mono (min_le_left _ _) _), hdisj⟩

set_option maxHeartbeats 2400000 in
/-- **Unconditional Existence of `SwarmW11PreStage3Bundle A`**! -/
theorem swarmW11_exists_preStage3Bundle
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    Nonempty (SwarmW11PreStage3Bundle A) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : CompactSpace StandardHandle := inferInstance
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
  have : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  obtain ⟨CF⟩ := swarmW11_exists_canonicalGFillings A
  obtain ⟨F, hF_for⟩ := swarmW11_exists_wholeFamily_avoidForeignArcs A
  -- Helper: `parabLens2D` is compact.
  have hPL2_cpt : IsCompact parabLens2D := by
    let proj : Euc4 → Euc 2 := fun z => WithLp.toLp 2 ![z 1, z 2]
    have hcont : Continuous proj :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous)
    have hPL4_cpt : IsCompact parabLens4D := by
      refine (isCompact_closedBall (0 : Euc4) 3).of_isClosed_subset ?_ ?_
      · have hp : ∀ i : Fin 4, Continuous (fun z : Euc4 => z i) := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
        exact (isClosed_eq (hp 0) continuous_const).inter
          ((isClosed_eq (hp 3) continuous_const).inter
            ((isClosed_le (hp 1).abs continuous_const).inter
              ((isClosed_le (((hp 1).pow 2).sub continuous_const) (hp 2)).inter
                (isClosed_le (hp 2) (continuous_const.sub ((hp 1).pow 2))))))
      · intro z ⟨h0, h3, h1, hlo, hhi⟩
        rw [mem_closedBall_zero_iff]
        have h1sq : z 1 ^ 2 ≤ 1 := by rw [← sq_abs (z 1)]; nlinarith [abs_nonneg (z 1)]
        have h2abs : |z 2| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        have h2sq : z 2 ^ 2 ≤ 1 := by rw [← sq_abs (z 2)]; nlinarith [abs_nonneg (z 2)]
        have hsq : ‖z‖ ^ 2 ≤ 3 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp only [Real.norm_eq_abs, sq_abs, h0, h3]; nlinarith
        nlinarith [norm_nonneg z]
    have heq : parabLens2D = proj '' parabLens4D := by
      ext p; constructor
      · rintro ⟨h1, hlo, hhi⟩
        exact ⟨WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0], ⟨rfl, rfl, h1, hlo, hhi⟩, by ext i; fin_cases i <;> rfl⟩
      · rintro ⟨z, ⟨_, _, h1, hlo, hhi⟩, rfl⟩; exact ⟨h1, hlo, hhi⟩
    rw [heq]; exact hPL4_cpt.image hcont
  -- Step 1: Per-pair clean radii `r_env k`, `δ_dp k`, `δ_in k`, `ε_lens k`, `r_lens k`, `ε_c k`, and clean corner charts!
  have hW_core_lf : LocallyFinite (fun l : F.D.κ => (F.W l).wCore '' parabLens2D) :=
    F.W_lf.subset fun l => by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨swarmW04LensLift p, Metric.self_subset_thickening (F.W l).hrW_pos _ ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩, rfl⟩
  have hW_core_cpt : ∀ l : F.D.κ, IsCompact ((F.W l).wCore '' parabLens2D) := fun l =>
    hPL2_cpt.image_of_continuousOn
      ((swarmW04_wCore_contMDiffOn (F.W l)).continuousOn.mono fun p hp =>
        Metric.self_subset_thickening (F.W l).hrW_pos _ ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩)
  -- Per-pair `r_env k` separating `Φ_col k '' thickening (r_env k) parabLensBdry4D` from `CF.Z_fill ∪ ⋃ l ≠ k, W_l.core`.
  have hr_env_ex : ∀ k : F.D.κ, ∃ r_env : ℝ, 0 < r_env ∧ r_env ≤ F.ρ_cl k ∧
      Disjoint (F.Φ_col k '' Metric.thickening r_env parabLensBdry4D)
        (CF.Z_fill ∪ ⋃ l : {l : F.D.κ // l ≠ k}, (F.W l.1).wCore '' parabLens2D) := by
    intro k
    let E_for : Set M := ⋃ l : {l : F.D.κ // l ≠ k}, (F.W l.1).wCore '' parabLens2D
    have hE_for_cl : IsClosed E_for :=
      (hW_core_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun l => (hW_core_cpt l.1).isClosed
    have hE_cl : IsClosed (CF.Z_fill ∪ E_for) := CF.isClosed_Z_fill.union hE_for_cl
    have hbdry_sub_obs : F.Φ_col k '' parabLensBdry4D ⊆ stage3WhitneyObstacle P A.F := by
      refine (swarmW11_parabLensBdry4D_sub_image F k).trans ?_
      rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨pairArcIndex A F.D.pair (k, true), F.D.sideParam k true t, rfl⟩)
      · exact Or.inr (mem_iUnion.mpr ⟨pairArcIndex A F.D.pair (k, false), F.D.sideParam k false t, rfl⟩)
    have hpre_open : IsOpen (Metric.thickening (F.ρ_cl k) parabLensBdry4D ∩ (F.Φ_col k) ⁻¹' (CF.Z_fill ∪ E_for)ᶜ) :=
      ((F.Φ_smooth k).mono (Metric.thickening_mono (F.ρ_cl_le k) _)).continuousOn.isOpen_inter_preimage
        Metric.isOpen_thickening hE_cl.isOpen_compl
    have hbdry_in : parabLensBdry4D ⊆ Metric.thickening (F.ρ_cl k) parabLensBdry4D ∩ (F.Φ_col k) ⁻¹' (CF.Z_fill ∪ E_for)ᶜ := by
      intro z hz
      refine ⟨Metric.self_subset_thickening (F.ρ_cl_pos k) _ hz, fun hmem => ?_⟩
      rcases hmem with hZ | hFor
      · exact Set.disjoint_left.mp CF.disjoint_Z_fill_obs hZ (hbdry_sub_obs ⟨z, hz, rfl⟩)
      · obtain ⟨⟨l, hlk⟩, hW⟩ := mem_iUnion.mp hFor
        exact Set.disjoint_left.mp (hF_for l k hlk) hW (swarmW11_parabLensBdry4D_sub_image F k ⟨z, hz, rfl⟩)
    obtain ⟨r₀, hr₀0, hr₀sub⟩ := isCompact_parabLensBdry4D.exists_thickening_subset_open hpre_open hbdry_in
    refine ⟨min r₀ (F.ρ_cl k), lt_min hr₀0 (F.ρ_cl_pos k), min_le_right _ _, ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hmem
    exact (hr₀sub (Metric.thickening_mono (min_le_left _ _) _ hz)).2 hmem
  choose r_env hr_env_pos hr_env_le hr_env_disj using hr_env_ex
  -- Double-point margin `δ_dp k` and finite other-DP margin around `p_k = Φ_col k (0, 1, 0, 0)`:
  choose δ_dp hδ_dp_pos hδ_dp using fun k => swarmW04G_exists_dp_margin (F.W k)
  -- Per-pair `r_no_dp k > 0`: no OTHER `A.F` double point lies inside `Φ_col k '' ball (0, 1, 0, 0) r_no_dp`.
  have hr_nodp_ex : ∀ k : F.D.κ, ∃ r_nd : ℝ, 0 < r_nd ∧ r_nd ≤ F.ρ_cl k ∧
      ∀ z ∈ Metric.ball (mkEuc4 0 1 0 0) r_nd, z ≠ mkEuc4 0 1 0 0 →
        ∀ i j (x y : ClosedD2), (i, x) ≠ (j, y) →
          (A.F i).core x = F.Φ_col k z → (A.F j).core y ≠ F.Φ_col k z := by
    intro k
    let p₀ : Euc4 := mkEuc4 0 1 0 0
    have hp₀_bdry : p₀ ∈ parabLensBdry4D := ⟨rfl, rfl, by norm_num [p₀], Or.inl (by norm_num [p₀])⟩
    have hpt_eq : F.Φ_col k p₀ = (A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint true) := by
      have hpt : p₀ = parabSheetF (WithLp.toLp 2 ![(1 : ℝ), 0]) := by ext i; fin_cases i <;> simp [p₀, parabSheetF]
      rw [hpt, F.Φ_F k 1 0 (by linarith [F.ρ_c_pos k]) (by rw [abs_zero]; exact div_pos (F.ρ_c_pos k) (by norm_num))]
      have hbase : F.D.firstStripBase k (flipEuc2 (F.orient k) (WithLp.toLp 2 ![(1 : ℝ), 0])) =
          ((F.D.sideParam k true (endParam true) : ClosedD2) : Euc 2) := by
        change F.D.stripMap k true (stage3ArcAffine (F.D.stripY k true) false
          (flipEuc2 (F.orient k) (WithLp.toLp 2 ![(1 : ℝ), 0]))) =
          F.D.stripMap k true (stripLine (F.D.stripY k true) (endParam true))
        congr 1; cases F.orient k <;> ext j <;> fin_cases j <;>
          simp [stripLine, endParam, stage3ArcAffine, flipEuc2] <;> norm_num
      have hz : (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0] : Euc4) = euc2ProdToEuc4 (WithLp.toLp 2 ![(1 : ℝ), 0], 0) := by
        ext j; fin_cases j <;> rfl
      unfold Stage3DiscWhitneyArcs_A4.orientedFirstStripMap Stage3DiscWhitneyArcs_A4.firstStripMap stage3StripBaseLift
      rw [hz]; simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
      have harg : euc2ProdToEuc4 (F.D.firstStripBase k (flipEuc2 (F.orient k) (WithLp.toLp 2 ![(1 : ℝ), 0])), 0) =
          handleToEuc4 (F.D.sideParam k true (endParam true), ⟨0, mem_closedBall_self zero_le_one⟩) := by
        rw [hbase]; rfl
      rw [harg, (A.F (F.D.pair k).firstDisc).extMap_eq _, F.D.sideParam_end k true true]; rfl
    -- Finite set of `F.D.κ` pairs whose `N l` meets `F.N k` (actually ONLY `l = k` by `F.N_pw`!):
    -- So the ONLY `A.F` double points inside `F.N k` are `pair k`'s two endpoints `true` and `false`!
    let q_neg : M := (A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint false)
    have hq_ne : F.Φ_col k p₀ ≠ q_neg := by
      rw [hpt_eq]
      intro hEq
      by_cases h1 : (F.D.pair k).firstPoint true = (F.D.pair k).firstPoint false
      · have hne : (true : Bool) ≠ false := by decide
        have := F.D.endpoint_inj (a₁ := (k, true, true)) (a₂ := (k, true, false))
          (by simp [Stage3WhitneyDoublePointPair.endpoint, h1])
        exact hne (by simp at this)
      · exact A.no_triple
          (Sum.inl ((F.D.pair k).firstDisc, (F.D.pair k).firstPoint true))
          (Sum.inl ((F.D.pair k).secondDisc, (F.D.pair k).secondPoint true))
          (Sum.inl ((F.D.pair k).firstDisc, (F.D.pair k).firstPoint false))
          (fun h => (F.D.pair k).distinct true (Sum.inl_injective h))
          (fun h => h1 (congrArg Prod.snd (Sum.inl_injective h)))
          (fun h => by
            have he := F.D.endpoint_inj (a₁ := (k, false, true)) (a₂ := (k, true, false))
              (by simpa [Stage3WhitneyDoublePointPair.endpoint] using Sum.inl_injective h)
            simp at he)
          ((F.D.pair k).same_image true) hEq
    have hopen : IsOpen (Metric.thickening (F.ρ_cl k) parabLensBdry4D ∩ (F.Φ_col k) ⁻¹' {q_neg}ᶜ) :=
      ((F.Φ_smooth k).mono (Metric.thickening_mono (F.ρ_cl_le k) _)).continuousOn.isOpen_inter_preimage
        Metric.isOpen_thickening isClosed_singleton.isOpen_compl
    have hp₀_in : p₀ ∈ Metric.thickening (F.ρ_cl k) parabLensBdry4D ∩ (F.Φ_col k) ⁻¹' {q_neg}ᶜ :=
      ⟨Metric.self_subset_thickening (F.ρ_cl_pos k) _ hp₀_bdry, hq_ne⟩
    obtain ⟨r₀, hr₀0, hr₀sub⟩ := Metric.isOpen_iff.mp hopen p₀ hp₀_in
    refine ⟨min r₀ (F.ρ_cl k), lt_min hr₀0 (F.ρ_cl_pos k), min_le_right _ _,
      fun z hz hzne i j x y hij hxi hyj => ?_⟩
    obtain ⟨l, s, hls | hls⟩ := F.D.covers i j x y hij (hxi.trans hyj.symm)
    · have hl_eq : l = k := by
        by_contra hlk
        have hmem_l : (A.F i).core x ∈ F.N l := by
          have : (A.F (F.D.pair l).firstDisc).core ((F.D.pair l).firstPoint s) = (A.F i).core x := by
            have h1 := congrArg Prod.fst hls.1; have h2 := congrArg Prod.snd hls.1
            dsimp only at h1 h2; subst h1; rw [h2]
          rw [← this]
          change (A.F (F.D.pair l).firstDisc).core ((F.D.pair l).endpoint true s).2 ∈ F.N l
          rw [← F.D.sideParam_end l true s]
          exact interior_subset (F.image_sub l (Or.inl ⟨endParam s, rfl⟩))
        have hmem_k : (A.F i).core x ∈ F.N k := by
          rw [hxi]
          exact interior_subset (F.Φ_sub k ⟨z, Metric.thickening_mono (F.ρ_cl_le k) _
            (hr₀sub (Metric.ball_subset_ball (min_le_left _ _) hz)).1, rfl⟩)
        exact Set.disjoint_left.mp (F.N_pw hlk) hmem_l hmem_k
      subst l
      have hval : F.Φ_col k z = (A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint s) := by
        have h1 := congrArg Prod.fst hls.1; have h2 := congrArg Prod.snd hls.1
        dsimp only at h1 h2; rw [← hxi]; subst h1; rw [h2]
      cases s
      · exact (hr₀sub (Metric.ball_subset_ball (min_le_left _ _) hz)).2 hval
      · rw [← hpt_eq] at hval
        exact hzne (F.Φ_inj k
          (Metric.thickening_mono (F.ρ_cl_le k) _ (hr₀sub (Metric.ball_subset_ball (min_le_left _ _) hz)).1)
          (Metric.self_subset_thickening (F.ρ_c_pos k) _ hp₀_bdry) hval)
    · have hl_eq : l = k := by
        by_contra hlk
        have hmem_l : (A.F j).core y ∈ F.N l := by
          have : (A.F (F.D.pair l).firstDisc).core ((F.D.pair l).firstPoint s) = (A.F j).core y := by
            have h1 := congrArg Prod.fst hls.1; have h2 := congrArg Prod.snd hls.1
            dsimp only at h1 h2; subst h1; rw [h2]
          rw [← this]
          change (A.F (F.D.pair l).firstDisc).core ((F.D.pair l).endpoint true s).2 ∈ F.N l
          rw [← F.D.sideParam_end l true s]
          exact interior_subset (F.image_sub l (Or.inl ⟨endParam s, rfl⟩))
        have hmem_k : (A.F j).core y ∈ F.N k := by
          rw [hyj]
          exact interior_subset (F.Φ_sub k ⟨z, Metric.thickening_mono (F.ρ_cl_le k) _
            (hr₀sub (Metric.ball_subset_ball (min_le_left _ _) hz)).1, rfl⟩)
        exact Set.disjoint_left.mp (F.N_pw hlk) hmem_l hmem_k
      subst l
      have hval : F.Φ_col k z = (A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint s) := by
        have h1 := congrArg Prod.fst hls.1; have h2 := congrArg Prod.snd hls.1
        dsimp only at h1 h2; rw [← hyj]; subst h1; rw [h2]
      cases s
      · exact (hr₀sub (Metric.ball_subset_ball (min_le_left _ _) hz)).2 hval
      · rw [← hpt_eq] at hval
        exact hzne (F.Φ_inj k
          (Metric.thickening_mono (F.ρ_cl_le k) _ (hr₀sub (Metric.ball_subset_ball (min_le_left _ _) hz)).1)
          (Metric.self_subset_thickening (F.ρ_c_pos k) _ hp₀_bdry) hval)
  choose r_nd hr_nd_pos hr_nd_le hr_nd using hr_nodp_ex
  -- Step 2: Set `δ_in k`, `ε_lens k`, `r_lens k`, and `ε_c k` cleanly!
  let δ_in : F.D.κ → ℝ := fun k => min (1 / 8) (min (r_env k) (min (δ_dp k) (F.W k).r_top))
  have hδ_in_pos : ∀ k, 0 < δ_in k := fun k =>
    lt_min (by norm_num) (lt_min (hr_env_pos k) (lt_min (hδ_dp_pos k) (F.W k).hrtop_pos))
  -- Also get `ρ'_top k` so `topTwistDiffeo (F.W k).m` maps `thickening (ρ'_top k)` inside `thickening (min (r_env k) (F.ρ_cl k))`!
  have htw_ex : ∀ k : F.D.κ, ∃ ρ'_top : ℝ, 0 < ρ'_top ∧ ρ'_top < 1 / 4 ∧
      topTwistDiffeo (F.W k).m '' Metric.thickening ρ'_top parabLensBdry4D ⊆
        Metric.thickening (min (r_env k) (F.ρ_cl k)) parabLensBdry4D ∧
      (∀ z ∈ Metric.thickening ρ'_top parabLensBdry4D,
        topTwistDiffeo (-(F.W k).m) (topTwistDiffeo (F.W k).m z) = z) ∧
      Set.InjOn (topTwistDiffeo (F.W k).m) (Metric.thickening ρ'_top parabLensBdry4D) := fun k => by
    have hlim0 : 0 < min (min (r_env k) (F.ρ_cl k)) (1 / 8) :=
      lt_min (lt_min (hr_env_pos k) (F.ρ_cl_pos k)) (by norm_num)
    have hlimlt : min (min (r_env k) (F.ρ_cl k)) (1 / 8) < 1 / 4 :=
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨ρ', hρ'0, hρ'le, hm, hinv, hinj⟩ := topTwistDiffeo_inv_on_thickening (F.W k).m hlim0 hlimlt
    exact ⟨ρ', hρ'0, lt_of_le_of_lt (hρ'le.trans (min_le_right _ _)) (by norm_num),
      hm.trans (Metric.thickening_mono (min_le_left _ _) _), hinv, hinj⟩
  choose ρ'_top hρ'top_pos hρ'top_lt htw_maps htw_inv htw_inj using htw_ex
  -- Refine `δ_in k` to also be `≤ ρ'_top k` so `W.Ψ_W = Φ ∘ topTwist` maps `thickening (δ_in k)` cleanly!
  let δ_in' : F.D.κ → ℝ := fun k => min (δ_in k) (ρ'_top k)
  have hδ_in'_pos : ∀ k, 0 < δ_in' k := fun k => lt_min (hδ_in_pos k) (hρ'top_pos k)
  let ε_lens : F.D.κ → ℝ := fun k => min (1 / 16) (δ_in' k / 32)
  have hε_lens_pos : ∀ k, 0 < ε_lens k := fun k => lt_min (by norm_num) (div_pos (hδ_in'_pos k) (by norm_num))
  have hε_lens_lt : ∀ k, ε_lens k < 1 / 8 := fun k => lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_lens_15 : ∀ k, 15 * ε_lens k < δ_in' k := fun k => by
    have h := min_le_right (1 / 16 : ℝ) (δ_in' k / 32); linarith [hδ_in'_pos k]
  choose r_lens hr_lens_pos hr_lens_disj hr_lens_int using
    fun k => swarmW11_exists_lensInnerMap_margin (hε_lens_pos k) (hε_lens_lt k)
  choose r_ret ρ''_top hr_ret_pos hr_ret_le hρ''_pos htw_ret_maps hr_ret_disj using
    fun k => swarmW11_exists_subLens_return_margin F k (hε_lens_pos k) (hε_lens_lt k)
      (hδ_dp_pos k) (hr_lens_int k) (hδ_dp k)
  -- Corner chart scale `ε_c k` (strictly below `ε_lens k / 32`, `r_env k / 32`, `r_ret k / 32`, `r_nd k / 32`, `W.r_top / 32`, `δ_in' k / 32`, `ρ_cl / 128`, `stripRadius / 128`):
  let ε_c : F.D.κ → ℝ := fun k =>
    min (1 / 64) (min (ε_lens k / 32) (min (r_env k / 32) (min (r_nd k / 32)
      (min ((F.W k).r_top / 32) (min (F.ρ_cl k / 128) (min (F.D.stripRadius k / 128)
        (min (r_ret k / 32) (δ_in' k / 32))))))))
  have hε_c_pos : ∀ k, 0 < ε_c k := fun k =>
    lt_min (by norm_num) (lt_min (by linarith only [hε_lens_pos k]) (lt_min (by linarith only [hr_env_pos k])
      (lt_min (by linarith only [hr_nd_pos k]) (lt_min (by linarith only [(F.W k).hrtop_pos])
        (lt_min (by linarith only [F.ρ_cl_pos k]) (lt_min (by linarith only [F.D.stripRadius_pos k])
          (lt_min (by linarith only [hr_ret_pos k]) (by linarith only [hδ_in'_pos k]))))))))
  have hε_c_le : ∀ k, ε_c k ≤ 1 / 64 := fun k => min_le_left _ _
  have hε_c_sep_lens : ∀ k, 20 * ε_c k < ε_lens k := fun k => by
    have h : ε_c k ≤ ε_lens k / 32 := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [h, hε_lens_pos k]
  have hε_c_renv : ∀ k, 16 * ε_c k < r_env k := fun k => by
    have h : ε_c k ≤ r_env k / 32 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [h, hr_env_pos k]
  have hε_c_rnd : ∀ k, 16 * ε_c k < r_nd k := fun k => by
    have h : ε_c k ≤ r_nd k / 32 := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    linarith only [h, hr_nd_pos k]
  have hε_c_rtop : ∀ k, 16 * ε_c k < (F.W k).r_top := fun k => by
    have h : ε_c k ≤ (F.W k).r_top / 32 := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    linarith only [h, (F.W k).hrtop_pos]
  have hε_c_ρcl : ∀ k, 16 * ε_c k < F.ρ_cl k / 4 := fun k => by
    have h : ε_c k ≤ F.ρ_cl k / 128 := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    linarith only [h, F.ρ_cl_pos k]
  have hε_c_sr : ∀ k, 16 * ε_c k < F.D.stripRadius k / 4 := fun k => by
    have h : ε_c k ≤ F.D.stripRadius k / 128 := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))))
    linarith only [h, F.D.stripRadius_pos k]
  have hε_c_rret : ∀ k, 16 * ε_c k < r_ret k := fun k => by
    have h : ε_c k ≤ r_ret k / 32 := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))))
    linarith only [h, hr_ret_pos k]
  have hε_c_δin : ∀ k, 16 * ε_c k < δ_in' k := fun k => by
    have h : ε_c k ≤ δ_in' k / 32 := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))))
    linarith only [h, hδ_in'_pos k]
  -- Step 3: Build clean corner charts `cornerChart k` valid on ALL of `closedBall 0 4`!
  have hCorner_ex : ∀ k : F.D.κ, ∃ C : SmoothTransverseChart r (stage4PieceRadius_A3 η_fill) K
      (Set.range (A.F (F.D.pair k).firstDisc).core)
      (Set.range (A.F (F.D.pair k).secondDisc).core)
      ((A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint true)),
      (∀ z ∈ Metric.closedBall (0 : Euc4) 4,
        C.chart.scaledEmbed z = F.Φ_col k (close2CornerEmbedUnit true (ε_c k • z))) ∧
      C.chart.imgBall ⊆ interior (F.N k) ∧
      (∀ z ∈ Metric.closedBall (0 : Euc4) 4,
        C.chart.scaledEmbed z ∈ stage3WhitneyObstacle P A.F ↔ z ∈ PlaneA ∪ PlaneB) ∧
      (∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ∈ PlaneA →
        C.chart.scaledEmbed z ∈ Set.range (A.F (F.D.pair k).firstDisc).core) ∧
      (∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ∈ PlaneB →
        C.chart.scaledEmbed z ∈ Set.range (A.F (F.D.pair k).secondDisc).core) ∧
      (∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ≠ 0 →
        ∀ i j (x y : ClosedD2), (i, x) ≠ (j, y) →
          (A.F i).core x = C.chart.scaledEmbed z → (A.F j).core y ≠ C.chart.scaledEmbed z) ∧
      Disjoint C.chart.imgBall CF.Z_fill ∧
      (∀ l : F.D.κ, k ≠ l → Disjoint C.chart.imgBall ((F.W l).wCore '' parabLens2D)) ∧
      (∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ∈ ModelWhitneyQuarter →
        C.chart.scaledEmbed z = (F.W k).Ψ_W (close2CornerEmbedUnit true (ε_c k • z))) ∧
      (∀ i (x : ClosedD2), (A.F i).core x ∈ C.chart.imgBall →
        ∃ b : Bool, pairArcIndex A F.D.pair (k, b) = i ∧
          |((F.D.stripMap k b).symm x.1) 0| ≤ 1 / 4 + F.D.stripMargin k b / 2 ∧
          |((F.D.stripMap k b).symm x.1) 1 - F.D.stripY k b| ≤ F.D.stripMargin k b / 2) ∧
      Disjoint C.chart.imgBall
        ((F.W k).wCore '' (lensInnerMap (ε_lens k) '' Metric.closedBall (0 : Euc 2) (1 + ε_lens k ^ 2 / 8))) := fun k => by
    let U_cor : Set Euc4 := Metric.ball (0 : Euc4) (5 * ε_c k)
    have hε0 := hε_c_pos k
    have hε64 := hε_c_le k
    have hU_maps_16 : Set.MapsTo (close2CornerEmbedUnit true) U_cor (Metric.thickening (16 * ε_c k) parabLensBdry4D) := by
      intro w hw
      have hw_z : (ε_c k)⁻¹ • w ∈ Metric.closedBall (0 : Euc4) 5 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε0]
        rw [mem_ball_zero_iff] at hw
        exact (inv_mul_le_iff₀ hε0).mpr (by linarith only [hw])
      have hEq : ε_c k • ((ε_c k)⁻¹ • w) = w := by rw [smul_smul, mul_inv_cancel₀ hε0.ne', one_smul]
      have hth := (close2CornerEmbedUnit_scaled_bounds true hε0 (by linarith only [hε64]) hw_z).2.1
      rwa [hEq] at hth
    have hU_maps_renv : Set.MapsTo (close2CornerEmbedUnit true) U_cor (Metric.thickening (r_env k) parabLensBdry4D) :=
      fun w hw => Metric.thickening_mono (hε_c_renv k).le _ (hU_maps_16 hw)
    have hU_maps_cl : Set.MapsTo (close2CornerEmbedUnit true) U_cor (Metric.thickening (F.ρ_cl k) parabLensBdry4D) :=
      fun w hw => Metric.thickening_mono (hr_env_le k) _ (hU_maps_renv hw)
    have hU_maps_ρc : Set.MapsTo (close2CornerEmbedUnit true) U_cor (Metric.thickening (F.ρ_c k) parabLensBdry4D) :=
      fun w hw => Metric.thickening_mono (F.ρ_cl_le k) _ (hU_maps_cl hw)
    have hU_sub_unit : U_cor ⊆ close2CornerUnitDom := fun w hw => by
      have hw_z : (ε_c k)⁻¹ • w ∈ Metric.closedBall (0 : Euc4) 5 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε0]
        rw [mem_ball_zero_iff] at hw
        exact (inv_mul_le_iff₀ hε0).mpr (by linarith)
      have hEq : ε_c k • ((ε_c k)⁻¹ • w) = w := by rw [smul_smul, mul_inv_cancel₀ hε0.ne', one_smul]
      have hdom := (close2CornerEmbedUnit_scaled_bounds true hε0 (by linarith) hw_z).1
      rwa [hEq] at hdom
    have hΦ_cor_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F.Φ_col k ∘ close2CornerEmbedUnit true) U_cor :=
      (F.Φ_smooth k).comp ((contDiffOn_close2CornerEmbedUnit true).mono hU_sub_unit).contMDiffOn hU_maps_ρc
    have hΦ_cor_inj : Set.InjOn (F.Φ_col k ∘ close2CornerEmbedUnit true) U_cor :=
      fun w₁ hw₁ w₂ hw₂ hEq =>
        injOn_close2CornerEmbedUnit true (hU_sub_unit hw₁) (hU_sub_unit hw₂)
          (F.Φ_inj k (hU_maps_ρc hw₁) (hU_maps_ρc hw₂) hEq)
    have hΦ_cor_bij : ∀ w ∈ U_cor, Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((F.Φ_col k ∘ close2CornerEmbedUnit true) w) ∘
          (F.Φ_col k ∘ close2CornerEmbedUnit true)) w) :=
      fun w hw => swarmW11_bij_comp_euc4 Metric.isOpen_ball Metric.isOpen_thickening
        (F.Φ_smooth k) ((contDiffOn_close2CornerEmbedUnit true).mono hU_sub_unit) hU_maps_ρc
        (F.Φ_bij k) (fun z hz => bijective_fderiv_close2CornerEmbedUnit true (hU_sub_unit hz)) hw
    obtain ⟨e_cor, he_max, _, he_tgt, he_symm, _⟩ :=
      openPartialHomeomorph_of_injOn_bijective_fderiv Metric.isOpen_ball hΦ_cor_sm hΦ_cor_inj hΦ_cor_bij
    have hCB_sub_U : Metric.closedBall (0 : Euc4) (9 / 2 * ε_c k) ⊆ U_cor :=
      Metric.closedBall_subset_ball (by linarith)
    have hImg_sub_renv : e_cor.symm '' Metric.closedBall (0 : Euc4) (9 / 2 * ε_c k) ⊆
        F.Φ_col k '' Metric.thickening (r_env k) parabLensBdry4D := by
      rintro _ ⟨w, hw, rfl⟩
      rw [he_symm w (hCB_sub_U hw)]
      exact ⟨close2CornerEmbedUnit true w, hU_maps_renv (hCB_sub_U hw), rfl⟩
    have hImg_sub_N : e_cor.symm '' Metric.closedBall (0 : Euc4) (9 / 2 * ε_c k) ⊆ interior (F.N k) :=
      hImg_sub_renv.trans ((Set.image_mono (Metric.thickening_mono ((hr_env_le k).trans (F.ρ_cl_le k)) _)).trans (F.Φ_sub k))
    let C_chart : SmoothChart4D M K := {
      e := e_cor
      e_mem_atlas := he_max
      center := 0
      radius := 9 / 2 * ε_c k
      radius_pos := by linarith
      scale := ε_c k
      scale_pos := hε0
      closedBall_subset_target := by rw [he_tgt]; exact hCB_sub_U
      disjoint_K := ((F.N_avoid k).mono_right (Set.subset_union_left.trans Set.subset_union_left)).mono_left
        (hImg_sub_N.trans interior_subset)
    }
    have hScaled_eq : ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
        C_chart.scaledEmbed z = F.Φ_col k (close2CornerEmbedUnit true (ε_c k • z)) := fun z hz => by
      change e_cor.symm (0 + ε_c k • z) = _
      have hz_mem : ε_c k • z ∈ U_cor := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
        have hz4 : ‖z‖ ≤ 4 := mem_closedBall_zero_iff.mp hz; nlinarith
      rw [zero_add, he_symm (ε_c k • z) hz_mem]; rfl
    have hObs_iff : ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
        C_chart.scaledEmbed z ∈ stage3WhitneyObstacle P A.F ↔ z ∈ PlaneA ∪ PlaneB := fun z hz => by
      rw [hScaled_eq z hz]
      have hz_mem : ε_c k • z ∈ U_cor := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
        have hz4 : ‖z‖ ≤ 4 := mem_closedBall_zero_iff.mp hz; nlinarith
      rw [F.clean_sheets k _ (hU_maps_cl hz_mem), mem_union,
        close2CornerEmbedUnit_mem_parabSheetF_iff true (hU_sub_unit hz_mem),
        close2CornerEmbedUnit_mem_parabSheetG_iff true (hU_sub_unit hz_mem), mem_union]
      have hA : ε_c k • z ∈ PlaneA ↔ z ∈ PlaneA := by
        change (ε_c k * z 2 = 0 ∧ ε_c k * z 3 = 0) ↔ (z 2 = 0 ∧ z 3 = 0); simp [mul_eq_zero, hε0.ne']
      have hB : ε_c k • z ∈ PlaneB ↔ z ∈ PlaneB := by
        change (ε_c k * z 0 = 0 ∧ ε_c k * z 1 = 0) ↔ (z 0 = 0 ∧ z 1 = 0); simp [mul_eq_zero, hε0.ne']
      rw [hA, hB]
    have hPlaneA_all : ∀ w ∈ Metric.closedBall (0 : Euc4) (9 / 2 * ε_c k),
        w ∈ PlaneA →
        F.Φ_col k (close2CornerEmbedUnit true w) ∈ Set.range (A.F (F.D.pair k).firstDisc).core ∧
        ∃ (u_st : Euc 2) (hu0 : |u_st 0| ≤ 1 / 4 + F.D.stripMargin k true / 2)
          (hu1 : |u_st 1 - F.D.stripY k true| ≤ F.D.stripMargin k true / 2),
          F.Φ_col k (close2CornerEmbedUnit true w) =
            (A.F (F.D.pair k).firstDisc).core ⟨F.D.stripMap k true u_st,
              ball_subset_closedBall (F.D.stripRect k true u_st (by linarith [F.D.stripMargin_pos k true])
                (by linarith [F.D.stripMargin_pos k true])).1⟩ := by
      intro w hw ⟨hw2, hw3⟩
      have hwn : ‖w‖ ≤ 9 / 2 * ε_c k := mem_closedBall_zero_iff.mp hw
      have hw0 : |w 0| ≤ 9 / 2 * ε_c k := ((Real.norm_eq_abs (w 0)).symm.trans_le (PiLp.norm_apply_le w (0 : Fin 4))).trans hwn
      have hw1 : |w 1| ≤ 9 / 2 * ε_c k := ((Real.norm_eq_abs (w 1)).symm.trans_le (PiLp.norm_apply_le w (1 : Fin 4))).trans hwn
      set s := Real.sqrt (1 - w 0)
      set t := w 1
      have hrad : 0 ≤ 1 - w 0 := by have := (abs_le.mp hw0).2; nlinarith
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have hpt : close2CornerEmbedUnit true w = parabSheetF (WithLp.toLp 2 ![s, t]) := by
        ext i; fin_cases i
        · exact hw3
        · change (1 : ℝ) * Real.sqrt (1 - (w 0 + w 2)) = s; rw [hw2, add_zero, one_mul]
        · change w 2 - w 0 = s ^ 2 - 1; rw [hw2, zero_sub, Real.sq_sqrt hrad]; ring
        · rfl
      have hρc_ge : F.ρ_cl k ≤ F.ρ_c k := F.ρ_cl_le k
      have hs_le : |s| ≤ 1 + F.ρ_c k / 4 := by
        rw [abs_of_nonneg hs_nn]
        have : 1 - w 0 ≤ (1 + F.ρ_c k / 4) ^ 2 := by
          have := (abs_le.mp hw0).1; nlinarith [hε_c_ρcl k, F.ρ_c_pos k]
        exact Real.sqrt_le_iff.mpr ⟨by linarith [F.ρ_c_pos k], this⟩
      have ht_lt : |t| < F.ρ_c k / 4 := by linarith [hw1, hε_c_ρcl k]
      have hsr : F.D.stripRadius k ≤ F.D.stripMargin k true := (min_le_right _ _).trans (min_le_left _ _)
      have hs_diff : |s - 1| < F.D.stripRadius k / 4 := by
        have hfac : (s - 1) * (s + 1) = -w 0 := by nlinarith [Real.sq_sqrt hrad]
        have hs_pos : 0 < s + 1 := by linarith
        have h1 : |s - 1| * (s + 1) = |w 0| := by
          have := congrArg abs hfac; rwa [abs_mul, abs_of_pos hs_pos, abs_neg] at this
        have h2 : |s - 1| * 1 ≤ |s - 1| * (s + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        linarith [h1, h2, hw0, hε_c_sr k]
      let u_st : Euc 2 := stage3ArcAffine (F.D.stripY k true) false (flipEuc2 (F.orient k) (WithLp.toLp 2 ![s, t]))
      have hu0 : |u_st 0| ≤ 1 / 4 + F.D.stripMargin k true / 2 := by
        have h0 : u_st 0 = s / 4 := by dsimp only [u_st]; cases F.orient k <;> simp [stage3ArcAffine, flipEuc2]
        rw [h0, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have h1 := (abs_lt.mp hs_diff).2; have h2 := (abs_lt.mp hs_diff).1
        rw [abs_of_nonneg hs_nn]; linarith [F.D.stripRadius_pos k]
      have hu1 : |u_st 1 - F.D.stripY k true| ≤ F.D.stripMargin k true / 2 := by
        have h1 : u_st 1 - F.D.stripY k true = if F.orient k then -t else t := by
          dsimp only [u_st]; cases F.orient k <;> simp [stage3ArcAffine, flipEuc2]
        rw [h1]; cases F.orient k <;> simpa using (by linarith [hw1, hε_c_sr k, hsr] : |t| ≤ F.D.stripMargin k true / 2)
      have hcore_eq : F.Φ_col k (close2CornerEmbedUnit true w) =
          (A.F (F.D.pair k).firstDisc).core ⟨F.D.stripMap k true u_st,
            ball_subset_closedBall (F.D.stripRect k true u_st (by linarith [F.D.stripMargin_pos k true])
              (by linarith [F.D.stripMargin_pos k true])).1⟩ := by
        rw [hpt, F.Φ_F k s t hs_le ht_lt]
        have hz4 : (WithLp.toLp 2 ![s, t, (0 : ℝ), 0] : Euc4) = euc2ProdToEuc4 (WithLp.toLp 2 ![s, t], 0) := by
          ext j; fin_cases j <;> rfl
        unfold Stage3DiscWhitneyArcs_A4.orientedFirstStripMap Stage3DiscWhitneyArcs_A4.firstStripMap stage3StripBaseLift
        rw [hz4]; simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
        exact (A.F (F.D.pair k).firstDisc).extMap_eq
          (⟨F.D.stripMap k true u_st, _⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      exact ⟨⟨_, hcore_eq.symm⟩, u_st, hu0, hu1, hcore_eq⟩
    have hPlaneB_all : ∀ w ∈ Metric.closedBall (0 : Euc4) (9 / 2 * ε_c k),
        w ∈ PlaneB →
        F.Φ_col k (close2CornerEmbedUnit true w) ∈ Set.range (A.F (F.D.pair k).secondDisc).core ∧
        ∃ (u_st : Euc 2) (hu0 : |u_st 0| ≤ 1 / 4 + F.D.stripMargin k false / 2)
          (hu1 : |u_st 1 - F.D.stripY k false| ≤ F.D.stripMargin k false / 2),
          F.Φ_col k (close2CornerEmbedUnit true w) =
            (A.F (F.D.pair k).secondDisc).core ⟨F.D.stripMap k false u_st,
              ball_subset_closedBall (F.D.stripRect k false u_st (by linarith [F.D.stripMargin_pos k false])
                (by linarith [F.D.stripMargin_pos k false])).1⟩ := by
      intro w hw ⟨hw0, hw1⟩
      have hwn : ‖w‖ ≤ 9 / 2 * ε_c k := mem_closedBall_zero_iff.mp hw
      have hw2 : |w 2| ≤ 9 / 2 * ε_c k := ((Real.norm_eq_abs (w 2)).symm.trans_le (PiLp.norm_apply_le w (2 : Fin 4))).trans hwn
      have hw3 : |w 3| ≤ 9 / 2 * ε_c k := ((Real.norm_eq_abs (w 3)).symm.trans_le (PiLp.norm_apply_le w (3 : Fin 4))).trans hwn
      set s := Real.sqrt (1 - w 2)
      set t := w 3
      have hrad : 0 ≤ 1 - w 2 := by have := (abs_le.mp hw2).2; nlinarith
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have hpt : close2CornerEmbedUnit true w = parabSheetG (WithLp.toLp 2 ![t, s]) := by
        ext i; fin_cases i
        · rfl
        · change (1 : ℝ) * Real.sqrt (1 - (w 0 + w 2)) = s; rw [hw0, zero_add, one_mul]
        · change w 2 - w 0 = 1 - s ^ 2; rw [hw0, sub_zero, Real.sq_sqrt hrad]; ring
        · exact hw1
      have hρc_ge : F.ρ_cl k ≤ F.ρ_c k := F.ρ_cl_le k
      have hs_le : |s| ≤ 1 + F.ρ_c k / 4 := by
        rw [abs_of_nonneg hs_nn]
        have : 1 - w 2 ≤ (1 + F.ρ_c k / 4) ^ 2 := by
          have := (abs_le.mp hw2).1; nlinarith [hε_c_ρcl k, F.ρ_c_pos k]
        exact Real.sqrt_le_iff.mpr ⟨by linarith [F.ρ_c_pos k], this⟩
      have ht_lt : |t| < F.ρ_c k / 4 := by linarith [hw3, hε_c_ρcl k]
      have hsr : F.D.stripRadius k ≤ F.D.stripMargin k false := (min_le_right _ _).trans (min_le_right _ _)
      have hs_diff : |s - 1| < F.D.stripRadius k / 4 := by
        have hfac : (s - 1) * (s + 1) = -w 2 := by nlinarith [Real.sq_sqrt hrad]
        have hs_pos : 0 < s + 1 := by linarith
        have h1 : |s - 1| * (s + 1) = |w 2| := by
          have := congrArg abs hfac; rwa [abs_mul, abs_of_pos hs_pos, abs_neg] at this
        have h2 : |s - 1| * 1 ≤ |s - 1| * (s + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        linarith [h1, h2, hw2, hε_c_sr k]
      let u_st : Euc 2 := stage3ArcAffine (F.D.stripY k false) true (WithLp.toLp 2 ![t, s])
      have hu0 : |u_st 0| ≤ 1 / 4 + F.D.stripMargin k false / 2 := by
        change |s / 4| ≤ _; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg hs_nn]
        have h1 := (abs_lt.mp hs_diff).2; linarith [F.D.stripRadius_pos k]
      have hu1 : |u_st 1 - F.D.stripY k false| ≤ F.D.stripMargin k false / 2 := by
        change |F.D.stripY k false + t - F.D.stripY k false| ≤ _
        rw [add_sub_cancel_left]; linarith [hw3, hε_c_sr k, hsr]
      have hcore_eq : F.Φ_col k (close2CornerEmbedUnit true w) =
          (A.F (F.D.pair k).secondDisc).core ⟨F.D.stripMap k false u_st,
            ball_subset_closedBall (F.D.stripRect k false u_st (by linarith [F.D.stripMargin_pos k false])
              (by linarith [F.D.stripMargin_pos k false])).1⟩ := by
        rw [hpt, F.Φ_G k t s hs_le ht_lt]
        have hz4 : (WithLp.toLp 2 ![t, s, (0 : ℝ), 0] : Euc4) = euc2ProdToEuc4 (WithLp.toLp 2 ![t, s], 0) := by
          ext j; fin_cases j <;> rfl
        unfold Stage3DiscWhitneyArcs_A4.secondStripMap stage3StripBaseLift
        rw [hz4]; simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
        exact (A.F (F.D.pair k).secondDisc).extMap_eq
          (⟨F.D.stripMap k false u_st, _⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      exact ⟨⟨_, hcore_eq.symm⟩, u_st, hu0, hu1, hcore_eq⟩
    have hCenter_eq : C_chart.scaledEmbed 0 = (A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint true) := by
      rw [hScaled_eq 0 (mem_closedBall_self (by norm_num)), smul_zero, close2CornerEmbedUnit_zero]
      simp only [↓reduceIte]
      have hpt : mkEuc4 0 1 0 0 = parabSheetF (WithLp.toLp 2 ![(1 : ℝ), 0]) := by ext i; fin_cases i <;> simp [parabSheetF]
      rw [hpt, F.Φ_F k 1 0 (by linarith [F.ρ_c_pos k]) (by rw [abs_zero]; exact div_pos (F.ρ_c_pos k) (by norm_num))]
      have hbase : F.D.firstStripBase k (flipEuc2 (F.orient k) (WithLp.toLp 2 ![(1 : ℝ), 0])) =
          ((F.D.sideParam k true (endParam true) : ClosedD2) : Euc 2) := by
        change F.D.stripMap k true (stage3ArcAffine (F.D.stripY k true) false
          (flipEuc2 (F.orient k) (WithLp.toLp 2 ![(1 : ℝ), 0]))) =
          F.D.stripMap k true (stripLine (F.D.stripY k true) (endParam true))
        congr 1; cases F.orient k <;> ext j <;> fin_cases j <;>
          simp [stripLine, endParam, stage3ArcAffine, flipEuc2] <;> norm_num
      have hz : (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0] : Euc4) = euc2ProdToEuc4 (WithLp.toLp 2 ![(1 : ℝ), 0], 0) := by
        ext j; fin_cases j <;> rfl
      unfold Stage3DiscWhitneyArcs_A4.orientedFirstStripMap Stage3DiscWhitneyArcs_A4.firstStripMap stage3StripBaseLift
      rw [hz]; simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
      have harg : euc2ProdToEuc4 (F.D.firstStripBase k (flipEuc2 (F.orient k) (WithLp.toLp 2 ![(1 : ℝ), 0])), 0) =
          handleToEuc4 (F.D.sideParam k true (endParam true), ⟨0, mem_closedBall_self zero_le_one⟩) := by
        rw [hbase]; rfl
      rw [harg, (A.F (F.D.pair k).firstDisc).extMap_eq _, F.D.sideParam_end k true true]; rfl
    have hPlaneA_b4 : ∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ∈ PlaneA →
        C_chart.scaledEmbed z ∈ Set.range (A.F (F.D.pair k).firstDisc).core := fun z hz hA => by
      rw [hScaled_eq z hz]
      refine (hPlaneA_all (ε_c k • z) ?_ ⟨by change ε_c k * z 2 = 0; rw [hA.1, mul_zero],
        by change ε_c k * z 3 = 0; rw [hA.2, mul_zero]⟩).1
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
      nlinarith [mem_closedBall_zero_iff.mp hz]
    have hPlaneB_b4 : ∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ∈ PlaneB →
        C_chart.scaledEmbed z ∈ Set.range (A.F (F.D.pair k).secondDisc).core := fun z hz hB => by
      rw [hScaled_eq z hz]
      refine (hPlaneB_all (ε_c k • z) ?_ ⟨by change ε_c k * z 0 = 0; rw [hB.1, mul_zero],
        by change ε_c k * z 1 = 0; rw [hB.2, mul_zero]⟩).1
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
      nlinarith [mem_closedBall_zero_iff.mp hz]
    let C : SmoothTransverseChart r (stage4PieceRadius_A3 η_fill) K
        (Set.range (A.F (F.D.pair k).firstDisc).core)
        (Set.range (A.F (F.D.pair k).secondDisc).core)
        ((A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint true)) := {
      chart := C_chart
      center_eq := hCenter_eq
      scale_four := by change 4 * ε_c k < 9 / 2 * ε_c k; linarith
      imgBall_small := (hasControlDiameter_mono_radius
        (p1aPreparedDiscWhitneyLoopRadius_le_piece (stage4PieceRadius_A3 η_fill)) (F.N_small k)).mono
        (hImg_sub_N.trans interior_subset)
      planeA_subset := by
        rintro _ ⟨z, ⟨hA, hz1⟩, rfl⟩
        exact hPlaneA_b4 z (Metric.closedBall_subset_closedBall (by norm_num) hz1) hA
      planeB_subset := by
        rintro _ ⟨z, ⟨hB, hz1⟩, rfl⟩
        exact hPlaneB_b4 z (Metric.closedBall_subset_closedBall (by norm_num) hz1) hB
    }
    have hNoOtherDP : ∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ≠ 0 →
        ∀ i j (x y : ClosedD2), (i, x) ≠ (j, y) →
          (A.F i).core x = C.chart.scaledEmbed z → (A.F j).core y ≠ C.chart.scaledEmbed z := by
      intro z hz hzne i j x y hij hxi hyj
      rw [hScaled_eq z hz] at hxi hyj
      have hz_mem : ε_c k • z ∈ U_cor := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
        nlinarith [mem_closedBall_zero_iff.mp hz]
      have hne_pt : close2CornerEmbedUnit true (ε_c k • z) ≠ mkEuc4 0 1 0 0 := fun h => by
        have hcz : close2CornerEmbedUnit true 0 = mkEuc4 0 1 0 0 := by simpa using close2CornerEmbedUnit_zero true
        rw [← hcz] at h
        have h0 := injOn_close2CornerEmbedUnit true (hU_sub_unit hz_mem)
          (ball_half_subset_close2CornerUnitDom (Metric.mem_ball_self (by norm_num))) h
        exact hzne ((smul_eq_zero.mp h0).resolve_left hε0.ne')
      have hdist_p0 : close2CornerEmbedUnit true (ε_c k • z) ∈ Metric.ball (mkEuc4 0 1 0 0) (r_nd k) := by
        rw [Metric.mem_ball]
        have hz5 : z ∈ Metric.closedBall (0 : Euc4) 5 := Metric.closedBall_subset_closedBall (by norm_num) hz
        -- Directly from coordinate bounds (`|w i| ≤ 4 ε_c`, `|√(1 - w0 - w2) - 1| ≤ 8 ε_c`):
        have hc : ∀ j : Fin 4, |z j| ≤ 5 := fun j =>
          ((Real.norm_eq_abs (z j)).symm.trans_le (PiLp.norm_apply_le z j)).trans (mem_closedBall_zero_iff.mp hz5)
        have h02 : |z 0 + z 2| ≤ 10 := (abs_add_le _ _).trans (by linarith [hc 0, hc 2])
        have hrad_lo : 1 / 2 ≤ 1 - ε_c k * (z 0 + z 2) := by
          have := (abs_le.mp h02).2; nlinarith
        have hnsq : ‖close2CornerEmbedUnit true (ε_c k • z) - mkEuc4 0 1 0 0‖ ^ 2 < (16 * ε_c k) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          have hd0 : (close2CornerEmbedUnit true (ε_c k • z) 0 - mkEuc4 0 1 0 0 0) ^ 2 ≤ (5 * ε_c k) ^ 2 := by
            change (ε_c k * z 3 - 0) ^ 2 ≤ _
            rw [sub_zero, ← sq_abs, abs_mul, abs_of_pos hε0]
            exact pow_le_pow_left₀ (by positivity) (by nlinarith [hc 3]) 2
          have hd3 : (close2CornerEmbedUnit true (ε_c k • z) 3 - mkEuc4 0 1 0 0 3) ^ 2 ≤ (5 * ε_c k) ^ 2 := by
            change (ε_c k * z 1 - 0) ^ 2 ≤ _
            rw [sub_zero, ← sq_abs, abs_mul, abs_of_pos hε0]
            exact pow_le_pow_left₀ (by positivity) (by nlinarith [hc 1]) 2
          have hd2 : (close2CornerEmbedUnit true (ε_c k • z) 2 - mkEuc4 0 1 0 0 2) ^ 2 ≤ (10 * ε_c k) ^ 2 := by
            change (ε_c k * z 2 - ε_c k * z 0 - 0) ^ 2 ≤ _
            rw [sub_zero, show ε_c k * z 2 - ε_c k * z 0 = ε_c k * (z 2 - z 0) by ring, ← sq_abs, abs_mul, abs_of_pos hε0]
            have h20 : |z 2 - z 0| ≤ 10 := (abs_sub _ _).trans (by linarith [hc 2, hc 0])
            exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
          have hd1 : (close2CornerEmbedUnit true (ε_c k • z) 1 - mkEuc4 0 1 0 0 1) ^ 2 ≤ (10 * ε_c k) ^ 2 := by
            set sr := Real.sqrt (1 - (ε_c k * z 0 + ε_c k * z 2))
            have hsr_sq : sr ^ 2 = 1 - (ε_c k * z 0 + ε_c k * z 2) := Real.sq_sqrt (by linarith)
            have hsr_nn : 0 ≤ sr := Real.sqrt_nonneg _
            have hEq : (close2CornerEmbedUnit true (ε_c k • z) 1 - mkEuc4 0 1 0 0 1) ^ 2 = (sr - 1) ^ 2 := by
              change ((1 : ℝ) * sr - 1) ^ 2 = _; ring
            rw [hEq]
            have hfac : (sr - 1) * (sr + 1) = -(ε_c k * (z 0 + z 2)) := by nlinarith
            have h1 : |sr - 1| * (sr + 1) = ε_c k * |z 0 + z 2| := by
              have := congrArg abs hfac
              rwa [abs_mul, abs_of_pos (by linarith : 0 < sr + 1), abs_neg, abs_mul, abs_of_pos hε0] at this
            have hle : |sr - 1| ≤ 10 * ε_c k := by
              have h2 : |sr - 1| * 1 ≤ |sr - 1| * (sr + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
              nlinarith
            rw [← sq_abs (sr - 1)]; nlinarith [abs_nonneg (sr - 1)]
          nlinarith [sq_pos_of_pos hε0]
        rw [dist_eq_norm]
        have hlt16 : ‖close2CornerEmbedUnit true (ε_c k • z) - mkEuc4 0 1 0 0‖ < 16 * ε_c k := by
          nlinarith [norm_nonneg (close2CornerEmbedUnit true (ε_c k • z) - mkEuc4 0 1 0 0)]
        exact hlt16.trans (hε_c_rnd k)
      exact hr_nd k _ hdist_p0 hne_pt i j x y hij hxi hyj
    have hQuarter_eq : ∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ∈ ModelWhitneyQuarter →
        C.chart.scaledEmbed z = (F.W k).Ψ_W (close2CornerEmbedUnit true (ε_c k • z)) := fun z hz _ => by
      rw [hScaled_eq z hz]
      have hbd := close2CornerEmbedUnit_scaled_bounds true hε0 (by linarith)
        (Metric.closedBall_subset_closedBall (by norm_num) hz)
      have htop := (F.W k).eq_topTwist_near_bdry (close2CornerEmbedUnit true (ε_c k • z))
        (Metric.thickening_mono (hε_c_rtop k).le _ hbd.2.1)
      rw [topTwistDiffeo_eq_self_of_abs_ge (F.W k).m (by linarith [hbd.2.2])] at htop
      exact htop.symm
    have hStrip_sub : ∀ i (x : ClosedD2), (A.F i).core x ∈ C.chart.imgBall →
        ∃ b : Bool, pairArcIndex A F.D.pair (k, b) = i ∧
          |((F.D.stripMap k b).symm x.1) 0| ≤ 1 / 4 + F.D.stripMargin k b / 2 ∧
          |((F.D.stripMap k b).symm x.1) 1 - F.D.stripY k b| ≤ F.D.stripMargin k b / 2 := by
      intro i x hx
      obtain ⟨w, hw, hweq⟩ := hx
      have hw_cb : w ∈ Metric.closedBall (0 : Euc4) (9 / 2 * ε_c k) := by
        simpa [C, C_chart] using hw
      rw [he_symm w (hCB_sub_U hw_cb)] at hweq
      have hobs : F.Φ_col k (close2CornerEmbedUnit true w) ∈ stage3WhitneyObstacle P A.F :=
        Or.inr (mem_iUnion.mpr ⟨i, x, hweq.symm⟩)
      have hmem_sh := (F.clean_sheets k _ (hU_maps_cl (hCB_sub_U hw_cb))).mp hobs
      have hmem_AB : w ∈ PlaneA ∨ w ∈ PlaneB := by
        rcases hmem_sh with hFsh | hGsh
        · exact Or.inl ((close2CornerEmbedUnit_mem_parabSheetF_iff true (hU_sub_unit (hCB_sub_U hw_cb))).mp hFsh)
        · exact Or.inr ((close2CornerEmbedUnit_mem_parabSheetG_iff true (hU_sub_unit (hCB_sub_U hw_cb))).mp hGsh)
      have hcheck_eq : ∀ (b : Bool) (u_st : Euc 2) (hu0 : |u_st 0| ≤ 1 / 4 + F.D.stripMargin k b / 2)
          (hu1 : |u_st 1 - F.D.stripY k b| ≤ F.D.stripMargin k b / 2),
          F.Φ_col k (close2CornerEmbedUnit true w) =
            (A.F (pairArcIndex A F.D.pair (k, b))).core
              ⟨F.D.stripMap k b u_st, ball_subset_closedBall (F.D.stripRect k b u_st
                (by linarith [F.D.stripMargin_pos k b]) (by linarith [F.D.stripMargin_pos k b])).1⟩ →
          ∃ b' : Bool, pairArcIndex A F.D.pair (k, b') = i ∧
            |((F.D.stripMap k b').symm x.1) 0| ≤ 1 / 4 + F.D.stripMargin k b' / 2 ∧
            |((F.D.stripMap k b').symm x.1) 1 - F.D.stripY k b'| ≤ F.D.stripMargin k b' / 2 := by
        intro b u_st hu0 hu1 hEq_b
        let x_b : ClosedD2 := ⟨F.D.stripMap k b u_st, ball_subset_closedBall (F.D.stripRect k b u_st
          (by linarith [F.D.stripMargin_pos k b]) (by linarith [F.D.stripMargin_pos k b])).1⟩
        have hEq_ix : (A.F i).core x = (A.F (pairArcIndex A F.D.pair (k, b))).core x_b := hweq.symm.trans hEq_b
        by_cases hsame : (i, x) = (pairArcIndex A F.D.pair (k, b), x_b)
        · have hi_eq : pairArcIndex A F.D.pair (k, b) = i := (Prod.mk.inj hsame).1.symm
          have hx_eq : x.1 = F.D.stripMap k b u_st := congrArg Subtype.val (Prod.mk.inj hsame).2
          refine ⟨b, hi_eq, ?_, ?_⟩
          · rw [hx_eq, (F.D.stripMap k b).symm_apply_apply]; exact hu0
          · rw [hx_eq, (F.D.stripMap k b).symm_apply_apply]; exact hu1
        · -- Then `w` must be `0`, so `(i, x)` is the paired endpoint `(k, true/false, true)`!
          have hw0 : w = 0 := by
            by_contra hwne
            have hwz : (ε_c k)⁻¹ • w ∈ Metric.closedBall (0 : Euc4) 5 := by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε0]
              exact (inv_mul_le_iff₀ hε0).mpr (by linarith [mem_closedBall_zero_iff.mp hw_cb])
            have hEqw : ε_c k • ((ε_c k)⁻¹ • w) = w := by rw [smul_smul, mul_inv_cancel₀ hε0.ne', one_smul]
            have hne_pt : close2CornerEmbedUnit true w ≠ mkEuc4 0 1 0 0 := fun h => by
              have hcz : close2CornerEmbedUnit true 0 = mkEuc4 0 1 0 0 := by simpa using close2CornerEmbedUnit_zero true
              rw [← hcz] at h
              exact hwne (injOn_close2CornerEmbedUnit true (hU_sub_unit (hCB_sub_U hw_cb))
                (ball_half_subset_close2CornerUnitDom (Metric.mem_ball_self (by norm_num))) h)
            have hbd_w := (close2CornerEmbedUnit_scaled_bounds true hε0 (by linarith) hwz).2.1
            rw [hEqw] at hbd_w
            -- Distance from `mkEuc4 0 1 0 0` is `< 16 * ε_c k < r_nd k`:
            have hdist_lt : close2CornerEmbedUnit true w ∈ Metric.ball (mkEuc4 0 1 0 0) (r_nd k) := by
              have hwn : ‖w‖ ≤ 9 / 2 * ε_c k := mem_closedBall_zero_iff.mp hw_cb
              have hc : ∀ j : Fin 4, |w j| ≤ 5 * ε_c k := fun j =>
                (((Real.norm_eq_abs (w j)).symm.trans_le (PiLp.norm_apply_le w j)).trans hwn).trans (by linarith)
              have h02 : |w 0 + w 2| ≤ 10 * ε_c k := (abs_add_le _ _).trans (by linarith [hc 0, hc 2])
              have hrad_lo : 1 / 2 ≤ 1 - (w 0 + w 2) := by have := (abs_le.mp h02).2; nlinarith
              have hnsq : ‖close2CornerEmbedUnit true w - mkEuc4 0 1 0 0‖ ^ 2 < (16 * ε_c k) ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
                simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
                have hd0 : (close2CornerEmbedUnit true w 0 - mkEuc4 0 1 0 0 0) ^ 2 ≤ (5 * ε_c k) ^ 2 := by
                  change (w 3 - 0) ^ 2 ≤ _; rw [sub_zero, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc 3) 2
                have hd3 : (close2CornerEmbedUnit true w 3 - mkEuc4 0 1 0 0 3) ^ 2 ≤ (5 * ε_c k) ^ 2 := by
                  change (w 1 - 0) ^ 2 ≤ _; rw [sub_zero, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc 1) 2
                have hd2 : (close2CornerEmbedUnit true w 2 - mkEuc4 0 1 0 0 2) ^ 2 ≤ (10 * ε_c k) ^ 2 := by
                  change (w 2 - w 0 - 0) ^ 2 ≤ _; rw [sub_zero, ← sq_abs]
                  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hc 2, hc 0])) 2
                have hd1 : (close2CornerEmbedUnit true w 1 - mkEuc4 0 1 0 0 1) ^ 2 ≤ (10 * ε_c k) ^ 2 := by
                  set sr := Real.sqrt (1 - (w 0 + w 2))
                  have hsr_sq : sr ^ 2 = 1 - (w 0 + w 2) := Real.sq_sqrt (by linarith)
                  have hsr_nn : 0 ≤ sr := Real.sqrt_nonneg _
                  have hEq : (close2CornerEmbedUnit true w 1 - mkEuc4 0 1 0 0 1) ^ 2 = (sr - 1) ^ 2 := by
                    change ((1 : ℝ) * sr - 1) ^ 2 = _; ring
                  rw [hEq]
                  have hfac : (sr - 1) * (sr + 1) = -(w 0 + w 2) := by nlinarith
                  have h1 : |sr - 1| * (sr + 1) = |w 0 + w 2| := by
                    have := congrArg abs hfac; rwa [abs_mul, abs_of_pos (by linarith : 0 < sr + 1), abs_neg] at this
                  have hle : |sr - 1| ≤ 10 * ε_c k := by
                    have h2 : |sr - 1| * 1 ≤ |sr - 1| * (sr + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
                    linarith
                  rw [← sq_abs (sr - 1)]; nlinarith [abs_nonneg (sr - 1)]
                nlinarith [sq_pos_of_pos hε0]
              rw [Metric.mem_ball, dist_eq_norm]
              exact (show ‖close2CornerEmbedUnit true w - mkEuc4 0 1 0 0‖ < 16 * ε_c k by
                nlinarith [norm_nonneg (close2CornerEmbedUnit true w - mkEuc4 0 1 0 0)]).trans (hε_c_rnd k)
            exact hr_nd k _ hdist_lt hne_pt i (pairArcIndex A F.D.pair (k, b)) x x_b hsame hweq.symm hEq_b.symm
          subst hw0
          have hx_center : (A.F i).core x = (A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint true) := by
            rw [← hCenter_eq, hScaled_eq 0 (mem_closedBall_self (by norm_num)), smul_zero]; exact hweq.symm
          by_cases h1 : (i, x) = ((F.D.pair k).firstDisc, (F.D.pair k).firstPoint true)
          · have hi1 : pairArcIndex A F.D.pair (k, true) = i := (Prod.mk.inj h1).1.symm
            have hx1 : x.1 = F.D.stripMap k true (WithLp.toLp 2 ![(1 / 4 : ℝ), F.D.stripY k true]) := by
              rw [(Prod.mk.inj h1).2]; exact (F.D.stripHi k true).symm
            refine ⟨true, hi1, ?_, ?_⟩
            · rw [hx1, (F.D.stripMap k true).symm_apply_apply]
              change |(1 / 4 : ℝ)| ≤ _; rw [abs_of_pos (by norm_num)]; linarith [F.D.stripMargin_pos k true]
            · rw [hx1, (F.D.stripMap k true).symm_apply_apply]
              change |F.D.stripY k true - F.D.stripY k true| ≤ _; rw [sub_self, abs_zero]; linarith [F.D.stripMargin_pos k true]
          · have h2 : (i, x) = ((F.D.pair k).secondDisc, (F.D.pair k).secondPoint true) := by
              by_contra h2ne
              exact A.no_triple
                (Sum.inl ((F.D.pair k).firstDisc, (F.D.pair k).firstPoint true))
                (Sum.inl ((F.D.pair k).secondDisc, (F.D.pair k).secondPoint true))
                (Sum.inl (i, x))
                (fun h => (F.D.pair k).distinct true (Sum.inl_injective h))
                (fun h => h1 (Sum.inl_injective h).symm)
                (fun h => h2ne (Sum.inl_injective h).symm)
                ((F.D.pair k).same_image true) hx_center.symm
            have hi2 : pairArcIndex A F.D.pair (k, false) = i := (Prod.mk.inj h2).1.symm
            have hx2 : x.1 = F.D.stripMap k false (WithLp.toLp 2 ![(1 / 4 : ℝ), F.D.stripY k false]) := by
              rw [(Prod.mk.inj h2).2]; exact (F.D.stripHi k false).symm
            refine ⟨false, hi2, ?_, ?_⟩
            · rw [hx2, (F.D.stripMap k false).symm_apply_apply]
              change |(1 / 4 : ℝ)| ≤ _; rw [abs_of_pos (by norm_num)]; linarith [F.D.stripMargin_pos k false]
            · rw [hx2, (F.D.stripMap k false).symm_apply_apply]
              change |F.D.stripY k false - F.D.stripY k false| ≤ _; rw [sub_self, abs_zero]; linarith [F.D.stripMargin_pos k false]
      rcases hmem_AB with hA | hB
      · obtain ⟨_, u_st, hu0, hu1, hEq_b⟩ := hPlaneA_all w hw_cb hA
        exact hcheck_eq true u_st hu0 hu1 hEq_b
      · obtain ⟨_, u_st, hu0, hu1, hEq_b⟩ := hPlaneB_all w hw_cb hB
        exact hcheck_eq false u_st hu0 hu1 hEq_b
    refine ⟨C, hScaled_eq, hImg_sub_N, hObs_iff, hPlaneA_b4, hPlaneB_b4, hNoOtherDP,
      ((hr_env_disj k).mono_right Set.subset_union_left).mono_left hImg_sub_renv,
      fun l hkl => ((hr_env_disj k).mono_right
        ((Set.subset_iUnion (fun q : {q : F.D.κ // q ≠ k} => (F.W q.1).wCore '' parabLens2D) ⟨l, hkl.symm⟩).trans
          Set.subset_union_right)).mono_left hImg_sub_renv,
      hQuarter_eq, hStrip_sub, (hr_ret_disj k).mono_left (by
        rintro _ ⟨w, hw, rfl⟩
        rw [he_symm w (hCB_sub_U (by simpa [C, C_chart] using hw))]
        exact ⟨_, Metric.thickening_mono (hε_c_rret k).le _ (hU_maps_16 (hCB_sub_U (by simpa [C, C_chart] using hw))), rfl⟩)⟩
  choose cornerChart hCor_scaled hCor_N hCor_obs hCor_pA hCor_pB hCor_nodp hCor_Z hCor_forW hCor_qtr hCor_strip hCor_ownSub using hCorner_ex
  -- Step 4: Call `swarmW04H_thinF_exists_collarData_of_wholeFamily` with `r_cap k` below all margins!
  let r_cap : F.D.κ → ℝ := fun k =>
    min (ε_c k / 32) (min (r_lens k) (min (ρ'_top k / 2) (min (δ_in' k / 4) (min (F.D.stripRadius k / 16) (ρ''_top k / 2)))))
  have hr_cap : ∀ k, 0 < r_cap k := fun k =>
    lt_min (by linarith only [hε_c_pos k]) (lt_min (hr_lens_pos k) (lt_min (by linarith only [hρ'top_pos k])
      (lt_min (by linarith only [hδ_in'_pos k]) (lt_min (by linarith only [F.D.stripRadius_pos k])
        (by linarith only [hρ''_pos k])))))
  obtain ⟨r_e, collarExt, b_W, b_W_K, outerCollar, hr0, hr4, hrρ, hrm, hdef, hsm, hbij, hinj, hsubN,
      hobs, heq, hpair, hr_cap_le, hr_top_le, hce_eq_W, ⟨R⟩⟩ :=
    swarmW04H_thinF_exists_collarData_of_wholeFamily F r_cap hr_cap
  let col := SwarmW04HCollarData.ofWholeFamily F r_e collarExt b_W b_W_K outerCollar
    hr0 hr4 hrρ hrm hdef hsm hbij hinj hsubN hobs heq hpair
  have hr_e_lt_cor : ∀ k, r_e k < ε_c k / 16 := fun k =>
    lt_of_le_of_lt ((hr_cap_le k).trans (min_le_left _ _)) (by linarith only [hε_c_pos k])
  have hr_e_le_rlens : ∀ k, r_e k ≤ r_lens k := fun k =>
    (hr_cap_le k).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_e_lt_ρ' : ∀ k, r_e k ≤ ρ'_top k := fun k =>
    (hr_cap_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans
      (by linarith only [hρ'top_pos k]))))
  have hr_e_lt_δin : ∀ k, r_e k < δ_in' k / 2 := fun k =>
    lt_of_le_of_lt ((hr_cap_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))) (by linarith only [hδ_in'_pos k])
  have hr_e_lt_sr : ∀ k, r_e k < F.D.stripRadius k / 8 := fun k =>
    lt_of_le_of_lt ((hr_cap_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))) (by linarith only [F.D.stripRadius_pos k])
  have hr_e_le_ρ'' : ∀ k, r_e k ≤ ρ''_top k := fun k =>
    (hr_cap_le k).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (by linarith only [hρ''_pos k]))))))
  -- Sub-lens pullback into `ball 0 (3 / 8)` via our 6-line connectedness theorem!
  have hSubLens_core : ∀ k,
      lensInnerMap (ε_lens k) '' Metric.closedBall (0 : Euc 2) (1 + ε_lens k ^ 2 / 8) ⊆
        swarmW04GCoreParam (r_e k) '' Metric.ball (0 : Euc 2) (3 / 8) := fun k => by
    have hdom : ∀ u ∈ Metric.closedBall (0 : Euc 2) (1 + ε_lens k ^ 2 / 8), u 0 ^ 2 < 1 + ε_lens k ^ 2 := fun u hu => by
      have h0 : |u 0| ≤ 1 + ε_lens k ^ 2 / 8 :=
        ((Real.norm_eq_abs (u 0)).symm.trans_le (PiLp.norm_apply_le u (0 : Fin 2))).trans (mem_closedBall_zero_iff.mp hu)
      have hεsq : ε_lens k ^ 2 < 1 / 64 := by nlinarith [hε_lens_pos k, hε_lens_lt k]
      rw [← sq_abs (u 0)]; nlinarith [abs_nonneg (u 0), sq_pos_of_pos (hε_lens_pos k)]
    have hconn : IsConnected (lensInnerMap (ε_lens k) '' Metric.closedBall (0 : Euc 2) (1 + ε_lens k ^ 2 / 8)) :=
      ((convex_closedBall (0 : Euc 2) _).isConnected (Metric.nonempty_closedBall.mpr (by positivity))).image _
        ((lensInnerMap_contDiffOn (hε_lens_pos k)).continuousOn.mono hdom)
    have h0_mem : (0 : Euc 2) ∈ lensInnerMap (ε_lens k) '' Metric.closedBall (0 : Euc 2) (1 + ε_lens k ^ 2 / 8) :=
      ⟨0, Metric.mem_closedBall_self (by positivity), swarmW11_lensInnerMap_zero _⟩
    exact swarmW11_connected_subset_coreParam_ball (hr0 k) (hr4 k) hconn h0_mem
      ((hr_lens_disj k).mono_right (Metric.thickening_mono (by linarith [hr_e_le_rlens k, hr0 k]) _))
  -- Collar disjoint from foreign `F.W l`, and `cliffordTubularNhd 1` disjoint from ALL `outerCollar l`!
  have hCol_sub_renv : ∀ k, Set.range (outerCollar k).collarMap ⊆
      F.Φ_col k '' Metric.thickening (r_env k) parabLensBdry4D := fun k => by
    rintro _ ⟨p, rfl⟩
    rw [← heq k p, hdef k _]
    have hth : close2CollarEmbed (r_e k) (handleToEuc4 p.1) ∈ Metric.thickening (ρ'_top k) parabLensBdry4D :=
      Metric.thickening_mono (hr_e_lt_ρ' k) _
        (close2CollarEmbed_mem_thickening (hr0 k) (hr4 k) (outerCollarAnnulus_mem_close2CollarDomain p))
    exact ⟨_, Metric.thickening_mono (min_le_left _ _) _ (htw_maps k ⟨_, hth, rfl⟩), rfl⟩
  have hCol_disj_forW : ∀ k l, k ≠ l →
      Disjoint (Set.range (outerCollar k).collarMap) ((F.W l).wCore '' parabLens2D) := fun k l hkl =>
    ((hr_env_disj k).mono_right
      ((Set.subset_iUnion (fun q : {q : F.D.κ // q ≠ k} => (F.W q.1).wCore '' parabLens2D) ⟨l, hkl.symm⟩).trans
        Set.subset_union_right)).mono_left (hCol_sub_renv k)
  have hTub_disj_col : ∀ k l,
      Disjoint ((cornerChart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1)
        (Set.range (outerCollar l).collarMap) := fun k l => by
    by_cases hkl : k = l
    · subst hkl
      rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ ⟨p, hp⟩
      have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
        (close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall) hz
      rw [hCor_scaled k z hz4] at hp
      have hbd := close2CornerEmbedUnit_scaled_bounds true (hε_c_pos k) (by linarith [hε_c_le k])
        (Metric.closedBall_subset_closedBall (by norm_num) hz4)
      have h1_mem : close2CornerEmbedUnit true (ε_c k • z) ∈ Metric.thickening (F.ρ_c k) parabLensBdry4D :=
        Metric.thickening_mono ((hε_c_renv k).le.trans ((hr_env_le k).trans (F.ρ_cl_le k))) _ hbd.2.1
      have hce_th : close2CollarEmbed (r_e k) (handleToEuc4 p.1) ∈ Metric.thickening (ρ'_top k) parabLensBdry4D :=
        Metric.thickening_mono (hr_e_lt_ρ' k) _
          (close2CollarEmbed_mem_thickening (hr0 k) (hr4 k) (outerCollarAnnulus_mem_close2CollarDomain p))
      have h2_mem : topTwistDiffeo (F.W k).m (close2CollarEmbed (r_e k) (handleToEuc4 p.1)) ∈
          Metric.thickening (F.ρ_c k) parabLensBdry4D :=
        Metric.thickening_mono ((min_le_right _ _).trans (F.ρ_cl_le k)) _ (htw_maps k ⟨_, hce_th, rfl⟩)
      rw [← heq k p, hdef k _] at hp
      have hEq_tw := F.Φ_inj k h2_mem h1_mem hp
      have h1_fix := topTwistDiffeo_eq_self_of_abs_ge (-(F.W k).m) (p := close2CornerEmbedUnit true (ε_c k • z))
        (by linarith only [hbd.2.2])
      have hEq_ce : close2CollarEmbed (r_e k) (handleToEuc4 p.1) = close2CornerEmbedUnit true (ε_c k • z) := by
        have := congrArg (topTwistDiffeo (-(F.W k).m)) hEq_tw
        rwa [htw_inv k _ hce_th, h1_fix] at this
      have hmem_th : close2CornerEmbedUnit true (ε_c k • z) ∈ Metric.thickening (r_e k) parabLensBdry4D := by
        rw [← hEq_ce]; exact close2CollarEmbed_mem_thickening (hr0 k) (hr4 k) (outerCollarAnnulus_mem_close2CollarDomain p)
      exact Set.disjoint_left.mp
        (close2CornerEmbedUnit_tubNhd_disjoint_thickening true (hε_c_pos k) (by linarith [hε_c_le k])
          (lt_trans (hr_e_lt_cor k) (by linarith [hε_c_pos k])))
        ⟨ε_c k • z, ⟨z, hz, rfl⟩, rfl⟩ hmem_th
    · refine (F.N_pw hkl).mono ?_ ?_
      · exact ((Set.image_mono (close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall)).trans
          ((cornerChart k).chart.scaledEmbed_subset_imgBall (cornerChart k).scale_four.le)).trans
          ((hCor_N k).trans interior_subset)
      · rintro _ ⟨p, rfl⟩; rw [← heq l p]
        exact interior_subset (hsubN l ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩)
  -- Strip containment of `outerCollar k ∩ (A.F i).core`:
  have hCol_strip : ∀ k i (x : ClosedD2), (A.F i).core x ∈ Set.range (outerCollar k).collarMap →
      ∃ b : Bool, pairArcIndex A F.D.pair (k, b) = i ∧
        |((F.D.stripMap k b).symm x.1) 0| ≤ 1 / 4 + F.D.stripMargin k b / 2 ∧
        |((F.D.stripMap k b).symm x.1) 1 - F.D.stripY k b| ≤ F.D.stripMargin k b / 2 := by
    intro k i x ⟨p, hp⟩
    rw [← heq k p] at hp
    have hce_dom := outerCollarAnnulus_mem_close2CollarDomain p
    have hce_th : close2CollarEmbed (r_e k) (handleToEuc4 p.1) ∈ Metric.thickening (r_e k) parabLensBdry4D :=
      close2CollarEmbed_mem_thickening (hr0 k) (hr4 k) hce_dom
    have hmem_sh := (hobs k _ hce_dom).mp (hp.symm ▸ Or.inr (mem_iUnion.mpr ⟨i, x, rfl⟩))
    have htw_fix : ∀ z : Euc4, z ∈ Set.range parabSheetF ∪ Set.range parabSheetG →
        topTwistDiffeo (F.W k).m z = z := by
      rintro z (⟨q, rfl⟩ | ⟨q, rfl⟩)
      · rw [show q = WithLp.toLp 2 ![q 0, q 1] from by ext j; fin_cases j <;> rfl]
        exact topTwistDiffeo_fixes_parabSheetF _ _ _
      · rw [show q = WithLp.toLp 2 ![q 0, q 1] from by ext j; fin_cases j <;> rfl]
        exact topTwistDiffeo_fixes_parabSheetG _ _ _
    rw [hdef k _, htw_fix _ hmem_sh] at hp
    obtain ⟨q₀, hq₀, hdist⟩ := Metric.mem_thickening_iff.mp hce_th
    have hcoord : ∀ j : Fin 4, |close2CollarEmbed (r_e k) (handleToEuc4 p.1) j - q₀ j| < r_e k := fun j =>
      lt_of_le_of_lt (by simpa [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (close2CollarEmbed (r_e k) (handleToEuc4 p.1) - q₀) j) hdist
    have hsr_le : ∀ b : Bool, F.D.stripRadius k ≤ F.D.stripMargin k b := fun b => by
      cases b
      · exact (min_le_right _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
    have hfinish : ∀ (b : Bool) (u_st : Euc 2) (hu0 : |u_st 0| ≤ 1 / 4 + F.D.stripMargin k b / 2)
        (hu1 : |u_st 1 - F.D.stripY k b| ≤ F.D.stripMargin k b / 2),
        (A.F i).core x = (A.F (pairArcIndex A F.D.pair (k, b))).core
          ⟨F.D.stripMap k b u_st, ball_subset_closedBall (F.D.stripRect k b u_st
            (by linarith [F.D.stripMargin_pos k b]) (by linarith [F.D.stripMargin_pos k b])).1⟩ →
        ∃ b' : Bool, pairArcIndex A F.D.pair (k, b') = i ∧
          |((F.D.stripMap k b').symm x.1) 0| ≤ 1 / 4 + F.D.stripMargin k b' / 2 ∧
          |((F.D.stripMap k b').symm x.1) 1 - F.D.stripY k b'| ≤ F.D.stripMargin k b' / 2 := by
      intro b u_st hu0 hu1 hEq_b
      let x_b : ClosedD2 := ⟨F.D.stripMap k b u_st, ball_subset_closedBall (F.D.stripRect k b u_st
        (by linarith [F.D.stripMargin_pos k b]) (by linarith [F.D.stripMargin_pos k b])).1⟩
      by_cases hsame : (i, x) = (pairArcIndex A F.D.pair (k, b), x_b)
      · refine ⟨b, (Prod.mk.inj hsame).1.symm, ?_, ?_⟩
        · rw [congrArg Subtype.val (Prod.mk.inj hsame).2, (F.D.stripMap k b).symm_apply_apply]; exact hu0
        · rw [congrArg Subtype.val (Prod.mk.inj hsame).2, (F.D.stripMap k b).symm_apply_apply]; exact hu1
      · obtain ⟨l, s, hls | hls⟩ := F.D.covers i (pairArcIndex A F.D.pair (k, b)) x x_b hsame hEq_b
        · have hl_eq : l = k := by
            by_contra hlk
            have hmem_l : (A.F i).core x ∈ F.N l := by
              have h1 := congrArg Prod.fst hls.1; have h2 := congrArg Prod.snd hls.1; dsimp only at h1 h2
              have : (A.F (F.D.pair l).firstDisc).core ((F.D.pair l).firstPoint s) = (A.F i).core x := by
                subst h1; rw [h2]
              rw [← this]
              change (A.F (F.D.pair l).firstDisc).core ((F.D.pair l).endpoint true s).2 ∈ F.N l
              rw [← F.D.sideParam_end l true s]
              exact interior_subset (F.image_sub l (Or.inl ⟨endParam s, rfl⟩))
            have hmem_k : (A.F i).core x ∈ F.N k := by
              rw [← hp]; exact interior_subset (F.Φ_sub k ⟨_, Metric.thickening_mono (by linarith only [hrρ k, F.ρ_c_pos k]) _ hce_th, rfl⟩)
            exact Set.disjoint_left.mp (F.N_pw hlk) hmem_l hmem_k
          subst l
          have hi1 : pairArcIndex A F.D.pair (k, true) = i := (Prod.mk.inj hls.1).1
          have hx1 : x.1 = F.D.stripMap k true (stripLine (F.D.stripY k true) (endParam s)) := by
            have := congrArg Subtype.val (Prod.mk.inj hls.1).2
            rw [← this]
            change (((F.D.pair k).endpoint true s).2 : Euc 2) = _
            rw [← F.D.sideParam_end k true s]; rfl
          refine ⟨true, hi1, ?_, ?_⟩
          · rw [hx1, (F.D.stripMap k true).symm_apply_apply]
            cases s <;> simp [stripLine, endParam] <;> norm_num <;> linarith [F.D.stripMargin_pos k true]
          · rw [hx1, (F.D.stripMap k true).symm_apply_apply]
            change |F.D.stripY k true - F.D.stripY k true| ≤ _; rw [sub_self, abs_zero]; linarith [F.D.stripMargin_pos k true]
        · have hl_eq : l = k := by
            by_contra hlk
            have hmem_l : (A.F i).core x ∈ F.N l := by
              have h1 := congrArg Prod.fst hls.2; have h2 := congrArg Prod.snd hls.2; dsimp only at h1 h2
              have : (A.F (F.D.pair l).secondDisc).core ((F.D.pair l).secondPoint s) = (A.F i).core x := by
                subst h1; rw [h2]
              rw [← this]
              change (A.F (F.D.pair l).secondDisc).core ((F.D.pair l).endpoint false s).2 ∈ F.N l
              rw [← F.D.sideParam_end l false s]
              exact interior_subset (F.image_sub l (Or.inr ⟨endParam s, rfl⟩))
            have hmem_k : (A.F i).core x ∈ F.N k := by
              rw [← hp]; exact interior_subset (F.Φ_sub k ⟨_, Metric.thickening_mono (by linarith only [hrρ k, F.ρ_c_pos k]) _ hce_th, rfl⟩)
            exact Set.disjoint_left.mp (F.N_pw hlk) hmem_l hmem_k
          subst l
          have hi2 : pairArcIndex A F.D.pair (k, false) = i := (Prod.mk.inj hls.2).1
          have hx2 : x.1 = F.D.stripMap k false (stripLine (F.D.stripY k false) (endParam s)) := by
            have := congrArg Subtype.val (Prod.mk.inj hls.2).2
            rw [← this]
            change (((F.D.pair k).endpoint false s).2 : Euc 2) = _
            rw [← F.D.sideParam_end k false s]; rfl
          refine ⟨false, hi2, ?_, ?_⟩
          · rw [hx2, (F.D.stripMap k false).symm_apply_apply]
            cases s <;> simp [stripLine, endParam] <;> norm_num <;> linarith [F.D.stripMargin_pos k false]
          · rw [hx2, (F.D.stripMap k false).symm_apply_apply]
            change |F.D.stripY k false - F.D.stripY k false| ≤ _; rw [sub_self, abs_zero]; linarith [F.D.stripMargin_pos k false]
    rcases hmem_sh with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hs : |q 0| ≤ 1 + r_e k := by
        have h1 := hcoord 1; rw [← hq] at h1
        have h1' : |q 0 - q₀ 1| < r_e k := h1
        have htri : |q 0| ≤ |q 0 - q₀ 1| + |q₀ 1| := by
          have := abs_add_le (q 0 - q₀ 1) (q₀ 1); rwa [sub_add_cancel] at this
        linarith [hq₀.2.2.1]
      have ht : |q 1| < r_e k := by
        have h3 := hcoord 3; rw [← hq, hq₀.2.1, sub_zero] at h3; exact h3
      rw [← hq, show q = WithLp.toLp 2 ![q 0, q 1] from by ext j; fin_cases j <;> rfl,
        F.Φ_F k (q 0) (q 1) (by linarith [hrρ k]) (by linarith [hrρ k])] at hp
      let u_st : Euc 2 := stage3ArcAffine (F.D.stripY k true) false (flipEuc2 (F.orient k) (WithLp.toLp 2 ![q 0, q 1]))
      have hu0 : |u_st 0| ≤ 1 / 4 + F.D.stripMargin k true / 2 := by
        have h0 : u_st 0 = q 0 / 4 := by dsimp only [u_st]; cases F.orient k <;> simp [stage3ArcAffine, flipEuc2]
        rw [h0, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith only [hs, hr_e_lt_sr k, hsr_le true, F.D.stripRadius_pos k]
      have hu1 : |u_st 1 - F.D.stripY k true| ≤ F.D.stripMargin k true / 2 := by
        have h1 : u_st 1 - F.D.stripY k true = if F.orient k then -q 1 else q 1 := by
          dsimp only [u_st]; cases F.orient k <;> simp [stage3ArcAffine, flipEuc2]
        rw [h1]; cases F.orient k <;> simpa using (by linarith only [ht, hr_e_lt_sr k, hsr_le true, F.D.stripRadius_pos k] : |q 1| ≤ F.D.stripMargin k true / 2)
      refine hfinish true u_st hu0 hu1 ?_
      rw [← hp]
      have hz4 : (WithLp.toLp 2 ![q 0, q 1, (0 : ℝ), 0] : Euc4) = euc2ProdToEuc4 (WithLp.toLp 2 ![q 0, q 1], 0) := by
        ext j; fin_cases j <;> rfl
      unfold Stage3DiscWhitneyArcs_A4.orientedFirstStripMap Stage3DiscWhitneyArcs_A4.firstStripMap stage3StripBaseLift
      rw [hz4]; simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact (A.F (F.D.pair k).firstDisc).extMap_eq (⟨F.D.stripMap k true u_st, _⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    · have hs : |q 1| ≤ 1 + r_e k := by
        have h1 := hcoord 1; rw [← hq] at h1
        have h1' : |q 1 - q₀ 1| < r_e k := h1
        have htri : |q 1| ≤ |q 1 - q₀ 1| + |q₀ 1| := by
          have := abs_add_le (q 1 - q₀ 1) (q₀ 1); rwa [sub_add_cancel] at this
        linarith [hq₀.2.2.1]
      have ht : |q 0| < r_e k := by
        have h0 := hcoord 0; rw [← hq, hq₀.1, sub_zero] at h0; exact h0
      rw [← hq, show q = WithLp.toLp 2 ![q 0, q 1] from by ext j; fin_cases j <;> rfl,
        F.Φ_G k (q 0) (q 1) (by linarith [hrρ k]) (by linarith [hrρ k])] at hp
      let u_st : Euc 2 := stage3ArcAffine (F.D.stripY k false) true (WithLp.toLp 2 ![q 0, q 1])
      have hu0 : |u_st 0| ≤ 1 / 4 + F.D.stripMargin k false / 2 := by
        change |q 1 / 4| ≤ _; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith only [hs, hr_e_lt_sr k, hsr_le false, F.D.stripRadius_pos k]
      have hu1 : |u_st 1 - F.D.stripY k false| ≤ F.D.stripMargin k false / 2 := by
        change |F.D.stripY k false + q 0 - F.D.stripY k false| ≤ _
        rw [add_sub_cancel_left]; linarith only [ht, hr_e_lt_sr k, hsr_le false, F.D.stripRadius_pos k]
      refine hfinish false u_st hu0 hu1 ?_
      rw [← hp]
      have hz4 : (WithLp.toLp 2 ![q 0, q 1, (0 : ℝ), 0] : Euc4) = euc2ProdToEuc4 (WithLp.toLp 2 ![q 0, q 1], 0) := by
        ext j; fin_cases j <;> rfl
      unfold Stage3DiscWhitneyArcs_A4.secondStripMap stage3StripBaseLift
      rw [hz4]; simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact (A.F (F.D.pair k).secondDisc).extMap_eq (⟨F.D.stripMap k false u_st, _⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  -- Step 5: Build `P1ARelativeCollarExcision` in 1 call to `close2_relativeCollarExcision`!
  let U_exc : F.D.κ → Set M := fun k => collarExt k '' boostAnnulusOpen (1 / 8)
  have hOpen_homeo : ∀ k : F.D.κ, ∃ (hU : IsOpen (U_exc k)) (e : boostAnnulusOpen (1 / 8) ≃ₜ U_exc k),
      ∀ x : boostAnnulusOpen (1 / 8), (e x).1 = collarExt k x.1 := fun k => by
    have hsub_dom := boostAnnulusOpen_eighth_subset_close2CollarDomain
    obtain ⟨ec, _, hec_src, hec_tgt, hec_symm, hec_apply⟩ :=
      openPartialHomeomorph_of_injOn_bijective_fderiv isOpen_close2CollarDomain (hsm k) (hinj k) (hbij k)
    have hU_eq : U_exc k = ec.symm '' boostAnnulusOpen (1 / 8) := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hec_symm x (hsub_dom hx)⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (hec_symm x (hsub_dom hx)).symm⟩
    have hU_open : IsOpen (U_exc k) := by
      rw [hU_eq]
      exact (ec.symm.isOpen_image_iff_of_subset_source (by simpa [hec_tgt] using hsub_dom)).mpr
        (isOpen_boostAnnulusOpen (1 / 8))
    have hU_sub_src : U_exc k ⊆ ec.source := by rw [hec_src]; exact Set.image_mono hsub_dom
    refine ⟨hU_open, {
      toFun := fun x => ⟨collarExt k x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨ec y.1, by rcases y.2 with ⟨x, hx, hEq⟩; rw [← hEq, hec_apply x (hsub_dom hx)]; exact hx⟩
      left_inv := fun x => Subtype.ext (hec_apply x.1 (hsub_dom x.2))
      right_inv := fun y => Subtype.ext (by
        rcases y.2 with ⟨x, hx, hEq⟩; change collarExt k (ec y.1) = y.1; rw [← hEq, hec_apply x (hsub_dom hx)])
      continuous_toFun := continuous_induced_rng.mpr
        ((hsm k).continuousOn.comp_continuous continuous_subtype_val fun x => hsub_dom x.2)
      continuous_invFun := continuous_induced_rng.mpr
        (ec.continuousOn.comp_continuous continuous_subtype_val fun y => hU_sub_src y.2)
    }, fun _ => rfl⟩
  choose hU_exc_open Φ_exc hΦ_exc_val using hOpen_homeo
  have hU_sub_N : ∀ k, U_exc k ⊆ F.N k := fun k =>
    (Set.image_mono boostAnnulusOpen_eighth_subset_close2CollarDomain).trans ((hsubN k).trans interior_subset)
  let excision : P1ARelativeCollarExcision
      (fun k => (col.outerCollar k).collarMap '' outerCollarClosedHalf) r η_fill
      (stage3WhitneyObstacle P A.F) :=
    close2_relativeCollarExcision U_exc hU_exc_open (F.N_lf.subset hU_sub_N)
      (fun k l hkl => (F.N_pw hkl).mono (hU_sub_N k) (hU_sub_N l))
      (fun k => (hasControlDiameter_mono_radius
        (p1aPreparedDiscWhitneyLoopRadius_le_excision η_fill) (F.N_small k)).mono (hU_sub_N k))
      r_e hr0 hr4 Φ_exc
      (fun k x => by
        rw [hΦ_exc_val k x]
        constructor
        · rintro ⟨p, hp, hEq⟩
          change (outerCollar k).collarMap p = collarExt k x.1 at hEq
          rw [← heq k p] at hEq
          have hx_eq := hinj k (outerCollarAnnulus_mem_close2CollarDomain p)
            (boostAnnulusOpen_eighth_subset_close2CollarDomain x.2) hEq
          rw [← hx_eq]; refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_handleToEuc4]
          · exact hp
          · exact norm_le_one_of_closedD2 p.1.1
          · exact norm_le_one_of_closedD2 p.1.2
        · intro hbox
          let p : outerCollarAnnulus :=
            ⟨(⟨(euc4ToEuc2Prod x.1).1, mem_closedBall_zero_iff.mpr hbox.2.1⟩,
              ⟨(euc4ToEuc2Prod x.1).2, mem_closedBall_zero_iff.mpr hbox.2.2⟩),
              by change (1 / 4 : ℝ) ≤ ‖(euc4ToEuc2Prod x.1).1‖; linarith only [hbox.1]⟩
          refine ⟨p, hbox.1, ?_⟩
          change (outerCollar k).collarMap p = collarExt k x.1
          rw [← heq k p, show handleToEuc4 p.1 = x.1 from euc2ProdToEuc4_euc4ToEuc2Prod x.1])
      (fun k => by
        rintro _ ⟨p, hp, rfl⟩
        change (outerCollar k).collarMap p ∈ U_exc k
        rw [← heq k p]
        refine ⟨handleToEuc4 p.1, ⟨?_, ?_, ?_⟩, rfl⟩ <;> rw [euc4ToEuc2Prod_handleToEuc4]
        · have hp' : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := hp; linarith only [hp']
        · linarith only [norm_le_one_of_closedD2 p.1.1]
        · linarith only [norm_le_one_of_closedD2 p.1.2])
      (fun k x => by rw [hΦ_exc_val k x]; exact hobs k x.1 (boostAnnulusOpen_eighth_subset_close2CollarDomain x.2))
  -- Step 6: Build raw inner framed discs `D₀ k` and verify `inner_match`, `band_*`, `GP0`, and `hits_in_subLens`!
  let b₀ : F.D.κ → FramedDiskBoundary M K := fun k =>
    ⟨(b_W k).map, (b_W k).isEmbedding,
      (b_W k).disjoint_obstacle.mono_right (Set.subset_union_left.trans Set.subset_union_left)⟩
  let extD₀ : F.D.κ → Euc4 → M := fun k => (F.W k).Ψ_W ∘ swarmW04GHandleMap (r_e k)
  have hmem_W : ∀ k z, swarmW04GHandleMap (r_e k) z ∈ Metric.thickening (F.W k).r_W parabLens4D := fun k z =>
    Metric.thickening_mono ((hr_top_le k).trans (F.W k).hrtop_le) _ (swarmW04G_handleMap_mem_thickening (hr0 k) (hr4 k) z)
  have hext_sm : ∀ k, ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (extD₀ k) := fun k z =>
    ((F.W k).contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds (hmem_W k z))).comp z
      (swarmW04G_contDiff_handleMap (hr0 k) (hr4 k)).contMDiff.contMDiffAt
  have hext_bij : ∀ k, ∀ z ∈ swarmW04GHandleOmega,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (extD₀ k z) ∘ extD₀ k) z) := fun k z hz => by
    obtain ⟨hd, hb⟩ := swarmW04G_handleMap_bij (hr0 k) (hr4 k) hz
    exact swarmW04D_bij_comp
      ((F.W k).contMDiffOn_Ψ.contMDiffAt (Metric.isOpen_thickening.mem_nhds (hmem_W k z)))
      ((F.W k).bij_fderiv_Ψ _ (hmem_W k z)) hd hb
  have hBand_to_colDom : ∀ (p : StandardHandle), (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      euc2ProdToEuc4 ((1 / 2 : ℝ) • (p.1 : Euc 2), (p.2 : Euc 2)) ∈ close2CollarDomain := fun p hp => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [hp]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [norm_le_one_of_closedD2 p.1]
    · linarith only [norm_le_one_of_closedD2 p.2]
  have hBand_eq_collarExt : ∀ k (p : StandardHandle), (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      extD₀ k (handleToEuc4 p) = collarExt k (euc2ProdToEuc4 ((1 / 2 : ℝ) • (p.1 : Euc 2), (p.2 : Euc 2))) := fun k p hp => by
    change (F.W k).Ψ_W (swarmW04GHandleMap (r_e k) (handleToEuc4 p)) = _
    rw [swarmW04G_handleMap_eq_lin (swarmW04G_handleToEuc4_mem_omega p)]
    rw [hce_eq_W k _ (hBand_to_colDom p hp)]
    rfl
  let D₀ : ∀ k, CInfFramedDisc (b₀ k) := fun k => {
    framing := ⟨fun p => extD₀ k (handleToEuc4 p),
      (hext_sm k).continuous.comp isEmbedding_handleToEuc4.continuous⟩
    agrees_boundary := fun p => by
      have hp1 : (7 / 16 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num
      exact (hBand_eq_collarExt k p.1 hp1).trans (by
        have hseam := (outerCollar k).seam_eq p
        rw [← heq k _] at hseam
        exact hseam)
    disjoint_K := (((F.W k).disj_K.mono_right Set.subset_union_left).mono_left
      (by rintro _ ⟨p, rfl⟩; exact ⟨_, hmem_W k _, rfl⟩))
    locally_injective := fun p => by
      obtain ⟨V, hVo, hpV, -, hVinj, -⟩ := exists_open_injOn_of_contMDiffOn_bijective_fderiv
        swarmW04G_isOpen_handleOmega (hext_sm k).contMDiffOn (hext_bij k)
        swarmW04G_isOpen_handleOmega subset_rfl (swarmW04G_handleToEuc4_mem_omega p)
      exact ⟨handleToEuc4 ⁻¹' V,
        isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds (hVo.mem_nhds hpV),
        fun q₁ h₁ q₂ h₂ h => isEmbedding_handleToEuc4.injective (hVinj h₁ h₂ h)⟩
    extMap := extD₀ k
    contMDiff_extMap := hext_sm k
    extMap_eq := fun _ => rfl
  }
  have hD₀_core : ∀ k (x : ClosedD2), (D₀ k).core x = (F.W k).wCore (swarmW04GCoreParam (r_e k) x) := fun k x => by
    change (F.W k).Ψ_W (swarmW04GHandleMap (r_e k) (euc2ProdToEuc4 ((x : Euc 2), 0))) = _
    rw [swarmW04G_handleMap_core (norm_le_one_of_closedD2 x)]; rfl
  have hD₀_inner_match : ∀ k (p : outerCollarAnnulus) (hp : ‖(p.1.1 : Euc 2)‖ ≤ 1 / 2),
      (outerCollar k).collarMap p = (D₀ k).framing (preparedInnerHandle p hp) := fun k p hp => by
    have h2ge : (7 / 16 : ℝ) ≤ ‖((preparedInnerHandle p hp).1 : Euc 2)‖ := by
      change 7 / 16 ≤ ‖(2 : ℝ) • (p.1.1 : Euc 2)‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h14 : (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := p.2; linarith only [h14]
    rw [← heq k p]
    change collarExt k (handleToEuc4 p.1) = extD₀ k (handleToEuc4 (preparedInnerHandle p hp))
    rw [hBand_eq_collarExt k (preparedInnerHandle p hp) h2ge]
    congr 1; apply euc4_ext <;> simp [preparedInnerHandle, handleToEuc4, euc2ProdToEuc4, smul_smul]
  have hD₀_band_inj : ∀ k (p q : StandardHandle),
      (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → (7 / 16 : ℝ) ≤ ‖(q.1 : Euc 2)‖ →
      (D₀ k).framing p = (D₀ k).framing q → p = q := fun k p q hp hq hEq => by
    change extD₀ k (handleToEuc4 p) = extD₀ k (handleToEuc4 q) at hEq
    rw [hBand_eq_collarExt k p hp, hBand_eq_collarExt k q hq] at hEq
    have h1 := hinj k (hBand_to_colDom p hp) (hBand_to_colDom q hq) hEq
    have h2 := congrArg euc4ToEuc2Prod h1
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at h2
    exact Prod.ext (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) h2.1))
      (Subtype.ext h2.2)
  have hD₀_band_own_clear : ∀ k (p : StandardHandle),
      (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
      (D₀ k).framing p ∉ (outerCollar k).collarMap '' outerCollarClosedHalf := fun k p hp hlt ⟨q, hq, hEq⟩ => by
    rw [← heq k q] at hEq
    change collarExt k (handleToEuc4 q.1) = extD₀ k (handleToEuc4 p) at hEq
    rw [hBand_eq_collarExt k p hp] at hEq
    have h1 := hinj k (outerCollarAnnulus_mem_close2CollarDomain q) (hBand_to_colDom p hp) hEq
    have h2 := congrArg (fun z => ‖(euc4ToEuc2Prod z).1‖) h1
    rw [euc4ToEuc2Prod_handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h2
    have hq12 : (1 / 2 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ := hq
    linarith only [h2, hq12, hlt]
  have hD₀_band_foreign_clear : ∀ k l, k ≠ l → ∀ p : StandardHandle,
      (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (D₀ k).framing p ∉ Set.range (outerCollar l).collarMap := fun k l hkl p hp ⟨q, hq⟩ => by
    have hNk : (D₀ k).framing p ∈ F.N k := by
      change extD₀ k (handleToEuc4 p) ∈ F.N k
      rw [hBand_eq_collarExt k p hp]; exact interior_subset (hsubN k ⟨_, hBand_to_colDom p hp, rfl⟩)
    have hNl : (D₀ k).framing p ∈ F.N l := by
      rw [← hq, ← heq l q]; exact interior_subset (hsubN l ⟨_, outerCollarAnnulus_mem_close2CollarDomain q, rfl⟩)
    exact Set.disjoint_left.mp (F.N_pw hkl) hNk hNl
  have hD₀_band_disj_other : ∀ k l, k ≠ l → ∀ (x : ClosedD2),
      (7 / 16 : ℝ) ≤ ‖(x : Euc 2)‖ → (D₀ k).core x ∉ Set.range (D₀ l).core := fun k l hkl x hx ⟨y, hy⟩ => by
    let p₀ : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    let z₀ : Euc4 := euc2ProdToEuc4 ((1 / 2 : ℝ) • (x : Euc 2), (0 : Euc 2))
    have hcol : (D₀ k).core x ∈ F.Φ_col k '' Metric.thickening (r_env k) parabLensBdry4D := by
      change extD₀ k (handleToEuc4 p₀) ∈ _
      rw [hBand_eq_collarExt k p₀ hx, hdef k z₀]
      have hth : close2CollarEmbed (r_e k) z₀ ∈ Metric.thickening (ρ'_top k) parabLensBdry4D :=
        Metric.thickening_mono (hr_e_lt_ρ' k) _
          (close2CollarEmbed_mem_thickening (hr0 k) (hr4 k) (hBand_to_colDom p₀ hx))
      exact ⟨_, Metric.thickening_mono (min_le_left _ _) _ (htw_maps k ⟨_, hth, rfl⟩), rfl⟩
    have hWl : (D₀ k).core x ∈ (F.W l).wCore '' parabLens2D := by
      rw [← hy, hD₀_core l y]
      exact ⟨_, parabLensInt2D_subset_parabLens2D (swarmW04G_coreParam_mem_intLens (hr0 l) (hr4 l) (norm_le_one_of_closedD2 y)), rfl⟩
    exact Set.disjoint_left.mp (hr_env_disj k) hcol
      (Or.inr (mem_iUnion.mpr ⟨⟨l, hkl.symm⟩, hWl⟩))
  have hCol_disj_ownSub : ∀ k, Disjoint (Set.range (outerCollar k).collarMap)
      ((F.W k).wCore '' (lensInnerMap (ε_lens k) '' Metric.closedBall (0 : Euc 2) (1 + ε_lens k ^ 2 / 8))) := fun k =>
    (hr_ret_disj k).mono_left (by
      rintro _ ⟨p, rfl⟩
      rw [← heq k p, hdef k _]
      have hth : close2CollarEmbed (r_e k) (handleToEuc4 p.1) ∈ Metric.thickening (ρ''_top k) parabLensBdry4D :=
        Metric.thickening_mono (hr_e_le_ρ'' k) _
          (close2CollarEmbed_mem_thickening (hr0 k) (hr4 k) (outerCollarAnnulus_mem_close2CollarDomain p))
      exact ⟨_, htw_ret_maps k ⟨_, hth, rfl⟩, rfl⟩)
  have hD₀_band_disj_ownSub : ∀ k (p : StandardHandle), (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (D₀ k).framing p ∉
        (F.W k).wCore '' (lensInnerMap (ε_lens k) '' Metric.closedBall (0 : Euc 2) (1 + ε_lens k ^ 2 / 8)) := fun k p hp =>
    Set.disjoint_left.mp (hr_ret_disj k) (by
      change extD₀ k (handleToEuc4 p) ∈ _
      rw [hBand_eq_collarExt k p hp, hdef k _]
      have hth : close2CollarEmbed (r_e k) (euc2ProdToEuc4 ((1 / 2 : ℝ) • (p.1 : Euc 2), (p.2 : Euc 2))) ∈
          Metric.thickening (ρ''_top k) parabLensBdry4D :=
        Metric.thickening_mono (hr_e_le_ρ'' k) _
          (close2CollarEmbed_mem_thickening (hr0 k) (hr4 k) (hBand_to_colDom p hp))
      exact ⟨_, htw_ret_maps k ⟨_, hth, rfl⟩, rfl⟩)
  -- Verify `SwarmW04EDiscGP0 A (D₀ k)` and `D₀_hits_in_subLens`:
  have hD₀_GP0 : ∀ k, SwarmW04EDiscGP0 A (D₀ k) := fun k => by
    obtain ⟨I_env, hI_env_fin, hI_env⟩ := F.env_finite k
    have hCol_sub_N : Set.range (outerCollar k).collarMap ⊆ F.N k := by
      rintro _ ⟨p, rfl⟩
      rw [← heq k p]; exact interior_subset (hsubN k ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩)
    have hdisj_bdy : Disjoint (Set.range (D₀ k).framing) (⋃ l, Set.range (P.boundary l).map) :=
      ((F.W k).disj_K.mono_right Set.subset_union_right).mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨_, hmem_W k _, rfl⟩)
    have hD₀_b_avoid_F : ∀ (q : attachingRegion) (l : ι) (w : ClosedD2), (b₀ k).map q ≠ (A.F l).core w :=
      fun q l w h => Set.disjoint_left.mp (b_W k).disjoint_obstacle ⟨q, rfl⟩ (Or.inr (mem_iUnion.mpr ⟨l, w, h.symm⟩))
    have hD₀_b_avoid_G : ∀ (q : attachingRegion) (l : ι) (u : SphereS2), (b₀ k).map q ≠ (A.G l).core u :=
      fun q l u h => Set.disjoint_left.mp (F.N_avoid k)
        (hCol_sub_N ⟨_, (outerCollar k).seam_eq q⟩) (Or.inr (mem_iUnion.mpr ⟨l, u, h.symm⟩))
    have hD₀_open_of_hit : ∀ z : ClosedD2,
        (D₀ k).core z ∈ (⋃ i, Set.range (A.F i).core) ∪ ⋃ i, Set.range (A.G i).core →
        (z : Euc 2) ∈ OpenD2 := fun z hz =>
      swarmW04E_core_open_of_not_bdy (D₀ k) fun ⟨q, hq⟩ => by
        rcases hz with hF | hG
        · obtain ⟨l, w, hw⟩ := mem_iUnion.mp hF; exact hD₀_b_avoid_F q l w (hq.trans hw.symm)
        · obtain ⟨l, u, hu⟩ := mem_iUnion.mp hG; exact hD₀_b_avoid_G q l u (hq.trans hu.symm)
    have hD₀_germ : ∀ z : ClosedD2, (z : Euc 2) ∈ OpenD2 →
        discCoreMap4D (D₀ k) =ᶠ[𝓝 (z : Euc 2)] (fun v => (F.W k).wCore (swarmW04GCoreParam (r_e k) v)) := fun z hz => by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with v hv
      rw [discCoreMap4D_eq_core (D₀ k) ⟨v, Metric.ball_subset_closedBall hv⟩]
      exact hD₀_core k ⟨v, Metric.ball_subset_closedBall hv⟩
    have hK_core_cpt : IsCompact (swarmW04GCoreParam (r_e k) '' Metric.closedBall (0 : Euc 2) 1) :=
      (isCompact_closedBall _ _).image (swarmW04G_contDiff_coreParam (hr0 k) (hr4 k)).continuous
    have hK_core_sub : swarmW04GCoreParam (r_e k) '' Metric.closedBall (0 : Euc 2) 1 ⊆
        swarmW04LensLift ⁻¹' Metric.thickening (F.W k).r_W parabLens4D := by
      rintro _ ⟨u, hu, rfl⟩
      have hint := swarmW04G_coreParam_mem_intLens (hr0 k) (hr4 k) (mem_closedBall_zero_iff.mp hu)
      exact Metric.self_subset_thickening (F.W k).hrW_pos _ ⟨rfl, rfl, hint.1.le, hint.2.1.le, hint.2.2.le⟩
    have hfin_core : ∀ f : Euc 2 → M, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f →
        (∀ p ∈ parabLensInt2D, ∀ y ∈ Metric.closedBall (0 : Euc 2) 1,
          IsManifoldTransverseAt 4 (F.W k).wCore f p y) →
        {pq : ClosedD2 × ClosedD2 | (D₀ k).core pq.1 = f pq.2.1}.Finite := by
      intro f hf htr
      have hfin2 := finite_manifold_transverse_intersections (rfl : 2 + 2 = 4)
        hK_core_cpt (Metric.isOpen_thickening.preimage swarmW04_contDiff_lensLift.continuous) hK_core_sub
        (swarmW04_wCore_contMDiffOn (F.W k)) (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _)
        hf.contMDiffOn (fun x hx y hy => by
          obtain ⟨u, hu, rfl⟩ := hx
          exact htr _ (swarmW04G_coreParam_mem_intLens (hr0 k) (hr4 k) (mem_closedBall_zero_iff.mp hu)) y hy)
      refine Set.Finite.of_finite_image (f := fun pq : ClosedD2 × ClosedD2 =>
          (swarmW04GCoreParam (r_e k) pq.1.1, pq.2.1)) (hfin2.subset ?_) ?_
      · rintro _ ⟨pq, hpq, rfl⟩
        refine ⟨⟨pq.1.1, pq.1.2, rfl⟩, pq.2.2, ?_⟩
        have hpq' : (D₀ k).core pq.1 = f pq.2.1 := hpq
        rwa [hD₀_core k] at hpq'
      · intro pq _ pq' _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Subtype.ext (swarmW04G_injective_coreParam (hr0 k) (hr4 k) h.1)) (Subtype.ext h.2)
    refine {
      bij := fun p => hext_bij k _ (swarmW04G_handleToEuc4_mem_omega p)
      dp_fin := Set.Finite.of_finite_image
        (f := fun pq : ClosedD2 × ClosedD2 => (swarmW04GCoreParam (r_e k) pq.1.1, swarmW04GCoreParam (r_e k) pq.2.1))
        ((F.W k).core_finite_dp.subset (by
          rintro _ ⟨pq, ⟨hne, heq⟩, rfl⟩
          rw [hD₀_core k, hD₀_core k] at heq
          exact ⟨parabLensInt2D_subset_parabLens2D (swarmW04G_coreParam_mem_intLens (hr0 k) (hr4 k) (norm_le_one_of_closedD2 pq.1)),
            parabLensInt2D_subset_parabLens2D (swarmW04G_coreParam_mem_intLens (hr0 k) (hr4 k) (norm_le_one_of_closedD2 pq.2)),
            fun h => hne (Subtype.ext (swarmW04G_injective_coreParam (hr0 k) (hr4 k) h)), heq⟩))
        (fun pq _ pq' _ h => by
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (Subtype.ext (swarmW04G_injective_coreParam (hr0 k) (hr4 k) h.1))
            (Subtype.ext (swarmW04G_injective_coreParam (hr0 k) (hr4 k) h.2)))
      dp_open := fun z₁ z₂ hne heq => by
        rw [hD₀_core k, hD₀_core k] at heq
        have hne' : swarmW04GCoreParam (r_e k) z₁.1 ≠ swarmW04GCoreParam (r_e k) z₂.1 :=
          fun h => hne (Subtype.ext (swarmW04G_injective_coreParam (hr0 k) (hr4 k) h))
        have h1_lens := parabLensInt2D_subset_parabLens2D (swarmW04G_coreParam_mem_intLens (hr0 k) (hr4 k) (norm_le_one_of_closedD2 z₁))
        have h2_lens := parabLensInt2D_subset_parabLens2D (swarmW04G_coreParam_mem_intLens (hr0 k) (hr4 k) (norm_le_one_of_closedD2 z₂))
        have hr_dp : r_e k / 2 ≤ δ_dp k := by
          have h1 : δ_in' k ≤ δ_dp k := (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          linarith only [h1, hr_e_lt_δin k, hr0 k]
        exact ⟨mem_ball_zero_iff.mpr (lt_of_le_of_ne (norm_le_one_of_closedD2 z₁) fun h1 =>
            hδ_dp k _ (Metric.thickening_mono hr_dp _ (swarmW04G_coreParam_bdry_mem_thickening (hr0 k) (hr4 k) h1)) h1_lens _ h2_lens hne' heq),
          mem_ball_zero_iff.mpr (lt_of_le_of_ne (norm_le_one_of_closedD2 z₂) fun h2 =>
            hδ_dp k _ (Metric.thickening_mono hr_dp _ (swarmW04G_coreParam_bdry_mem_thickening (hr0 k) (hr4 k) h2)) h2_lens _ h1_lens hne'.symm heq.symm)⟩
      bdy_avoid := fun z hz => Set.disjoint_left.mp hdisj_bdy ((D₀ k).range_core_subset ⟨z, rfl⟩) hz
      b_avoid_F := hD₀_b_avoid_F
      b_avoid_G := hD₀_b_avoid_G
      hitF_fin := (hI_env_fin.biUnion fun l _ =>
        (hfin_core (discCoreMap4D (A.F l)) (swarmW03_contMDiff_discCoreMap4D _)
          (fun p hp y hy => F.whole_F_tr k l p hp ⟨y, hy⟩)).image
          (fun pq : ClosedD2 × ClosedD2 => (pq.1, l, pq.2))).subset (by
        rintro ⟨z, l, w⟩ hEq
        have hEq' : (D₀ k).core z = (A.F l).core w := hEq
        have hl : l ∈ I_env := hI_env l _ (swarmW04G_coreParam_mem_intLens (hr0 k) (hr4 k) (norm_le_one_of_closedD2 z))
          (Or.inl (by rw [← hD₀_core k, hEq']; exact (A.F l).range_core_subset ⟨w, rfl⟩))
        exact mem_iUnion₂.mpr ⟨l, hl, ⟨(z, w), by change (D₀ k).core z = discCoreMap4D (A.F l) w.1; rw [discCoreMap4D_eq_core]; exact hEq', rfl⟩⟩)
      hitF_tr := fun z l w hzw => by
        have hz := hD₀_open_of_hit z (Or.inl (mem_iUnion.mpr ⟨l, w, hzw.symm⟩))
        rw [swarmW04E_sign_congr_nhds P.orient (hD₀_germ z hz)]
        exact swarmW11_tr_transport P.orient (F.W k) (hr0 k) (hr4 k) (norm_le_one_of_closedD2 z)
          (by rw [discCoreMap4D_eq_core, ← hD₀_core k, hzw])
          (F.whole_F_tr k l _ (swarmW04G_coreParam_mem_intLens (hr0 k) (hr4 k) (norm_le_one_of_closedD2 z)) w)
      hitG_fin := fun l => by
        have hGP : ∀ p ∈ parabLensInt2D, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
            IsManifoldTransverseAt 4 (F.W k).wCore (swarmW04EGPlus (A.G l)) p u := fun p hp u hu => by
          have h := F.whole_G_tr k l ⟨WithLp.toLp 2 ![(0 : ℝ), 0, 1], by
            rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp⟩ p hp u hu
          rw [swarmW04E_sphereLocalCoreMap4D_eq] at h; simpa using h
        have hGM : ∀ p ∈ parabLensInt2D, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
            IsManifoldTransverseAt 4 (F.W k).wCore (swarmW04EGMinus (A.G l)) p u := fun p hp u hu => by
          have h := F.whole_G_tr k l ⟨WithLp.toLp 2 ![(0 : ℝ), 0, -1], by
            rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp⟩ p hp u hu
          rw [swarmW04E_sphereLocalCoreMap4D_eq] at h
          have hneg : ¬ (0 : ℝ) ≤ (WithLp.toLp 2 ![(0 : ℝ), 0, -1] : Euc 3) 2 := by change ¬ (0 : ℝ) ≤ -1; norm_num
          rwa [ite_eq_right hneg] at h
        refine (((hfin_core _ (swarmW04E_contMDiff_GPlus _) hGP).image
          (fun pq : ClosedD2 × ClosedD2 => (pq.1, (⟨sphereS2HemispherePlus pq.2.1, sphereS2HemispherePlus_mem_sphere _⟩ : SphereS2)))).union
          ((hfin_core _ (swarmW04E_contMDiff_GMinus _) hGM).image
          (fun pq : ClosedD2 × ClosedD2 => (pq.1, (⟨sphereS2HemisphereMinusOriented pq.2.1, sphereS2HemisphereMinusOriented_mem_sphere _⟩ : SphereS2))))).subset ?_
        rintro ⟨z, u⟩ hEq
        have hEq' : (D₀ k).core z = (A.G l).core u := hEq
        have hcore := swarmW04E_core_eq_hemi (A.G l) u
        have hpar := sphereLocalParam4D_sphereLocalCoord4D u
        have hu := swarmW04E_sphereLocalCoord4D_norm_le u
        unfold sphereLocalParam4D at hpar
        by_cases hu2 : 0 ≤ (u : Euc 3) 2
        · rw [ite_eq_left hu2] at hcore hpar
          exact Or.inl ⟨(z, ⟨sphereLocalCoord4D u, mem_closedBall_zero_iff.mpr hu⟩), hEq'.trans hcore, Prod.ext rfl (Subtype.ext hpar)⟩
        · rw [ite_eq_right hu2] at hcore hpar
          exact Or.inr ⟨(z, ⟨sphereLocalCoord4D u, mem_closedBall_zero_iff.mpr hu⟩), hEq'.trans hcore, Prod.ext rfl (Subtype.ext hpar)⟩
      hitG_tr := fun z l u hzu => by
        have hz := hD₀_open_of_hit z (Or.inr (mem_iUnion.mpr ⟨l, u, hzu.symm⟩))
        rw [swarmW04E_sign_congr_nhds P.orient (hD₀_germ z hz)]
        exact swarmW11_tr_transport P.orient (F.W k) (hr0 k) (hr4 k) (norm_le_one_of_closedD2 z)
          (by rw [swarmW04E_sphereLocalCoreMap4D_coord, ← hD₀_core k, hzu])
          (F.whole_G_tr k l u _ (swarmW04G_coreParam_mem_intLens (hr0 k) (hr4 k) (norm_le_one_of_closedD2 z)) _
            (mem_closedBall_zero_iff.mpr (swarmW04E_sphereLocalCoord4D_norm_le u)))
      avoid_dp := fun z a b' hab hEq => by
        rw [hD₀_core k]
        exact F.whole_avoid_dp k _ (swarmW04G_coreParam_mem_intLens (hr0 k) (hr4 k) (norm_le_one_of_closedD2 z)) a b' hab hEq
    }
  -- Verify `D₀_hits_in_subLens`:
  have hD₀_hits_sub : ∀ k (x : ClosedD2),
      ((∃ y : ClosedD2, y ≠ x ∧ (D₀ k).core x = (D₀ k).core y) ∨
       (D₀ k).core x ∈ (⋃ i, Set.range (A.F i).core) ∨
       (D₀ k).core x ∈ (⋃ i, Set.range (A.G i).core) ∨
       (∃ l : F.D.κ, l ≠ k ∧ (D₀ k).core x ∈ (F.W l).wCore '' parabLens2D)) →
      swarmW04GCoreParam (r_e k) x ∈ lensInnerMap (ε_lens k) '' Metric.ball (0 : Euc 2) (1 - ε_lens k ^ 2) := by
    intro k x hhit
    set p := swarmW04GCoreParam (r_e k) x
    have hp_int := swarmW04G_coreParam_mem_intLens (hr0 k) (hr4 k) (norm_le_one_of_closedD2 x)
    have hp_lens := parabLensInt2D_subset_parabLens2D hp_int
    by_contra hout
    obtain ⟨q, hq, hdist⟩ := lensInnerMap_compl_close_bdry (hε_lens_pos k) (hε_lens_lt k) hp_lens hout
    have hlt_δin : dist p q < δ_in' k := lt_of_le_of_lt hdist (hε_lens_15 k)
    have hp_th2 : p ∈ Metric.thickening (δ_in' k) parabLensBdry2D := Metric.mem_thickening_iff.mpr ⟨q, hq, hlt_δin⟩
    have hp_th4 : swarmW04LensLift p ∈ Metric.thickening (δ_in' k) parabLensBdry4D := by
      refine Metric.mem_thickening_iff.mpr ⟨swarmW04LensLift q, ⟨rfl, rfl, hq.1, hq.2⟩, ?_⟩
      have hdeq : dist (swarmW04LensLift p) (swarmW04LensLift q) = dist p q := by
        rw [dist_eq_norm, dist_eq_norm]
        have hsq : ‖swarmW04LensLift p - swarmW04LensLift q‖ ^ 2 = ‖p - q‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [swarmW04LensLift, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg (swarmW04LensLift p - swarmW04LensLift q), norm_nonneg (p - q)]
      rwa [hdeq]
    have hδ_le_top : δ_in' k ≤ (F.W k).r_top :=
      (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hδ_le_dp : δ_in' k ≤ δ_dp k :=
      (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hδ_le_ρ' : δ_in' k ≤ ρ'_top k := min_le_right _ _
    have hW_eq_tw : (D₀ k).core x = F.Φ_col k (topTwistDiffeo (F.W k).m (swarmW04LensLift p)) := by
      rw [hD₀_core k x]
      exact (F.W k).eq_topTwist_near_bdry (swarmW04LensLift p) (Metric.thickening_mono hδ_le_top _ hp_th4)
    have htw_mem : topTwistDiffeo (F.W k).m (swarmW04LensLift p) ∈
        Metric.thickening (min (r_env k) (F.ρ_cl k)) parabLensBdry4D :=
      htw_maps k ⟨_, Metric.thickening_mono hδ_le_ρ' _ hp_th4, rfl⟩
    rcases hhit with ⟨y, hyne, hEq⟩ | hFhit | hGhit | ⟨l, hlk, hWhit⟩
    · rw [hD₀_core k x, hD₀_core k y] at hEq
      have hpne : p ≠ swarmW04GCoreParam (r_e k) y := fun h => hyne (Subtype.ext (swarmW04G_injective_coreParam (hr0 k) (hr4 k) h.symm))
      exact hδ_dp k p (Metric.thickening_mono hδ_le_dp _ hp_th2) hp_lens _
        (parabLensInt2D_subset_parabLens2D (swarmW04G_coreParam_mem_intLens (hr0 k) (hr4 k) (norm_le_one_of_closedD2 y))) hpne hEq
    · have hobs : F.Φ_col k (topTwistDiffeo (F.W k).m (swarmW04LensLift p)) ∈ stage3WhitneyObstacle P A.F := by
        rw [← hW_eq_tw]; exact Or.inr hFhit
      have hsh := (F.clean_sheets k _ (Metric.thickening_mono (min_le_right _ _) _ htw_mem)).mp hobs
      have hsh0 := (swarmW04G_topTwistDiffeo_mem_sheets_iff (F.W k).m
        (htw_inv k _ (Metric.thickening_mono hδ_le_ρ' _ hp_th4))).mp hsh
      rcases hsh0 with ⟨q', hq'⟩ | ⟨q', hq'⟩
      · have h1 : q' 0 = p 0 := by simpa [parabSheetF, swarmW04LensLift] using congrArg (fun v : Euc4 => v 1) hq'
        have h2 : q' 0 ^ 2 - 1 = p 1 := by simpa [parabSheetF, swarmW04LensLift] using congrArg (fun v : Euc4 => v 2) hq'
        rw [h1] at h2; linarith [hp_int.2.1]
      · have h1 : q' 1 = p 0 := by simpa [parabSheetG, swarmW04LensLift] using congrArg (fun v : Euc4 => v 1) hq'
        have h2 : 1 - q' 1 ^ 2 = p 1 := by simpa [parabSheetG, swarmW04LensLift] using congrArg (fun v : Euc4 => v 2) hq'
        rw [h1] at h2; linarith [hp_int.2.2]
    · have hNk : (D₀ k).core x ∈ F.N k := by
        rw [hW_eq_tw]
        exact interior_subset (F.Φ_sub k ⟨_, Metric.thickening_mono ((min_le_right _ _).trans (F.ρ_cl_le k)) _ htw_mem, rfl⟩)
      exact Set.disjoint_left.mp (F.N_avoid k) hNk (Or.inr hGhit)
    · have hcol : (D₀ k).core x ∈ F.Φ_col k '' Metric.thickening (r_env k) parabLensBdry4D := by
        rw [hW_eq_tw]; exact ⟨_, Metric.thickening_mono (min_le_left _ _) _ htw_mem, rfl⟩
      exact Set.disjoint_left.mp (hr_env_disj k) hcol (Or.inr (mem_iUnion.mpr ⟨⟨l, hlk⟩, hWhit⟩))
  exact ⟨{
    CF := CF
    F := F
    F_avoid_foreign := hF_for
    ε_c := ε_c
    hε_c_pos := hε_c_pos
    hε_c_le := hε_c_le
    cornerChart := cornerChart
    corner_scaledEmbed_eq := hCor_scaled
    corner_imgBall_sub_N := hCor_N
    corner_obs_iff := hCor_obs
    corner_planeA_ball4 := hCor_pA
    corner_planeB_ball4 := hCor_pB
    corner_no_other_dp := hCor_nodp
    corner_disj_Z_fill := hCor_Z
    corner_disj_foreign_W := hCor_forW
    corner_whitneyQuarter_eq := hCor_qtr
    corner_strip_sub := hCor_strip
    δ_in := δ_in'
    hδ_in_pos := hδ_in'_pos
    ε_lens := ε_lens
    hε_lens_pos := hε_lens_pos
    hε_lens_lt := hε_lens_lt
    hε_lens_15 := hε_lens_15
    hε_c_sep_lens := hε_c_sep_lens
    col := col
    col_D_eq := rfl
    col_N_eq := fun _ => rfl
    col_Φ_eq := fun _ => rfl
    col_r_e_lt_corner := hr_e_lt_cor
    col_r_e_le_top := hr_top_le
    col_collarExt_eq_W := hce_eq_W
    col_sub_lens_coreParam := hSubLens_core
    col_disj_foreign_W := hCol_disj_forW
    col_tubNhd_disj_collar := hTub_disj_col
    col_strip_sub := hCol_strip
    R := R
    excision := excision
    b₀ := b₀
    b₀_map_eq := fun _ => rfl
    D₀ := D₀
    D₀_core_eq := hD₀_core
    D₀_range_sub_W := fun k => by rintro _ ⟨p, rfl⟩; exact ⟨_, hmem_W k _, rfl⟩
    D₀_inner_match := hD₀_inner_match
    D₀_band_inj := hD₀_band_inj
    D₀_band_own_clear := hD₀_band_own_clear
    D₀_band_foreign_clear := hD₀_band_foreign_clear
    D₀_band_disj_other_D₀ := hD₀_band_disj_other
    D₀_band_eq_collarExt := hBand_eq_collarExt
    corner_disj_own_subLens := hCor_ownSub
    col_disj_own_subLens := hCol_disj_ownSub
    D₀_band_disj_own_subLens := hD₀_band_disj_ownSub
    col_tw_inj := fun k z₁ hz₁ z₂ hz₂ hEq => by
      have h1 := Metric.thickening_mono (min_le_right _ _ : δ_in' k ≤ ρ'_top k) _ hz₁
      have h2 := Metric.thickening_mono (min_le_right _ _ : δ_in' k ≤ ρ'_top k) _ hz₂
      have hm1 := Metric.thickening_mono ((min_le_right _ _).trans (F.ρ_cl_le k)) _ (htw_maps k ⟨z₁, h1, rfl⟩)
      have hm2 := Metric.thickening_mono ((min_le_right _ _).trans (F.ρ_cl_le k)) _ (htw_maps k ⟨z₂, h2, rfl⟩)
      exact htw_inj k h1 h2 (F.Φ_inj k hm1 hm2 hEq)
    col_W_eq_topTwist := fun k z hz =>
      (F.W k).eq_topTwist_near_bdry z (Metric.thickening_mono
        ((min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) _ hz)
    col_r_e_lt_δin := hr_e_lt_δin
    hε_c_lt_δin := hε_c_δin
    D₀_GP0 := hD₀_GP0
    D₀_hits_in_subLens := hD₀_hits_sub }⟩

end PreStage3Bundle

#print axioms swarmW11_coreParam_zero
#print axioms swarmW11_connected_subset_coreParam_ball
#print axioms swarmW11_exists_lensInnerMap_margin
#print axioms swarmW11_lensInnerMap_disj_corner
#print axioms swarmW11_exists_wholeFamily_avoidForeignArcs
#print axioms swarmW11_exists_preStage3Bundle

end Poincare4DModern.Core
