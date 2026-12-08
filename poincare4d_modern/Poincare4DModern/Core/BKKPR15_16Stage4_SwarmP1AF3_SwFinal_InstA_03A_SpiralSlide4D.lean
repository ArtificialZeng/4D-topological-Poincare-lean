/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstA_02_CrossingBallsAndChordSlide4D

/-! # Group A Slice 03A: `S_partner`-Preserving Spiral Slide (`SwFinal_InstA_03A`) -/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private lemma swFinalInstA03A_spiralInv2D
    {r₀ r₁ α₀ θ₁ ε_sp : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ < r₁) (hε0 : 0 < ε_sp) :
    let K_seg : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
    ∃ (V_sp2 : Set (Euc 2)) (f_sp2 : Euc 2 → Euc4),
      IsOpen V_sp2 ∧
      (∀ u ∈ V_sp2, f_sp2 u ∈ Metric.thickening ε_sp K_seg ∧
        (f_sp2 u) 2 = 0 ∧ (f_sp2 u) 3 = 0 ∧
        sub24Seal10SpiralMap r₀ r₁ α₀ θ₁ (f_sp2 u) = euc2ProdToEuc4 (u, 0)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        ((r₀ + s * (r₁ - r₀)) • rotAngle2D (α₀ + s * (θ₁ - α₀)) torusBaseE0) ∈ V_sp2) := by
  intro K_seg
  let sOfU : Euc 2 → ℝ := fun u => (‖u‖ - r₀) / (r₁ - r₀)
  let refOfU : Euc 2 → Euc 2 := fun u => rotAngle2D (α₀ + sOfU u * (θ₁ - α₀)) torusBaseE0
  let detOfU : Euc 2 → ℝ := fun u => (refOfU u 0 * u 1 - refOfU u 1 * u 0) / ‖u‖
  let f_sp2 : Euc 2 → Euc4 := fun u => WithLp.toLp 2 ![sOfU u, Real.arcsin (detOfU u), 0, 0]
  let V_sp2 : Set (Euc 2) := {u : Euc 2 | r₀ / 2 < ‖u‖ ∧
    0 < refOfU u 0 * u 0 + refOfU u 1 * u 1 ∧ f_sp2 u ∈ Metric.thickening ε_sp K_seg}
  have hV_open : IsOpen V_sp2 := by
    have hs_cont : Continuous sOfU := (continuous_norm.sub continuous_const).div_const _
    have href_cont : Continuous refOfU := by
      have hEq : refOfU = fun u => (EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![Real.cos (α₀ + sOfU u * (θ₁ - α₀)), Real.sin (α₀ + sOfU u * (θ₁ - α₀))] := by
        funext u; ext k; fin_cases k <;> simp [refOfU, rotAngle2D, torusBaseE0]
      rw [hEq]
      have hα : Continuous (fun u => α₀ + sOfU u * (θ₁ - α₀)) := continuous_const.add (hs_cont.mul continuous_const)
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by
          fin_cases i
          · exact Real.continuous_cos.comp hα
          · exact Real.continuous_sin.comp hα)
    have href0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp href_cont
    have href1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp href_cont
    have hu0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hu1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    have hUpos : IsOpen {u : Euc 2 | r₀ / 2 < ‖u‖} := isOpen_lt continuous_const continuous_norm
    have hdot : IsOpen {u : Euc 2 | 0 < refOfU u 0 * u 0 + refOfU u 1 * u 1} :=
      isOpen_lt continuous_const ((href0.mul hu0).add (href1.mul hu1))
    have hf_contOn : ContinuousOn f_sp2 {u : Euc 2 | r₀ / 2 < ‖u‖} := by
      have hdet : ContinuousOn detOfU {u : Euc 2 | r₀ / 2 < ‖u‖} :=
        ((href0.mul hu1).sub (href1.mul hu0)).continuousOn.div continuous_norm.continuousOn
          fun u hu => ne_of_gt (lt_trans (half_pos hr0) hu)
      exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp_continuousOn <|
        continuousOn_pi.mpr fun i => by
          fin_cases i
          · exact hs_cont.continuousOn
          · exact Real.continuous_arcsin.comp_continuousOn hdet
          · exact continuousOn_const
          · exact continuousOn_const
    have hEqV : V_sp2 = ({u : Euc 2 | r₀ / 2 < ‖u‖} ∩ f_sp2 ⁻¹' Metric.thickening ε_sp K_seg) ∩
        {u : Euc 2 | 0 < refOfU u 0 * u 0 + refOfU u 1 * u 1} := by ext u; simp [V_sp2]; tauto
    rw [hEqV]; exact (hf_contOn.isOpen_inter_preimage hUpos Metric.isOpen_thickening).inter hdot
  refine ⟨V_sp2, f_sp2, hV_open, fun u hu => ⟨hu.2.2, rfl, rfl, ?_⟩, fun s hs => ?_⟩
  · have hru : 0 < ‖u‖ := lt_trans (half_pos hr0) hu.1
    have hr_eq : r₀ + sOfU u * (r₁ - r₀) = ‖u‖ := by
      dsimp only [sOfU]; rw [div_mul_cancel₀ _ (sub_pos.mpr hr1).ne', add_sub_cancel]
    let a0 := refOfU u 0; let a1 := refOfU u 1
    have ha_sq : a0 ^ 2 + a1 ^ 2 = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq (refOfU u)
      rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1
      have hn : ‖refOfU u‖ = 1 := by dsimp only [refOfU]; rw [norm_rotAngle2D, norm_torusBaseE0]
      rw [hn, one_pow] at h1; exact h1.symm
    have hu_sq : (u 0) ^ 2 + (u 1) ^ 2 = ‖u‖ ^ 2 := by
      have h1 := EuclideanSpace.norm_sq_eq u
      rw [Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h1; exact h1.symm
    let c_val := (a0 * u 0 + a1 * u 1) / ‖u‖; let s_val := (a0 * u 1 - a1 * u 0) / ‖u‖
    have hcs_sq : c_val ^ 2 + s_val ^ 2 = 1 := by
      dsimp only [c_val, s_val]
      have hnum : (a0 * u 0 + a1 * u 1) ^ 2 + (a0 * u 1 - a1 * u 0) ^ 2 = (a0 ^ 2 + a1 ^ 2) * ((u 0) ^ 2 + (u 1) ^ 2) := by ring
      rw [div_pow, div_pow, ← add_div, hnum, ha_sq, one_mul, hu_sq, div_self (pow_ne_zero 2 hru.ne')]
    have hc_pos : 0 < c_val := div_pos hu.2.1 hru
    have hs_bd : -1 ≤ s_val ∧ s_val ≤ 1 := abs_le.mp (by nlinarith [sq_abs s_val, abs_nonneg s_val, sq_nonneg c_val])
    have hsin_eq := Real.sin_arcsin hs_bd.1 hs_bd.2
    have hcos_eq : Real.cos (Real.arcsin s_val) = c_val := by
      rw [Real.cos_arcsin, show 1 - s_val ^ 2 = c_val ^ 2 by linarith, Real.sqrt_sq hc_pos.le]
    unfold sub24Seal10SpiralMap; congr 1; apply Prod.ext
    · change (r₀ + sOfU u * (r₁ - r₀)) • rotAngle2D (α₀ + sOfU u * (θ₁ - α₀) + Real.arcsin s_val) torusBaseE0 = u
      rw [hr_eq]
      have hrot : rotAngle2D (α₀ + sOfU u * (θ₁ - α₀) + Real.arcsin s_val) torusBaseE0 =
          rotAngle2D (Real.arcsin s_val) (refOfU u) := by
        ext k; fin_cases k <;> simp [refOfU, rotAngle2D, torusBaseE0, Real.cos_add, Real.sin_add] <;> ring
      rw [hrot]; ext k; fin_cases k
      · change ‖u‖ * (Real.cos (Real.arcsin s_val) * a0 - Real.sin (Real.arcsin s_val) * a1) = u 0
        rw [hcos_eq, hsin_eq]
        dsimp only [c_val, s_val]; field_simp [hru.ne']; linear_combination u 0 * ha_sq
      · change ‖u‖ * (Real.sin (Real.arcsin s_val) * a0 + Real.cos (Real.arcsin s_val) * a1) = u 1
        rw [hcos_eq, hsin_eq]
        dsimp only [c_val, s_val]; field_simp [hru.ne']; linear_combination u 1 * ha_sq
    · ext k; fin_cases k <;> rfl
  · let spUs : Euc 2 := (r₀ + s * (r₁ - r₀)) • rotAngle2D (α₀ + s * (θ₁ - α₀)) torusBaseE0
    have hsn : ‖spUs‖ = r₀ + s * (r₁ - r₀) := by
      dsimp only [spUs]; rw [norm_smul, Real.norm_of_nonneg (by nlinarith [hr0, hr1, hs.1]),
        norm_rotAngle2D, norm_torusBaseE0, mul_one]
    have hso : sOfU spUs = s := by
      dsimp only [sOfU]; rw [hsn, add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_pos.mpr hr1).ne']
    have href_eq : refOfU spUs = rotAngle2D (α₀ + s * (θ₁ - α₀)) torusBaseE0 := by dsimp only [refOfU]; rw [hso]
    have hdot_eq : refOfU spUs 0 * spUs 0 + refOfU spUs 1 * spUs 1 = ‖spUs‖ := by
      rw [href_eq]
      have hsq := EuclideanSpace.norm_sq_eq (rotAngle2D (α₀ + s * (θ₁ - α₀)) torusBaseE0)
      rw [Fin.sum_univ_two, norm_rotAngle2D, norm_torusBaseE0, one_pow,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at hsq
      dsimp only [spUs]; rw [hsn]; simp only [PiLp.smul_apply, smul_eq_mul]
      linear_combination -(r₀ + s * (r₁ - r₀)) * hsq
    have hdet0 : detOfU spUs = 0 := by
      dsimp only [detOfU]; rw [href_eq]; dsimp only [spUs]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    have hf_eq : f_sp2 spUs = WithLp.toLp 2 ![s, 0, 0, 0] := by dsimp only [f_sp2]; rw [hso, hdet0, Real.arcsin_zero]
    exact ⟨by rw [hsn]; nlinarith [hr0, hr1, hs.1], by rw [hdot_eq, hsn]; nlinarith [hr0, hr1, hs.1],
      by rw [hf_eq]; exact Metric.self_subset_thickening hε0 _ ⟨hs, rfl, rfl, rfl⟩⟩

private lemma swFinalInstA03A_spiralMap_snd (r₀ r₁ α₀ θ₁ : ℝ) (z : Euc4) :
    euc4SndCLM (sub24Seal10SpiralMap r₀ r₁ α₀ θ₁ z) = euc4SndCLM z := by
  unfold sub24Seal10SpiralMap
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (_, euc4SndCLM z))).2 = euc4SndCLM z
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma swFinalInstA03A_spiralMap_eval (r₀ r₁ α₀ θ₁ s : ℝ) (w : Euc 2) :
    sub24Seal10SpiralMap r₀ r₁ α₀ θ₁ (WithLp.toLp 2 ![s, 0, w 0, w 1]) =
      euc2ProdToEuc4 ((r₀ + s * (r₁ - r₀)) • rotAngle2D (α₀ + s * (θ₁ - α₀)) torusBaseE0, w) := by
  unfold sub24Seal10SpiralMap; congr 1; apply Prod.ext
  · change (r₀ + s * (r₁ - r₀)) • rotAngle2D (α₀ + s * (θ₁ - α₀) + 0) torusBaseE0 = _
    rw [add_zero]
  · ext i; fin_cases i <;> rfl

private lemma swFinalInstA03A_handleToEuc4_of_snd_zero (w : Euc4)
    (h1 : ‖euc4FstCLM w‖ ≤ 1) (h2 : euc4SndCLM w = 0) :
    handleToEuc4 (⟨euc4FstCLM w, mem_closedBall_zero_iff.mpr h1⟩, ⟨0, mem_closedBall_self zero_le_one⟩) = w := by
  calc handleToEuc4 (⟨euc4FstCLM w, mem_closedBall_zero_iff.mpr h1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
      = euc2ProdToEuc4 (euc4FstCLM w, 0) := rfl
    _ = euc2ProdToEuc4 (euc4FstCLM w, euc4SndCLM w) := by rw [h2]
    _ = w := euc2ProdToEuc4_euc4ToEuc2Prod w

section SpiralSlide

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}

/-- Per-crossing `S_partner`-preserving spiral slide via `SwFinal_GroupA3`. -/
theorem swFinalInstA_spiralSlide_preserves_Spartner
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    {r_dock α_ring t_p : ℝ} (hrd_gt : G.r_col y < r_dock) (hrd_lt1 : r_dock < 1)
    (a_y : Sel.P y → ℝ) (hay0 : ∀ q, 0 < a_y q)
    (hay_in : ∀ q : Sel.P y, ‖q.1.1‖ + 2 * a_y q < G.r_col y)
    (V_room : Set M) (hV_open : IsOpen V_room)
    (hK_in_V : ((G.C y).disc.extMap ∘ sub24Seal10SpiralMap (G.r_col y) r_dock α_ring t_p) ''
      {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0} ⊆ V_room) :
    let S_partner : Set M := (G.C y).disc.core '' {v : ClosedD2 | ∀ q : Sel.P y, a_y q / 2 ≤ ‖v.1 - q.1.1‖}
    ∃ (B_sp : Set M) (Φ_sp : SmoothDiffeo4D M) (δ_sp_out : ℝ),
      IsCompact B_sp ∧ B_sp ⊆ V_room ∧ B_sp ⊆ Set.range (G.C y).disc.framing ∧
      (∀ x : M, x ∉ B_sp → Φ_sp x = x) ∧ MapsTo Φ_sp B_sp B_sp ∧
      (∀ x : M, Φ_sp x ∈ S_partner ↔ x ∈ S_partner) ∧
      0 < δ_sp_out ∧
      (∀ w : Euc 2, ‖w‖ ≤ δ_sp_out →
        Φ_sp ((G.C y).disc.extMap (euc2ProdToEuc4 (G.r_col y • rotAngle2D α_ring torusBaseE0, w))) =
          (G.C y).disc.extMap (euc2ProdToEuc4 (r_dock • rotAngle2D t_p torusBaseE0, w))) := by
  classical
  intro S_partner
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hrcol_pos : 0 < G.r_col y := by linarith [(G.hr_col y).1]
  let spMap : Euc4 → Euc4 := sub24Seal10SpiralMap (G.r_col y) r_dock α_ring t_p
  let Φ_sp_chart : Euc4 → M := (G.C y).disc.extMap ∘ spMap
  have hΦsp_cont : Continuous Φ_sp_chart :=
    (G.C y).disc.contMDiff_extMap.continuous.comp (swFinalInstA_spiralMap_cont _ _ _ _)
  let K_seg : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ z 1 = 0 ∧ z 2 = 0 ∧ z 3 = 0}
  have hKseg_eq : K_seg = (fun s : ℝ => WithLp.toLp 2 ![s, 0, 0, 0]) '' Set.Icc (0 : ℝ) 1 := by
    ext z; constructor
    · rintro ⟨h0, h1, h2, h3⟩; refine ⟨z 0, h0, ?_⟩; ext i; fin_cases i <;> simp [h1, h2, h3]
    · rintro ⟨s, hs, rfl⟩; exact ⟨hs, rfl, rfl, rfl⟩
  have haxis_cont : Continuous (fun s : ℝ => (WithLp.toLp 2 ![s, 0, 0, 0] : Euc4)) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
      (continuous_pi fun i => by
        fin_cases i
        · exact continuous_id
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const)
  have hKseg_cpt : IsCompact K_seg := by rw [hKseg_eq]; exact isCompact_Icc.image haxis_cont
  let spU (s : ℝ) : Euc 2 := (G.r_col y + s * (r_dock - G.r_col y)) • rotAngle2D (α_ring + s * (t_p - α_ring)) torusBaseE0
  have hsp_norm (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : ‖spU s‖ = G.r_col y + s * (r_dock - G.r_col y) := by
    dsimp only [spU]
    rw [norm_smul, Real.norm_of_nonneg (by nlinarith [hrcol_pos, hrd_gt, hs.1]), norm_rotAngle2D, norm_torusBaseE0, mul_one]
  have hsp_bounds (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : G.r_col y ≤ ‖spU s‖ ∧ ‖spU s‖ ≤ r_dock := by
    rw [hsp_norm s hs]; constructor <;> nlinarith [hrd_gt, hs.1, hs.2]
  let spPt (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : ClosedD2 :=
    ⟨spU s, mem_closedBall_zero_iff.mpr ((hsp_bounds s hs).2.trans hrd_lt1.le)⟩
  have hΦ_axis (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      Φ_sp_chart (WithLp.toLp 2 ![s, 0, 0, 0]) = (G.C y).disc.core (spPt s hs) := by
    dsimp only [Φ_sp_chart, spMap, Function.comp_def, sub24Seal10SpiralMap]
    have harg : euc2ProdToEuc4
        ((G.r_col y + (WithLp.toLp 2 ![s, 0, 0, 0] : Euc4) 0 * (r_dock - G.r_col y)) •
          rotAngle2D (α_ring + (WithLp.toLp 2 ![s, 0, 0, 0] : Euc4) 0 * (t_p - α_ring) +
            (WithLp.toLp 2 ![s, 0, 0, 0] : Euc4) 1) torusBaseE0,
          euc4SndCLM (WithLp.toLp 2 ![s, 0, 0, 0])) =
        handleToEuc4 (spPt s hs, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      unfold handleToEuc4; congr 1; apply Prod.ext
      · change (G.r_col y + s * (r_dock - G.r_col y)) • rotAngle2D (α_ring + s * (t_p - α_ring) + 0) torusBaseE0 = spU s
        rw [add_zero]
      · ext i; fin_cases i <;> rfl
    rw [harg]; exact (G.C y).disc.extMap_eq (spPt s hs, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hsp_notP (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : spPt s hs ∉ Sel.P y := fun hmem =>
    not_lt_of_ge (hsp_bounds s hs).1 (Sel.P_lt_rcol y (spPt s hs) hmem)
  let δ_sp : ℝ := min (G.r_col y / (2 * (r_dock - G.r_col y))) ((1 - r_dock) / (2 * (r_dock - G.r_col y)))
  have hδsp0 : 0 < δ_sp := lt_min (div_pos hrcol_pos (by linarith)) (div_pos (by linarith) (by linarith))
  have hdiff_ne : r_dock - G.r_col y ≠ 0 := (sub_pos.mpr hrd_gt).ne'
  have hsp_reg := sub24Seal10_spiralMap_regular (r₀ := G.r_col y) (r₁ := r_dock) (α₀ := α_ring) (θ₁ := t_p) (δ_s := δ_sp)
    hrcol_pos hrd_gt hrd_lt1 hδsp0
    (by have h : δ_sp * (r_dock - G.r_col y) ≤ G.r_col y / (2 * (r_dock - G.r_col y)) * (r_dock - G.r_col y) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_pos.mpr hrd_gt).le
        have hs : G.r_col y / (2 * (r_dock - G.r_col y)) * (r_dock - G.r_col y) = G.r_col y / 2 := by field_simp [hdiff_ne]
        linarith)
    (by have h : δ_sp * (r_dock - G.r_col y) ≤ (1 - r_dock) / (2 * (r_dock - G.r_col y)) * (r_dock - G.r_col y) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_pos.mpr hrd_gt).le
        have hs : (1 - r_dock) / (2 * (r_dock - G.r_col y)) * (r_dock - G.r_col y) = (1 - r_dock) / 2 := by field_simp [hdiff_ne]
        linarith)
  obtain ⟨U_bij, hUbij_open, hUbij_sub, hUbij⟩ := (G.C y).exists_open_bij_nhds
  let U_disc4 : Set Euc4 := {w : Euc4 | ‖euc4FstCLM w‖ < 1 ∧ ‖euc4SndCLM w‖ < 1}
  have hUdisc4_open : IsOpen U_disc4 :=
    (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hUdisc4_sub_fr : ∀ w ∈ U_disc4, (G.C y).disc.extMap w ∈ Set.range (G.C y).disc.framing := fun w hw => by
    let q : StandardHandle :=
      (⟨euc4FstCLM w, mem_closedBall_zero_iff.mpr hw.1.le⟩, ⟨euc4SndCLM w, mem_closedBall_zero_iff.mpr hw.2.le⟩)
    refine ⟨q, ?_⟩; rw [← (G.C y).disc.extMap_eq]; exact congrArg _ (euc2ProdToEuc4_euc4ToEuc2Prod w)
  let U_clearP : Set Euc4 := ⋂ q : Sel.P y, {w : Euc4 | a_y q / 2 < ‖euc4FstCLM w - q.1.1‖}
  have hUclearP_open : IsOpen U_clearP := isOpen_iInter_of_finite fun q =>
    isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm
  let U_sp_dom : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Ioo (-δ_sp) (1 + δ_sp) ∧ |z 1| < 1 ∧ ‖euc4SndCLM z‖ < 1}
  let U_pre : Set Euc4 := U_sp_dom ∩ (spMap ⁻¹' (U_bij ∩ U_disc4 ∩ U_clearP)) ∩ (Φ_sp_chart ⁻¹' V_room)
  have hU_open : IsOpen U_pre :=
    (hsp_reg.1.inter (((hUbij_open.inter hUdisc4_open).inter hUclearP_open).preimage hsp_reg.2.1.continuous)).inter
      (hV_open.preimage hΦsp_cont)
  have hK_sub_U : K_seg ⊆ U_pre := fun z hz => by
    rw [hKseg_eq] at hz; rcases hz with ⟨s, hs, rfl⟩
    let p0 : Euc4 := WithLp.toLp 2 ![s, 0, 0, 0]
    have hsp_e : spMap p0 = handleToEuc4 (spPt s hs, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      have h0 := swFinalInstA03A_spiralMap_eval (G.r_col y) r_dock α_ring t_p s 0
      exact h0
    have hp0_dom : p0 ∈ U_sp_dom := by
      refine ⟨⟨by change -δ_sp < s; linarith [hs.1], by change s < 1 + δ_sp; linarith [hs.2]⟩,
        by change |(0 : ℝ)| < 1; rw [abs_zero]; exact zero_lt_one,
        by have h0 : euc4SndCLM p0 = 0 := by ext i; fin_cases i <;> rfl
           rw [h0, norm_zero]; exact zero_lt_one⟩
    have hp0_bij : spMap p0 ∈ U_bij := by
      rw [hsp_e]; exact hUbij_sub ⟨(spPt s hs, ⟨0, mem_closedBall_self zero_le_one⟩), trivial, rfl⟩
    have hp0_disc4 : spMap p0 ∈ U_disc4 := by
      rw [hsp_e]; refine ⟨?_, ?_⟩
      · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (spU s, 0))).1‖ < 1
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact (hsp_bounds s hs).2.trans_lt hrd_lt1
      · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (spU s, 0))).2‖ < 1
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; exact zero_lt_one
    have hp0_clearP : spMap p0 ∈ U_clearP := by
      rw [hsp_e]; refine Set.mem_iInter.mpr fun q => ?_
      change a_y q / 2 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (spU s, 0))).1 - q.1.1‖
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have htri := norm_add_le (spU s - q.1.1) q.1.1; rw [sub_add_cancel] at htri
      linarith [hay_in q, hay0 q, (hsp_bounds s hs).1]
    have hp0_V : Φ_sp_chart p0 ∈ V_room := hK_in_V ⟨p0, ⟨hs, rfl, rfl, rfl⟩, rfl⟩
    exact ⟨⟨hp0_dom, ⟨⟨hp0_bij, hp0_disc4⟩, hp0_clearP⟩⟩, hp0_V⟩
  have hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sp_chart U_pre :=
    ((G.C y).disc.contMDiff_extMap.contMDiffOn (s := Set.univ)).comp
      hsp_reg.2.1.contMDiff.contMDiffOn (fun _ _ => Set.mem_univ _)
  have hΦ_bij : ∀ z ∈ U_pre, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sp_chart z) ∘ Φ_sp_chart) z) := fun z hz => by
    let c := chartAt Euc4 (Φ_sp_chart z)
    have hD1 : DifferentiableAt ℝ (c ∘ (G.C y).disc.extMap) (spMap z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (spMap z)
          ((G.C y).disc.contMDiff_extMap.contMDiffAt))).differentiableAt (by simp)
    have hD2 : DifferentiableAt ℝ spMap z := (hsp_reg.2.1.differentiable (by simp)) z
    change Function.Bijective (fderiv ℝ ((c ∘ (G.C y).disc.extMap) ∘ spMap) z)
    rw [fderiv_comp z hD1 hD2]; exact (hUbij (spMap z) hz.1.2.1.1).comp (hsp_reg.2.2.2.1 z hz.1.1)
  have hInjK : Set.InjOn Φ_sp_chart K_seg := by
    intro z₁ hz₁ z₂ hz₂ hEq
    rw [hKseg_eq] at hz₁ hz₂; rcases hz₁ with ⟨s₁, hs₁, rfl⟩; rcases hz₂ with ⟨s₂, hs₂, rfl⟩
    rw [hΦ_axis s₁ hs₁, hΦ_axis s₂ hs₂] at hEq
    have hu_eq : spPt s₁ hs₁ = spPt s₂ hs₂ := by
      by_contra hne; exact not_lt_of_ge (hsp_bounds s₁ hs₁).1 (G.hit_lt_rcol_self y _ _ hne hEq).1
    have hnorm := congrArg (fun u : ClosedD2 => ‖u.1‖) hu_eq
    rw [hsp_norm s₁ hs₁, hsp_norm s₂ hs₂] at hnorm
    have hs_eq : s₁ = s₂ := by nlinarith [hrd_gt]
    rw [hs_eq]
  obtain ⟨ε_sp, hεsp0, hεsp_sub, hεsp_inj⟩ :=
    r2b_injOn_open_nhds_of_compact hU_open hKseg_cpt hK_sub_U hΦ_cd hΦ_bij hInjK
  obtain ⟨V_sp2, f_sp2, hVsp2_open, hfsp2_ok, hfsp2_arc⟩ :=
    swFinalInstA03A_spiralInv2D (α₀ := α_ring) (θ₁ := t_p) hrcol_pos hrd_gt hεsp0
  let far_sp : Set ClosedD2 := {v : ClosedD2 | (∀ q : Sel.P y, a_y q / 2 ≤ ‖v.1 - q.1.1‖) ∧ v.1 ∉ V_sp2}
  have hfar_cl : IsClosed ((G.C y).disc.core '' far_sp) := by
    have h1 : IsClosed {v : ClosedD2 | ∀ q : Sel.P y, a_y q / 2 ≤ ‖v.1 - q.1.1‖} := by
      rw [show {v : ClosedD2 | ∀ q : Sel.P y, a_y q / 2 ≤ ‖v.1 - q.1.1‖} =
        ⋂ q : Sel.P y, {v : ClosedD2 | a_y q / 2 ≤ ‖v.1 - q.1.1‖} by ext v; simp]
      exact isClosed_iInter fun q => isClosed_le continuous_const ((continuous_subtype_val.sub continuous_const).norm)
    exact ((h1.inter (hVsp2_open.preimage continuous_subtype_val).isClosed_compl).isCompact.image
      (G.C y).disc.core.continuous).isClosed
  have hK_disj_far : K_seg ⊆ Metric.thickening ε_sp K_seg ∩ (Φ_sp_chart ⁻¹' ((G.C y).disc.core '' far_sp)ᶜ) := by
    intro z hz; refine ⟨Metric.self_subset_thickening hεsp0 _ hz, ?_⟩
    rw [hKseg_eq] at hz; rcases hz with ⟨s, hs, rfl⟩; rintro ⟨v, ⟨hvP, hvNot⟩, hvEq⟩
    rw [hΦ_axis s hs] at hvEq
    have hv_notP : v ∉ Sel.P y := fun hmem => by
      have h := hvP ⟨v, hmem⟩; rw [sub_self, norm_zero] at h; linarith [hay0 ⟨v, hmem⟩]
    have hveq : v = spPt s hs := by
      by_contra hne; exact Sel.self_inj_off_P y v (spPt s hs) hv_notP (hsp_notP s hs) hne hvEq
    exact hvNot (hveq ▸ hfsp2_arc s hs)
  obtain ⟨ε_sp2, hεsp2_pos, hεsp2_sub⟩ := hKseg_cpt.exists_thickening_subset_open
    (Metric.isOpen_thickening.inter (hfar_cl.isOpen_compl.preimage hΦsp_cont)) hK_disj_far
  let r_box : ℝ := min (min (ε_sp2 / 8) (ε_sp / 8)) (1 / 4)
  have hr0 : 0 < r_box := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
  have hr_le : r_box ≤ ε_sp2 / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hBox_sub2 := swFinalInstA_box_sub_thickening (ε := ε_sp2) zero_lt_one hr0 (by linarith)
  have hBox_sub : {z : Euc4 | z 0 ∈ Set.Icc (0 - r_box - r_box) (1 + r_box + r_box) ∧
      z 1 ∈ Set.Icc (-r_box) r_box ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_box} ⊆ Metric.thickening ε_sp K_seg :=
    fun z hz => (hεsp2_sub (hBox_sub2 hz)).1
  obtain ⟨Φ_sp, hΦ_out, hΦ_maps, hΦ_act, _, hΦ_Score⟩ :=
    swFinalGroupA3_guidedTube_slide_preserves_w0 Metric.isOpen_thickening
      (hΦ_cd.mono hεsp_sub) (fun z hz => hΦ_bij z (hεsp_sub hz)) hεsp_inj
      zero_lt_one hr0 hr0 hr0 (half_pos hr0) (half_lt_self hr0) hBox_sub
  let K_box : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Icc (0 - r_box - r_box) (1 + r_box + r_box) ∧
    z 1 ∈ Set.Icc (-r_box) r_box ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ r_box}
  let boxOpen : Set Euc4 := {z : Euc4 | z 0 ∈ Set.Ioo (0 - r_box - r_box) (1 + r_box + r_box) ∧
    z 1 ∈ Set.Ioo (-r_box) r_box ∧ ‖(euc4ToEuc2Prod z).2‖ < r_box}
  have hbo_sub : boxOpen ⊆ K_box := fun _ hz => ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2.1, hz.2.2.le⟩
  have hB_cpt : IsCompact (Φ_sp_chart '' K_box) := (swFinalInstA_isCompact_box _ _ _ _).image hΦsp_cont
  have hB_V : Φ_sp_chart '' K_box ⊆ V_room := by rintro _ ⟨z, hz, rfl⟩; exact (hεsp_sub (hBox_sub hz)).2
  have hB_fr : Φ_sp_chart '' K_box ⊆ Set.range (G.C y).disc.framing := by
    rintro _ ⟨z, hz, rfl⟩; exact hUdisc4_sub_fr _ (hεsp_sub (hBox_sub hz)).1.2.1.2
  have hΦ_fix : ∀ x : M, x ∉ Φ_sp_chart '' K_box → Φ_sp x = x :=
    fun x hx => hΦ_out x fun hm => hx (Set.image_mono hbo_sub hm)
  have hΦ_map : MapsTo Φ_sp (Φ_sp_chart '' K_box) (Φ_sp_chart '' K_box) := fun x hx => by
    by_cases hbo : x ∈ Φ_sp_chart '' boxOpen
    · exact Set.image_mono hbo_sub (hΦ_maps hbo)
    · rw [hΦ_out x hbo]; exact hx
  have hΦ_pres : ∀ x : M, Φ_sp x ∈ S_partner ↔ x ∈ S_partner := by
    refine hΦ_Score S_partner fun z hzK => ?_
    have hzU := hεsp_sub (hBox_sub hzK)
    constructor
    · rintro ⟨v, hvP, hvEq⟩
      have hnotFar : Φ_sp_chart z ∉ (G.C y).disc.core '' far_sp := (hεsp2_sub (hBox_sub2 hzK)).2
      have hvV : v.1 ∈ V_sp2 := by by_contra hnot; exact hnotFar ⟨v, ⟨hvP, hnot⟩, hvEq⟩
      have hfvEq : Φ_sp_chart (f_sp2 v.1) = Φ_sp_chart z := by
        dsimp only [Φ_sp_chart, spMap, Function.comp_def]; rw [(hfsp2_ok v.1 hvV).2.2.2]
        change (G.C y).disc.extMap (handleToEuc4 (v, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
        rw [(G.C y).disc.extMap_eq]; exact hvEq
      have hzeq : f_sp2 v.1 = z := hεsp_inj (hfsp2_ok v.1 hvV).1 (hBox_sub hzK) hfvEq
      rw [← hzeq]; exact ⟨(hfsp2_ok v.1 hvV).2.1, (hfsp2_ok v.1 hvV).2.2.1⟩
    · rintro ⟨h2, h3⟩
      have hsnd0 : euc4SndCLM (spMap z) = 0 := by
        rw [swFinalInstA03A_spiralMap_snd]
        ext k
        fin_cases k
        · exact h2
        · exact h3
      let u_z : ClosedD2 := ⟨euc4FstCLM (spMap z), mem_closedBall_zero_iff.mpr hzU.1.2.1.2.1.le⟩
      have hu_clear : ∀ q : Sel.P y, a_y q / 2 ≤ ‖u_z.1 - q.1.1‖ := fun q =>
        (Set.mem_iInter.mp hzU.1.2.2 q).le
      refine ⟨u_z, hu_clear, ?_⟩
      change (G.C y).disc.framing (u_z, ⟨0, mem_closedBall_self zero_le_one⟩) = _
      rw [← (G.C y).disc.extMap_eq]
      exact congrArg (G.C y).disc.extMap
        (swFinalInstA03A_handleToEuc4_of_snd_zero (spMap z) hzU.1.2.1.2.1.le hsnd0)
  have hΦ_slide : ∀ w : Euc 2, ‖w‖ ≤ r_box / 2 →
      Φ_sp ((G.C y).disc.extMap (euc2ProdToEuc4 (G.r_col y • rotAngle2D α_ring torusBaseE0, w))) =
        (G.C y).disc.extMap (euc2ProdToEuc4 (r_dock • rotAngle2D t_p torusBaseE0, w)) := by
    intro w hw
    have hsp_ev0 : Φ_sp_chart (WithLp.toLp 2 ![0, 0, w 0, w 1]) =
        (G.C y).disc.extMap (euc2ProdToEuc4 (G.r_col y • rotAngle2D α_ring torusBaseE0, w)) := by
      change (G.C y).disc.extMap (spMap (WithLp.toLp 2 ![0, 0, w 0, w 1])) = _
      dsimp only [spMap]
      rw [swFinalInstA03A_spiralMap_eval, zero_mul, add_zero, zero_mul, add_zero]
    have hsp_ev1 : Φ_sp_chart (WithLp.toLp 2 ![1, 0, w 0, w 1]) =
        (G.C y).disc.extMap (euc2ProdToEuc4 (r_dock • rotAngle2D t_p torusBaseE0, w)) := by
      change (G.C y).disc.extMap (spMap (WithLp.toLp 2 ![1, 0, w 0, w 1])) = _
      dsimp only [spMap]
      rw [swFinalInstA03A_spiralMap_eval,
        show G.r_col y + 1 * (r_dock - G.r_col y) = r_dock by ring,
        show α_ring + 1 * (t_p - α_ring) = t_p by ring]
    have h2 := hΦ_act 0 0 w (by rw [abs_zero]; linarith) (by rw [abs_zero]; linarith) hw
    rw [add_zero, add_zero, hsp_ev0, hsp_ev1] at h2; exact h2
  exact ⟨Φ_sp_chart '' K_box, Φ_sp, r_box / 2, hB_cpt, hB_V, hB_fr, hΦ_fix, hΦ_map, hΦ_pres, half_pos hr0, hΦ_slide⟩

end SpiralSlide

#print axioms Poincare4DModern.Core.swFinalInstA_spiralSlide_preserves_Spartner

end Poincare4DModern.Core
