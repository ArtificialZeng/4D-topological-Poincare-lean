import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_Close2_02_SmoothCollarAndCorner4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_Close2_03A_PolarSheetFrames4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Close-2 Part 03B: Rectangular Sheet Pullbacks, Per-Strip Polar Normal Patches & Polar Reframed Discs

Given a smooth collar/corner family `fam : Close2CollarCornerFamily A`, constructs:
1. **Exact rectangular sheet pullbacks** for `close2OuterCollarBox ∩ close2SheetF` and
   `close2OuterCollarBox ∩ close2SheetG` in `(s, t)` strip coordinates, plus centered
   `close2_exists_local_normal_patch_reframe_centered`.
2. **Per-strip polar normal patch** `Close2StripPatch fam i k side` lifting `close2PolarFrame (!side)`
   on an enlarged compact convex strip rectangle `C_disc` containing the collar preimage `K_disc`
   strictly in its interior, with smooth global support `K_supp ⊆ V_disc` inside the pairwise-disjoint
   strip rectangles on disc `i`.
3. **Global polar reframing `A_polar := A.reframeFramings Ψ_polar ...`** keeping every disc core
   and dual sphere `A.G` identically unchanged, while matching `(fam.item k).collarExt ∘ close2PolarFrame (!side)`
   on every collar strip `C_disc` with exact injectivity and exact collar-preimage characterization!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Surjectivity, Rectangular Sheet Pullbacks & Centered Patch Reframing -/

section SheetRectangles

lemma surjective_close2RadU : Function.Surjective close2RadU := by
  intro w
  by_cases hw : w = 0
  · subst hw; exact ⟨0, by simp [close2RadU]⟩
  · have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let g : ℝ → ℝ := fun r => close2RadUFactor (r ^ 2) * r
    have hg_cont : Continuous g :=
      (contDiff_close2RadUFactor.continuous.comp (continuous_pow 2)).mul continuous_id
    have hg0 : g 0 = 0 := by simp [g]
    have hg_hi : ‖w‖ ≤ g (8 * ‖w‖) := by
      have hf := (close2RadUFactor_pos_le ((8 * ‖w‖) ^ 2)).1
      dsimp only [g]
      nlinarith only [hf, hnw_pos]
    have hmem : ‖w‖ ∈ Set.Icc (g 0) (g (8 * ‖w‖)) := ⟨by linarith only [hg0, hnw_pos], hg_hi⟩
    obtain ⟨r, hr_Icc, hgr⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ 8 * ‖w‖)
      hg_cont.continuousOn hmem
    let u : Euc 2 := (r / ‖w‖) • w
    have hnu : ‖u‖ = r := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr_Icc.1 hnw_pos.le),
        div_mul_cancel₀ _ hnw_pos.ne']
    refine ⟨u, ?_⟩
    unfold close2RadU
    rw [hnu]
    dsimp only [u]
    rw [smul_smul, ← mul_div_assoc, show close2RadUFactor (r ^ 2) * r = ‖w‖ from hgr,
      div_self hnw_pos.ne', one_smul]

lemma surjective_close2StraightenW2_Icc {x₀ y₁ w₂ : ℝ}
    (hlo : close2FenceL y₁ ≤ w₂) (hhi : w₂ ≤ 4) :
    ∃ y₂ ∈ Set.Icc (close2FenceL y₁) 4, close2StraightenW2 close2EtaH x₀ y₁ y₂ = w₂ := by
  have hden_pos : 0 < 4 - close2FenceL y₁ := by linarith [(close2FenceL_bounds y₁).2]
  let h : ℝ → ℝ := fun y₂ => close2StraightenW2 close2EtaH x₀ y₁ y₂
  have hh_cont : Continuous h := (contDiff_close2StraightenW2Gen_prod close2ShiftN close2EtaH_pos).continuous.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hh_lo : h (close2FenceL y₁) = close2FenceL y₁ := by
    unfold h close2StraightenW2 close2StraightenW2Gen
    rw [sub_self, zero_div, close2ShiftIter_eq_self_of_nonpos _ _ le_rfl, mul_zero, add_zero]
  have hh_hi : h 4 = 4 := by
    unfold h close2StraightenW2 close2StraightenW2Gen
    rw [div_self hden_pos.ne', close2ShiftIter_eq_self_of_one_le _ _ le_rfl, mul_one]; ring
  have hmem : w₂ ∈ Set.Icc (h (close2FenceL y₁)) (h 4) := by rw [hh_lo, hh_hi]; exact ⟨hlo, hhi⟩
  exact intermediate_value_Icc (by linarith only [hden_pos]) hh_cont.continuousOn hmem

/-- Continuous image of a nonempty compact interval in `ℝ` is a compact interval `Icc a b`. -/
lemma image_Icc_eq_Icc_of_continuous {f : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hf : Continuous f) :
    ∃ a b : ℝ, a ≤ b ∧ f '' Set.Icc α β = Set.Icc a b := by
  have hne : (f '' Set.Icc α β).Nonempty := ⟨f α, α, ⟨le_rfl, hαβ⟩, rfl⟩
  have hcpt : IsCompact (f '' Set.Icc α β) := isCompact_Icc.image hf
  have hconn : IsPreconnected (f '' Set.Icc α β) := isPreconnected_Icc.image f hf.continuousOn
  obtain ⟨a, ha_mem, ha_min⟩ := hcpt.exists_isMinOn hne continuousOn_id
  obtain ⟨b, hb_mem, hb_max⟩ := hcpt.exists_isMaxOn hne continuousOn_id
  refine ⟨a, b, ha_min hb_mem, ?_⟩
  ext y; constructor
  · intro hy; exact ⟨ha_min hy, hb_max hy⟩
  · intro hy; exact hconn.Icc_subset ha_mem hb_mem hy

/-- Exact rectangular projection of `close2OuterCollarBox ∩ close2SheetF` onto `(s, t) = (y 1, y 3)`. -/
lemma close2OuterCollarBox_sheetF_proj_rect {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) :
    ∃ (s_lo s_hi t_lo t_hi : ℝ), s_lo < s_hi ∧ t_lo < t_hi ∧
      (fun x : Euc4 => mkEuc2 (close2CollarEmbed r_e x 1) (close2CollarEmbed r_e x 3)) ''
        (close2OuterCollarBox ∩ close2SheetF) =
      {q : Euc 2 | q 0 ∈ Set.Icc s_lo s_hi ∧ q 1 ∈ Set.Icc t_lo t_hi} := by
  let R_F : ℝ := Real.sqrt (399 / 4)
  have hRF_pos : 0 < R_F := Real.sqrt_pos.mpr (by norm_num)
  have hRF_sq : R_F ^ 2 = 399 / 4 := Real.sq_sqrt (by norm_num)
  let sF : ℝ → ℝ := fun w₁ => close2Psi2 r_e (WithLp.toLp 2 ![w₁, -1 / 2]) 0
  let tF : ℝ → ℝ := fun v₁ => close2SigmaV r_e * close2RadV close2EtaH (mkEuc2 0 v₁) 1
  have hsF_cont : Continuous sF := by
    have h1 : Continuous (fun w₁ : ℝ => (WithLp.toLp 2 ![w₁, (-1 / 2 : ℝ)] : Euc 2)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i; exact continuous_id; exact continuous_const)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      ((contDiff_close2Psi2 hr hr4).continuous.comp h1)
  have htF_cont : Continuous tF := by
    have h1 : Continuous (fun v₁ : ℝ => mkEuc2 0 v₁) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i; exact continuous_const; exact continuous_id)
    exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      ((contDiff_close2RadV close2EtaH_pos (by linarith [close2EtaH_le_const])).continuous.comp h1))
  obtain ⟨s_lo, s_hi, _, hs_img⟩ := image_Icc_eq_Icc_of_continuous (f := sF) (α := -R_F) (β := R_F) (by linarith only [hRF_pos]) hsF_cont
  obtain ⟨t_lo, t_hi, _, ht_img⟩ := image_Icc_eq_Icc_of_continuous (f := tF) (α := -1) (β := 1) (by norm_num) htF_cont
  have hs_lt : s_lo < s_hi := by
    have hpos_mem : (1 : ℝ) ∈ Set.Icc s_lo s_hi := by
      rw [← hs_img]
      refine ⟨Real.sqrt (1 / 2), ?_, ?_⟩
      · have h1 : Real.sqrt (1 / 2) ≤ R_F := Real.sqrt_le_sqrt (by norm_num)
        exact ⟨by linarith [Real.sqrt_nonneg (1 / 2 : ℝ), h1], h1⟩
      · change close2Psi2 r_e (WithLp.toLp 2 ![Real.sqrt (1 / 2), -1 / 2]) 0 = 1
        have := congrArg (fun p : Euc 2 => p 0) (close2Psi2_dp hr hr4 true)
        simpa using this
    have hneg_mem : (-1 : ℝ) ∈ Set.Icc s_lo s_hi := by
      rw [← hs_img]
      refine ⟨-Real.sqrt (1 / 2), ?_, ?_⟩
      · have h1 : Real.sqrt (1 / 2) ≤ R_F := Real.sqrt_le_sqrt (by norm_num)
        exact ⟨by linarith, by linarith [Real.sqrt_nonneg (1 / 2 : ℝ)]⟩
      · change close2Psi2 r_e (WithLp.toLp 2 ![-Real.sqrt (1 / 2), -1 / 2]) 0 = -1
        have := congrArg (fun p : Euc 2 => p 0) (close2Psi2_dp hr hr4 false)
        simpa using this
    linarith [hpos_mem.2, hneg_mem.1]
  have ht_lt : t_lo < t_hi := by
    have h0_mem : tF 0 ∈ Set.Icc t_lo t_hi := by rw [← ht_img]; exact ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
    have h1_mem : tF 1 ∈ Set.Icc t_lo t_hi := by rw [← ht_img]; exact ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩
    have ht0 : tF 0 = 0 := by simp [tF, close2RadV, mkEuc2]
    have ht1 : 0 < tF 1 := by
      have hσ := (close2Params_pos hr hr4).2.2.2.2.2.2.2.2
      have hfac := (close2RadVFactor_pos_le close2EtaH_pos (by linarith [close2EtaH_le_const])
        (s := ‖mkEuc2 0 1‖ ^ 2)).1
      change 0 < close2SigmaV r_e * (close2RadVFactor close2EtaH (‖mkEuc2 0 1‖ ^ 2) * 1)
      nlinarith only [hσ, hfac]
    linarith [h0_mem.1, h1_mem.2, ht0, ht1]
  refine ⟨s_lo, s_hi, t_lo, t_hi, hs_lt, ht_lt, ?_⟩
  ext q; constructor
  · rintro ⟨x, ⟨hbox, hF⟩, rfl⟩
    obtain ⟨hv0, hru1⟩ := (close2SheetF_iff_radU x).mp hF
    set u := (euc4ToEuc2Prod x).1
    set v := (euc4ToEuc2Prod x).2
    have hv_eq : v = mkEuc2 0 (v 1) := by ext i; fin_cases i; exact hv0; rfl
    have hv1_Icc : v 1 ∈ Set.Icc (-1 : ℝ) 1 := by
      have hle : |v 1| ≤ 1 := (show |v 1| ≤ ‖v‖ from by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (1 : Fin 2)).trans hbox.2.2
      exact abs_le.mp hle
    have hw1_Icc : close2RadU u 0 ∈ Set.Icc (-R_F) R_F := by
      have hru_le : ‖close2RadU u‖ ≤ 10 := norm_close2RadU_le_iff_one.mpr hbox.2.1
      have hsq : close2RadU u 0 ^ 2 + close2RadU u 1 ^ 2 ≤ 100 := by
        rw [← sq_abs (close2RadU u 0), ← sq_abs (close2RadU u 1)]
        have : ‖close2RadU u‖ ^ 2 ≤ 100 := by nlinarith only [hru_le, norm_nonneg (close2RadU u)]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
        simpa [Real.norm_eq_abs] using this
      rw [hru1] at hsq
      have hsq' : close2RadU u 0 ^ 2 ≤ R_F ^ 2 := by rw [hRF_sq]; linarith only [hsq]
      exact abs_le.mp (by rw [← sq_abs] at hsq'; nlinarith only [hsq', hRF_pos, abs_nonneg (close2RadU u 0)])
    have hrv0 : close2RadV close2EtaH v 0 = 0 :=
      (close2RadV_coord_eq_zero_iff close2EtaH_pos (by linarith [close2EtaH_le_const]) v 0).mpr hv0
    have hst : close2ToStraightW x =
        mkEuc4 (close2RadV close2EtaH v 0) (close2RadU u 0) (-1 / 2) (close2RadV close2EtaH v 1) := by
      unfold close2ToStraightW
      rw [close2Straighten_eq_self_of_x0_zero close2EtaH_pos (by linarith [close2EtaH_le_const]) hrv0, hru1]
    refine ⟨?_, ?_⟩
    · rw [← hs_img]
      refine ⟨close2RadU u 0, hw1_Icc, ?_⟩
      change sF (close2RadU u 0) = close2CollarEmbed r_e x 1
      unfold close2CollarEmbed sF; rw [hst]; rfl
    · rw [← ht_img]
      refine ⟨v 1, hv1_Icc, ?_⟩
      change tF (v 1) = close2CollarEmbed r_e x 3
      unfold close2CollarEmbed tF; rw [hst, ← hv_eq]; rfl
  · rintro ⟨hq0, hq1⟩
    rw [← hs_img] at hq0
    rw [← ht_img] at hq1
    rcases hq0 with ⟨w₁, hw₁, hs_eq⟩
    rcases hq1 with ⟨v₁, hv₁, ht_eq⟩
    obtain ⟨u, hu_eq⟩ := surjective_close2RadU (mkEuc2 w₁ (-1 / 2))
    let v : Euc 2 := mkEuc2 0 v₁
    let x : Euc4 := euc2ProdToEuc4 (u, v)
    have hru0 : close2RadU u 0 = w₁ := by rw [hu_eq]; rfl
    have hru1 : close2RadU u 1 = -1 / 2 := by rw [hu_eq]; rfl
    have hF : x ∈ close2SheetF := (close2SheetF_iff_radU x).mpr (by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨rfl, hru1⟩)
    have hv_le : ‖v‖ ≤ 1 := by
      have hsq : ‖v‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [v, mkEuc2, Real.norm_eq_abs, sq_abs]
        have habs : |v₁| ≤ 1 := abs_le.mpr hv₁
        have : v₁ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [habs, abs_nonneg v₁]
        change 0 ^ 2 + v₁ ^ 2 ≤ 1; linarith only [this]
      nlinarith only [hsq, norm_nonneg v]
    have hu_le : ‖u‖ ≤ 1 := by
      rw [← norm_close2RadU_le_iff_one]
      have hsq : ‖close2RadU u‖ ^ 2 ≤ 10 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, hru0, hru1]
        have habs : |w₁| ≤ R_F := abs_le.mpr hw₁
        have hw1sq : w₁ ^ 2 ≤ R_F ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [hRF_sq] at hw1sq; linarith only [hw1sq]
      nlinarith only [hsq, norm_nonneg (close2RadU u)]
    have hu_gt : 1 / 2 < ‖u‖ := by
      have h := close2Sheets_norm_u_gt_half (Or.inl hF) (by
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hv_le])
      simpa [x, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    have hbox : x ∈ close2OuterCollarBox := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      · linarith only [hu_gt]
      · exact hu_le
      · exact hv_le
    have hrv0 : close2RadV close2EtaH v 0 = 0 :=
      (close2RadV_coord_eq_zero_iff close2EtaH_pos (by linarith [close2EtaH_le_const]) v 0).mpr rfl
    have hst : close2ToStraightW x =
        mkEuc4 (close2RadV close2EtaH v 0) w₁ (-1 / 2) (close2RadV close2EtaH v 1) := by
      unfold close2ToStraightW
      rw [euc4ToEuc2Prod_euc2ProdToEuc4,
        close2Straighten_eq_self_of_x0_zero close2EtaH_pos (by linarith [close2EtaH_le_const]) hrv0, hru0, hru1]
    refine ⟨x, ⟨hbox, hF⟩, ?_⟩
    ext i; fin_cases i
    · change close2CollarEmbed r_e x 1 = q 0
      rw [← hs_eq]; unfold close2CollarEmbed sF; rw [hst]; rfl
    · change close2CollarEmbed r_e x 3 = q 1
      rw [← ht_eq]; unfold close2CollarEmbed tF; rw [hst]; rfl

/-- Exact rectangular projection of `close2OuterCollarBox ∩ close2SheetG` onto `(s, t) = (y 1, y 0)`. -/
lemma close2OuterCollarBox_sheetG_proj_rect {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) :
    ∃ (s_lo s_hi t_lo t_hi : ℝ), s_lo < s_hi ∧ t_lo < t_hi ∧
      (fun x : Euc4 => mkEuc2 (close2CollarEmbed r_e x 1) (close2CollarEmbed r_e x 0)) ''
        (close2OuterCollarBox ∩ close2SheetG) =
      {q : Euc 2 | q 0 ∈ Set.Icc s_lo s_hi ∧ q 1 ∈ Set.Icc t_lo t_hi} := by
  let R_G : ℝ := Real.sqrt (391 / 4)
  have hRG_pos : 0 < R_G := Real.sqrt_pos.mpr (by norm_num)
  have hRG_sq : R_G ^ 2 = 391 / 4 := Real.sq_sqrt (by norm_num)
  let sG : ℝ → ℝ := fun w₁ => close2Psi2 r_e (WithLp.toLp 2 ![w₁, close2G0 w₁]) 0
  let tG : ℝ → ℝ := fun v₀ => close2SigmaV r_e * close2RadV close2EtaH (mkEuc2 v₀ 0) 0
  have hsG_cont : Continuous sG := by
    have h1 : Continuous (fun w₁ : ℝ => (WithLp.toLp 2 ![w₁, close2G0 w₁] : Euc 2)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i; exact continuous_id; exact contDiff_close2G0.continuous)
    exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      ((contDiff_close2Psi2 hr hr4).continuous.comp h1)
  have htG_cont : Continuous tG := by
    have h1 : Continuous (fun v₀ : ℝ => mkEuc2 v₀ 0) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i; exact continuous_id; exact continuous_const)
    exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      ((contDiff_close2RadV close2EtaH_pos (by linarith [close2EtaH_le_const])).continuous.comp h1))
  obtain ⟨s_lo, s_hi, _, hs_img⟩ := image_Icc_eq_Icc_of_continuous (f := sG) (α := -R_G) (β := R_G) (by linarith only [hRG_pos]) hsG_cont
  obtain ⟨t_lo, t_hi, _, ht_img⟩ := image_Icc_eq_Icc_of_continuous (f := tG) (α := -1) (β := 1) (by norm_num) htG_cont
  have hg0_dp : ∀ s : Bool, close2G0 (if s then Real.sqrt (1 / 2) else -Real.sqrt (1 / 2)) = -1 / 2 := fun s => by
    unfold close2G0
    have hsq : (if s then Real.sqrt (1 / 2) else -Real.sqrt (1 / 2)) ^ 2 = 1 / 2 := by
      cases s <;> simp
    have hhalf : Real.smoothTransition (1 / 2 : ℝ) = 1 / 2 := by
      have h := close2_smoothTransition_symm_add (1 / 2 : ℝ)
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
      linarith only [h]
    rw [hsq, show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, hhalf]; ring
  have hs_lt : s_lo < s_hi := by
    have hpos_mem : (1 : ℝ) ∈ Set.Icc s_lo s_hi := by
      rw [← hs_img]
      refine ⟨Real.sqrt (1 / 2), ?_, ?_⟩
      · have h1 : Real.sqrt (1 / 2) ≤ R_G := Real.sqrt_le_sqrt (by norm_num)
        exact ⟨by linarith [Real.sqrt_nonneg (1 / 2 : ℝ), h1], h1⟩
      · change close2Psi2 r_e (WithLp.toLp 2 ![Real.sqrt (1 / 2), close2G0 (Real.sqrt (1 / 2))]) 0 = 1
        have hEq : close2G0 (Real.sqrt (1 / 2)) = -1 / 2 := hg0_dp true
        rw [hEq]
        have := congrArg (fun p : Euc 2 => p 0) (close2Psi2_dp hr hr4 true)
        simpa using this
    have hneg_mem : (-1 : ℝ) ∈ Set.Icc s_lo s_hi := by
      rw [← hs_img]
      refine ⟨-Real.sqrt (1 / 2), ?_, ?_⟩
      · have h1 : Real.sqrt (1 / 2) ≤ R_G := Real.sqrt_le_sqrt (by norm_num)
        exact ⟨by linarith, by linarith [Real.sqrt_nonneg (1 / 2 : ℝ)]⟩
      · change close2Psi2 r_e (WithLp.toLp 2 ![-Real.sqrt (1 / 2), close2G0 (-Real.sqrt (1 / 2))]) 0 = -1
        have hEq : close2G0 (-Real.sqrt (1 / 2)) = -1 / 2 := hg0_dp false
        rw [hEq]
        have := congrArg (fun p : Euc 2 => p 0) (close2Psi2_dp hr hr4 false)
        simpa using this
    linarith [hpos_mem.2, hneg_mem.1]
  have ht_lt : t_lo < t_hi := by
    have h0_mem : tG 0 ∈ Set.Icc t_lo t_hi := by rw [← ht_img]; exact ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
    have h1_mem : tG 1 ∈ Set.Icc t_lo t_hi := by rw [← ht_img]; exact ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩
    have ht0 : tG 0 = 0 := by simp [tG, close2RadV, mkEuc2]
    have ht1 : 0 < tG 1 := by
      have hσ := (close2Params_pos hr hr4).2.2.2.2.2.2.2.2
      have hfac := (close2RadVFactor_pos_le close2EtaH_pos (by linarith [close2EtaH_le_const])
        (s := ‖mkEuc2 1 0‖ ^ 2)).1
      change 0 < close2SigmaV r_e * (close2RadVFactor close2EtaH (‖mkEuc2 1 0‖ ^ 2) * 1)
      nlinarith only [hσ, hfac]
    linarith [h0_mem.1, h1_mem.2, ht0, ht1]
  have hst_id_ge8 : ∀ (x₀ y₁ y₂ : ℝ), (8 : ℝ) ^ 2 ≤ y₁ ^ 2 →
      close2StraightenW2 close2EtaH x₀ y₁ y₂ = y₂ := fun x₀ y₁ y₂ hy1 => by
    have hc0 : close2StraightenStep close2EtaH x₀ y₁ = 0 := by
      unfold close2StraightenStep
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, zero_div]
    unfold close2StraightenW2 close2StraightenW2Gen
    rw [hc0, close2ShiftIter_eq_self_of_c_zero]
    have hden : 4 - close2FenceL y₁ ≠ 0 := by linarith [(close2FenceL_bounds y₁).2]
    field_simp [hden]; ring
  refine ⟨s_lo, s_hi, t_lo, t_hi, hs_lt, ht_lt, ?_⟩
  ext q; constructor
  · rintro ⟨x, ⟨hbox, hG⟩, rfl⟩
    set u := (euc4ToEuc2Prod x).1
    set v := (euc4ToEuc2Prod x).2
    have hv1 : v 1 = 0 := hG.1
    have hv_eq : v = mkEuc2 (v 0) 0 := by ext i; fin_cases i; rfl; exact hv1
    have hv0_Icc : v 0 ∈ Set.Icc (-1 : ℝ) 1 := by
      have hle : |v 0| ≤ 1 := (show |v 0| ≤ ‖v‖ from by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (0 : Fin 2)).trans hbox.2.2
      exact abs_le.mp hle
    have hw1_eq : close2ToStraightW x 1 = close2RadU u 0 := rfl
    have hw1_Icc : close2RadU u 0 ∈ Set.Icc (-R_G) R_G := by
      have hru_le : ‖close2RadU u‖ ≤ 10 := norm_close2RadU_le_iff_one.mpr hbox.2.1
      have hsq : close2RadU u 0 ^ 2 + close2RadU u 1 ^ 2 ≤ 100 := by
        have : ‖close2RadU u‖ ^ 2 ≤ 100 := by nlinarith only [hru_le, norm_nonneg (close2RadU u)]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
        simpa [Real.norm_eq_abs, sq_abs] using this
      have hsq_RG : close2RadU u 0 ^ 2 ≤ R_G ^ 2 := by
        rw [hRG_sq]
        by_cases h8 : (8 : ℝ) ^ 2 ≤ close2RadU u 0 ^ 2
        · have hy2 : close2RadU u 1 = close2G0 (close2RadU u 0) := by
            have := hG.2
            change close2StraightenW2 close2EtaH (close2RadV close2EtaH v 0) (close2RadU u 0) (close2RadU u 1) =
              close2G0 (close2RadU u 0) at this
            rwa [hst_id_ge8 _ _ _ h8] at this
          have hg0 : close2G0 (close2RadU u 0) = -3 / 2 := by
            unfold close2G0; rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h8])]; ring
          rw [hy2, hg0] at hsq; linarith only [hsq]
        · push Not at h8; linarith only [h8]
      exact abs_le.mp (by rw [← sq_abs] at hsq_RG; nlinarith only [hsq_RG, hRG_pos, abs_nonneg (close2RadU u 0)])
    refine ⟨?_, ?_⟩
    · rw [← hs_img]
      refine ⟨close2RadU u 0, hw1_Icc, ?_⟩
      change sG (close2RadU u 0) = close2CollarEmbed r_e x 1
      unfold close2CollarEmbed sG
      rw [← hw1_eq, hG.2]; rfl
    · rw [← ht_img]
      refine ⟨v 0, hv0_Icc, ?_⟩
      change tG (v 0) = close2CollarEmbed r_e x 0
      unfold close2CollarEmbed tG close2ToStraightW close2Straighten
      rw [← hv_eq]; rfl
  · rintro ⟨hq0, hq1⟩
    rw [← hs_img] at hq0
    rw [← ht_img] at hq1
    rcases hq0 with ⟨w₁, hw₁, hs_eq⟩
    rcases hq1 with ⟨v₀, hv₀, ht_eq⟩
    let v : Euc 2 := mkEuc2 v₀ 0
    set x₀' := close2RadV close2EtaH v 0
    have hg0_fence : close2FenceL w₁ ≤ close2G0 w₁ ∧ close2G0 w₁ ≤ 4 := by
      have h := close2G_in_fence close2EtaH_pos (by linarith [close2EtaH_le_const]) (x₀ := 0) (y₁ := w₁)
      rw [close2G_zero close2EtaH_pos (by linarith [close2EtaH_le_const])] at h
      exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
    obtain ⟨y₂, hy₂_Icc, hy₂_eq⟩ := surjective_close2StraightenW2_Icc (x₀ := x₀') hg0_fence.1 hg0_fence.2
    have hnorm_sq : w₁ ^ 2 + y₂ ^ 2 ≤ 100 := by
      by_cases h8 : (8 : ℝ) ^ 2 ≤ w₁ ^ 2
      · rw [hst_id_ge8 _ _ _ h8] at hy₂_eq
        have hg0 : close2G0 w₁ = -3 / 2 := by
          unfold close2G0; rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h8])]; ring
        have habs : |w₁| ≤ R_G := abs_le.mpr hw₁
        have hw1sq : w₁ ^ 2 ≤ R_G ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [hRG_sq] at hw1sq; rw [hy₂_eq, hg0]; linarith only [hw1sq]
      · push Not at h8
        have hL_ge : -4 ≤ close2FenceL w₁ := (close2FenceL_bounds w₁).1
        have hy2_abs : |y₂| ≤ 4 := abs_le.mpr ⟨by linarith only [hL_ge, hy₂_Icc.1], hy₂_Icc.2⟩
        have hy2_sq : y₂ ^ 2 ≤ 16 := by
          rw [← sq_abs]; nlinarith only [hy2_abs, abs_nonneg y₂]
        linarith only [h8, hy2_sq]
    obtain ⟨u, hu_eq⟩ := surjective_close2RadU (mkEuc2 w₁ y₂)
    let x : Euc4 := euc2ProdToEuc4 (u, v)
    have hru0 : close2RadU u 0 = w₁ := by rw [hu_eq]; rfl
    have hru1 : close2RadU u 1 = y₂ := by rw [hu_eq]; rfl
    have hG : x ∈ close2SheetG := by
      refine ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl, ?_⟩
      change close2StraightenW2 close2EtaH (close2RadV close2EtaH (euc4ToEuc2Prod x).2 0)
          (close2RadU (euc4ToEuc2Prod x).1 0) (close2RadU (euc4ToEuc2Prod x).1 1) =
        close2G0 (close2RadU (euc4ToEuc2Prod x).1 0)
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hru0, hru1]; exact hy₂_eq
    have hv_le : ‖v‖ ≤ 1 := by
      have hsq : ‖v‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [v, mkEuc2, Real.norm_eq_abs, sq_abs]
        have habs : |v₀| ≤ 1 := abs_le.mpr hv₀
        have : v₀ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [habs, abs_nonneg v₀]
        change v₀ ^ 2 + 0 ^ 2 ≤ 1; linarith only [this]
      nlinarith only [hsq, norm_nonneg v]
    have hu_le : ‖u‖ ≤ 1 := by
      rw [← norm_close2RadU_le_iff_one]
      have hsq : ‖close2RadU u‖ ^ 2 ≤ 10 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs, hru0, hru1]; linarith only [hnorm_sq]
      nlinarith only [hsq, norm_nonneg (close2RadU u)]
    have hu_gt : 1 / 2 < ‖u‖ := by
      have h := close2Sheets_norm_u_gt_half (Or.inr hG) (by
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hv_le])
      simpa [x, euc4ToEuc2Prod_euc2ProdToEuc4] using h
    have hbox : x ∈ close2OuterCollarBox := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      · linarith only [hu_gt]
      · exact hu_le
      · exact hv_le
    refine ⟨x, ⟨hbox, hG⟩, ?_⟩
    ext i; fin_cases i
    · change close2CollarEmbed r_e x 1 = q 0
      rw [← hs_eq]
      unfold close2CollarEmbed sG
      have h1 : close2ToStraightW x 1 = w₁ := by
        change close2RadU (euc4ToEuc2Prod x).1 0 = w₁
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, hru0]
      have h2 : close2ToStraightW x 2 = close2G0 w₁ := by rw [← h1]; exact hG.2
      rw [h1, h2]; rfl
    · change close2CollarEmbed r_e x 0 = q 1
      rw [← ht_eq]
      unfold close2CollarEmbed tG close2ToStraightW close2Straighten
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl

/-- Any compact rectangle `R = [a, b] × [c, d]` contained in an open `U ⊆ Euc 2` enlarges to a
strictly larger compact convex rectangle `C` with `R ⊆ interior C` and `C ⊆ U`. -/
lemma exists_enlarged_convex_rect_in_open {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {U : Set (Euc 2)} (hU_open : IsOpen U)
    (hRU : {w : Euc 2 | w 0 ∈ Set.Icc a b ∧ w 1 ∈ Set.Icc c d} ⊆ U) :
    ∃ (C : Set (Euc 2)) (w_c : Euc 2),
      IsCompact C ∧ Convex ℝ C ∧ w_c ∈ C ∧ C ⊆ U ∧
      {w : Euc 2 | w 0 ∈ Set.Icc a b ∧ w 1 ∈ Set.Icc c d} ⊆ interior C := by
  let R : Set (Euc 2) := {w : Euc 2 | w 0 ∈ Set.Icc a b ∧ w 1 ∈ Set.Icc c d}
  have hR_eq : R = (fun p : ℝ × ℝ => mkEuc2 p.1 p.2) '' (Set.Icc a b ×ˢ Set.Icc c d) := by
    ext w; constructor
    · intro hw; exact ⟨(w 0, w 1), ⟨hw.1, hw.2⟩, by ext i; fin_cases i <;> rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact ⟨hx, hy⟩
  have hR_cpt : IsCompact R := by
    rw [hR_eq]
    have hcont : Continuous (fun p : ℝ × ℝ => mkEuc2 p.1 p.2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i; exact continuous_fst; exact continuous_snd)
    exact (isCompact_Icc.prod isCompact_Icc).image hcont
  obtain ⟨ε, hε_pos, hth_sub⟩ : ∃ ε > 0, Metric.thickening ε R ⊆ U := by
    by_cases hU_univ : Uᶜ = ∅
    · refine ⟨1, zero_lt_one, fun w _ => by
        by_contra h; exact Set.eq_empty_iff_forall_notMem.mp hU_univ w h⟩
    · have hcov : ∀ w ∈ R, ∃ δ > 0, Metric.ball w (2 * δ) ⊆ U := fun w hw => by
        obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hU_open w (hRU hw)
        exact ⟨r / 2, half_pos hr, by simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hb⟩
      choose δ hδ_pos hδ_sub using hcov
      obtain ⟨fin, hfin⟩ := hR_cpt.elim_finite_subcover
        (fun w : R => Metric.ball w.1 (δ w.1 w.2)) (fun _ => Metric.isOpen_ball)
        (fun w hw => mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hδ_pos w hw)⟩)
      have hne : fin.Nonempty := by
        have hw0 : mkEuc2 a c ∈ R := ⟨⟨le_rfl, hab.le⟩, ⟨le_rfl, hcd.le⟩⟩
        obtain ⟨q, hq, _⟩ := mem_iUnion₂.mp (hfin hw0)
        exact ⟨q, hq⟩
      let ε := fin.inf' hne (fun w => δ w.1 w.2)
      have hε : 0 < ε := (Finset.lt_inf'_iff hne).mpr fun w _ => hδ_pos w.1 w.2
      refine ⟨ε, hε, fun z hz => ?_⟩
      obtain ⟨w, hwR, hdw⟩ := Metric.mem_thickening_iff.mp hz
      obtain ⟨q, hqfin, hwq⟩ := mem_iUnion₂.mp (hfin hwR)
      have hle : ε ≤ δ q.1 q.2 := Finset.inf'_le (fun w => δ w.1 w.2) hqfin
      exact hδ_sub q.1 q.2 (lt_of_le_of_lt (dist_triangle z w q.1) (by linarith [hdw, Metric.mem_ball.mp hwq, hle]))
  let δ : ℝ := ε / 4
  have hδ_pos : 0 < δ := by positivity
  let C : Set (Euc 2) := {w : Euc 2 | w 0 ∈ Set.Icc (a - δ) (b + δ) ∧ w 1 ∈ Set.Icc (c - δ) (d + δ)}
  let O : Set (Euc 2) := {w : Euc 2 | w 0 ∈ Set.Ioo (a - δ) (b + δ) ∧ w 1 ∈ Set.Ioo (c - δ) (d + δ)}
  have hC_cpt : IsCompact C := by
    have hC_eq : C = (fun p : ℝ × ℝ => mkEuc2 p.1 p.2) '' (Set.Icc (a - δ) (b + δ) ×ˢ Set.Icc (c - δ) (d + δ)) := by
      ext w; constructor
      · intro hw; exact ⟨(w 0, w 1), ⟨hw.1, hw.2⟩, by ext i; fin_cases i <;> rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact ⟨hx, hy⟩
    rw [hC_eq]
    have hcont : Continuous (fun p : ℝ × ℝ => mkEuc2 p.1 p.2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => by
        fin_cases i; exact continuous_fst; exact continuous_snd)
    exact (isCompact_Icc.prod isCompact_Icc).image hcont
  have hC_conv : Convex ℝ C := by
    intro x hx y hy t₁ t₂ ht₁ ht₂ hsum
    have hx0a : a - δ ≤ x 0 := hx.1.1; have hy0a : a - δ ≤ y 0 := hy.1.1
    have hx0b : x 0 ≤ b + δ := hx.1.2; have hy0b : y 0 ≤ b + δ := hy.1.2
    have hx1c : c - δ ≤ x 1 := hx.2.1; have hy1c : c - δ ≤ y 1 := hy.2.1
    have hx1d : x 1 ≤ d + δ := hx.2.2; have hy1d : y 1 ≤ d + δ := hy.2.2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · change a - δ ≤ t₁ * x 0 + t₂ * y 0
      calc a - δ = t₁ * (a - δ) + t₂ * (a - δ) := by rw [← add_mul, hsum, one_mul]
        _ ≤ t₁ * x 0 + t₂ * y 0 := add_le_add (mul_le_mul_of_nonneg_left hx0a ht₁) (mul_le_mul_of_nonneg_left hy0a ht₂)
    · change t₁ * x 0 + t₂ * y 0 ≤ b + δ
      calc t₁ * x 0 + t₂ * y 0 ≤ t₁ * (b + δ) + t₂ * (b + δ) := add_le_add (mul_le_mul_of_nonneg_left hx0b ht₁) (mul_le_mul_of_nonneg_left hy0b ht₂)
        _ = b + δ := by rw [← add_mul, hsum, one_mul]
    · change c - δ ≤ t₁ * x 1 + t₂ * y 1
      calc c - δ = t₁ * (c - δ) + t₂ * (c - δ) := by rw [← add_mul, hsum, one_mul]
        _ ≤ t₁ * x 1 + t₂ * y 1 := add_le_add (mul_le_mul_of_nonneg_left hx1c ht₁) (mul_le_mul_of_nonneg_left hy1c ht₂)
    · change t₁ * x 1 + t₂ * y 1 ≤ d + δ
      calc t₁ * x 1 + t₂ * y 1 ≤ t₁ * (d + δ) + t₂ * (d + δ) := add_le_add (mul_le_mul_of_nonneg_left hx1d ht₁) (mul_le_mul_of_nonneg_left hy1d ht₂)
        _ = d + δ := by rw [← add_mul, hsum, one_mul]
  have hO_open : IsOpen O :=
    ((isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous))
  have hO_sub_C : O ⊆ C := fun w hw => ⟨⟨hw.1.1.le, hw.1.2.le⟩, ⟨hw.2.1.le, hw.2.2.le⟩⟩
  have hR_sub_O : R ⊆ O := fun w hw =>
    ⟨⟨by linarith only [hw.1.1, hδ_pos], by linarith only [hw.1.2, hδ_pos]⟩,
     ⟨by linarith only [hw.2.1, hδ_pos], by linarith only [hw.2.2, hδ_pos]⟩⟩
  have hC_sub_U : C ⊆ U := by
    intro w hw
    let p : Euc 2 := mkEuc2 (max a (min b (w 0))) (max c (min d (w 1)))
    have hpR : p ∈ R := by
      refine ⟨⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩,
              ⟨le_max_left _ _, max_le hcd.le (min_le_left _ _)⟩⟩
    have hd0 : |w 0 - p 0| ≤ δ := by
      change |w 0 - max a (min b (w 0))| ≤ δ
      rw [abs_le]
      rcases le_total (w 0) a with h1 | h1
      · rw [min_eq_right (h1.trans hab.le), max_eq_left h1]; constructor <;> linarith only [hw.1.1, h1]
      · rcases le_total (w 0) b with h2 | h2
        · rw [min_eq_right h2, max_eq_right h1]; constructor <;> linarith only [hδ_pos]
        · rw [min_eq_left h2, max_eq_right hab.le]; constructor <;> linarith only [hw.1.2, h2]
    have hd1 : |w 1 - p 1| ≤ δ := by
      change |w 1 - max c (min d (w 1))| ≤ δ
      rw [abs_le]
      rcases le_total (w 1) c with h1 | h1
      · rw [min_eq_right (h1.trans hcd.le), max_eq_left h1]; constructor <;> linarith only [hw.2.1, h1]
      · rcases le_total (w 1) d with h2 | h2
        · rw [min_eq_right h2, max_eq_right h1]; constructor <;> linarith only [hδ_pos]
        · rw [min_eq_left h2, max_eq_right hcd.le]; constructor <;> linarith only [hw.2.2, h2]
    have hdist : dist w p < ε := by
      rw [dist_eq_norm]
      have hsq : ‖w - p‖ ^ 2 < ε ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs]
        have h0 := pow_le_pow_left₀ (abs_nonneg _) hd0 2
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hd1 2
        dsimp only [δ] at h0 h1; nlinarith only [h0, h1, hε_pos]
      nlinarith only [hsq, hε_pos, norm_nonneg (w - p)]
    exact hth_sub (Metric.mem_thickening_iff.mpr ⟨p, hpR, hdist⟩)
  refine ⟨C, mkEuc2 ((a + b) / 2) ((c + d) / 2), hC_cpt, hC_conv, ?_, hC_sub_U,
    interior_maximal hO_sub_C hO_open |>.trans' hR_sub_O⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change a - δ ≤ (a + b) / 2; linarith only [hab, hδ_pos]
  · change (a + b) / 2 ≤ b + δ; linarith only [hab, hδ_pos]
  · change c - δ ≤ (c + d) / 2; linarith only [hcd, hδ_pos]
  · change (c + d) / 2 ≤ d + δ; linarith only [hcd, hδ_pos]

/-- Shifted wrapper around `close2_exists_local_normal_patch_reframe` for ANY center `u_c ∈ C`. -/
theorem close2_exists_local_normal_patch_reframe_centered
    {C V U : Set (Euc 2)} {u_c : Euc 2}
    (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C) (hucC : u_c ∈ C)
    (hV_open : IsOpen V) (hCV : C ⊆ V)
    (hU_open : IsOpen U) (hVU : V ⊆ U)
    {r_loc : ℝ} (hr_loc : 0 < r_loc)
    {F_loc : Euc 2 × Euc 2 → Euc4}
    (hF_cd : ContDiffOn ℝ ∞ F_loc (U ×ˢ Metric.ball (0 : Euc 2) r_loc))
    (hF_core : ∀ u ∈ U, F_loc (u, 0) = euc2ProdToEuc4 (u, 0))
    (hF_bij : ∀ u ∈ U, Function.Bijective
      (fderiv ℝ (fun z : Euc4 => F_loc (euc4ToEuc2Prod z)) (euc2ProdToEuc4 (u, 0)))) :
    ∃ (σ : ℝ) (G : Euc4 → Euc4) (K_supp : Set (Euc 2)) (c₀ K_lip : ℝ),
      (σ = 1 ∨ σ = -1) ∧ ContDiff ℝ ∞ G ∧ IsCompact K_supp ∧ K_supp ⊆ V ∧ 0 < c₀ ∧ 0 < K_lip ∧
      (∀ u : Euc 2, G (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0)) ∧
      (∀ z : Euc4, (euc4ToEuc2Prod z).1 ∉ K_supp → G z = z) ∧
      (∀ u ∈ C, ∀ v : Euc 2, ‖v‖ ≤ 2 * c₀ → G (euc2ProdToEuc4 (u, v)) = F_loc (u, mkEuc2 (v 0) (σ * v 1))) ∧
      Set.InjOn G {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 3 * c₀} ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).2‖ < 3 * c₀ → Function.Bijective (fderiv ℝ G z)) ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).2‖ ≤ 2 * c₀ →
        ‖G z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)‖ ≤ K_lip * ‖(euc4ToEuc2Prod z).2‖) := by
  let sh : Euc 2 → Euc 2 := fun u => u + u_c
  let unsh : Euc 2 → Euc 2 := fun u => u - u_c
  let sh4 : Euc4 → Euc4 := fun z => z + euc2ProdToEuc4 (u_c, 0)
  let unsh4 : Euc4 → Euc4 := fun z => z - euc2ProdToEuc4 (u_c, 0)
  have hsh4_eq : ∀ u v, sh4 (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u + u_c, v) := fun u v => by
    ext i; fin_cases i <;> simp [sh4, euc2ProdToEuc4]
  have hunsh4_eq : ∀ u v, unsh4 (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u - u_c, v) := fun u v => by
    ext i; fin_cases i <;> simp [unsh4, euc2ProdToEuc4]
  let C' : Set (Euc 2) := sh ⁻¹' C
  let V' : Set (Euc 2) := sh ⁻¹' V
  let U' : Set (Euc 2) := sh ⁻¹' U
  let F' : Euc 2 × Euc 2 → Euc4 := fun p => unsh4 (F_loc (p.1 + u_c, p.2))
  have hC'_eq : C' = unsh '' C := by
    ext u; constructor
    · intro hu; exact ⟨u + u_c, hu, by simp [unsh]⟩
    · rintro ⟨w, hw, rfl⟩; simpa [C', sh, unsh] using hw
  have hC'_cpt : IsCompact C' := by
    rw [hC'_eq]; exact hC_cpt.image (continuous_id.sub continuous_const)
  have hC'_conv : Convex ℝ C' := by
    intro x hx y hy a b ha hb hab
    change a • x + b • y + u_c ∈ C
    have hEq : a • x + b • y + u_c = a • (x + u_c) + b • (y + u_c) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    rw [hEq]; exact hC_conv hx hy ha hb hab
  have h0C' : (0 : Euc 2) ∈ C' := by simpa [C', sh] using hucC
  have hV'_open : IsOpen V' := hV_open.preimage (continuous_id.add continuous_const)
  have hU'_open : IsOpen U' := hU_open.preimage (continuous_id.add continuous_const)
  have hF'_cd : ContDiffOn ℝ ∞ F' (U' ×ˢ Metric.ball (0 : Euc 2) r_loc) := by
    have h1 : ContDiff ℝ ∞ (fun p : Euc 2 × Euc 2 => (p.1 + u_c, p.2)) :=
      (contDiff_fst.add contDiff_const).prodMk contDiff_snd
    have h2 : ContDiff ℝ ∞ unsh4 := contDiff_id.sub contDiff_const
    exact h2.contDiffOn.comp (hF_cd.comp h1.contDiffOn fun p hp => ⟨hp.1, hp.2⟩) (fun _ _ => mem_univ _)
  have hF'_core : ∀ u ∈ U', F' (u, 0) = euc2ProdToEuc4 (u, 0) := fun u hu => by
    dsimp only [F']; rw [hF_core (u + u_c) hu, hunsh4_eq]; simp
  have hF'_bij : ∀ u ∈ U', Function.Bijective
      (fderiv ℝ (fun z : Euc4 => F' (euc4ToEuc2Prod z)) (euc2ProdToEuc4 (u, 0))) := fun u hu => by
    have hEq : (fun z : Euc4 => F' (euc4ToEuc2Prod z)) =
        unsh4 ∘ ((fun z : Euc4 => F_loc (euc4ToEuc2Prod z)) ∘ sh4) := by
      funext z; dsimp only [F', Function.comp_apply]
      have harg : euc4ToEuc2Prod (sh4 z) = ((euc4ToEuc2Prod z).1 + u_c, (euc4ToEuc2Prod z).2) := by
        ext i <;> fin_cases i <;> simp [sh4, euc4ToEuc2Prod, euc2ProdToEuc4]
      rw [harg]
    rw [hEq]
    have hsh_hfd : HasFDerivAt sh4 (ContinuousLinearMap.id ℝ Euc4) (euc2ProdToEuc4 (u, 0)) :=
      (hasFDerivAt_id (𝕜 := ℝ) (euc2ProdToEuc4 (u, 0))).add_const (euc2ProdToEuc4 (u_c, 0))
    have hunsh_hfd : HasFDerivAt unsh4 (ContinuousLinearMap.id ℝ Euc4)
        (F_loc (euc4ToEuc2Prod (sh4 (euc2ProdToEuc4 (u, 0))))) :=
      (hasFDerivAt_id (𝕜 := ℝ) (F_loc (euc4ToEuc2Prod (sh4 (euc2ProdToEuc4 (u, 0)))))).sub_const
        (euc2ProdToEuc4 (u_c, 0))
    have hU4_open : IsOpen {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U ∧ (euc4ToEuc2Prod z).2 ∈ Metric.ball (0 : Euc 2) r_loc} :=
      (hU_open.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)).inter
        (Metric.isOpen_ball.preimage (continuous_snd.comp continuous_euc4ToEuc2Prod))
    have hF4_cd : ContDiffOn ℝ ∞ (fun z : Euc4 => F_loc (euc4ToEuc2Prod z))
        {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U ∧ (euc4ToEuc2Prod z).2 ∈ Metric.ball (0 : Euc 2) r_loc} :=
      hF_cd.comp (contDiff_euc4ToEuc2Prod_fst_Boost.prodMk contDiff_euc4ToEuc2Prod_snd_Boost).contDiffOn (fun _ hz => hz)
    have hmem : sh4 (euc2ProdToEuc4 (u, 0)) ∈
        {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U ∧ (euc4ToEuc2Prod z).2 ∈ Metric.ball (0 : Euc 2) r_loc} := by
      rw [hsh4_eq]
      exact ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu,
             by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact Metric.mem_ball_self hr_loc⟩
    have hF4_diff := (hF4_cd.contDiffAt (hU4_open.mem_nhds hmem)).differentiableAt (by simp)
    have hcomp := (hunsh_hfd.comp (euc2ProdToEuc4 (u, 0)) (hF4_diff.hasFDerivAt.comp (euc2ProdToEuc4 (u, 0)) hsh_hfd)).fderiv
    rw [hcomp, hsh4_eq]
    simpa using hF_bij (u + u_c) hu
  obtain ⟨σ, G', K', c₀, K_lip, hσ, hG'_cd, hK'_cpt, hK'_V', hc₀, hK_lip, hG'_core, hG'_off,
    hG'_C', hG'_inj, hG'_bij, hG'_lip⟩ :=
    close2_exists_local_normal_patch_reframe hC'_cpt hC'_conv h0C' hV'_open (fun _ h => hCV h)
      hU'_open (fun _ h => hVU h) hr_loc hF'_cd hF'_core hF'_bij
  let G : Euc4 → Euc4 := fun z => sh4 (G' (unsh4 z))
  let K_supp : Set (Euc 2) := sh '' K'
  have hsh4_unsh4 : ∀ z, sh4 (unsh4 z) = z := fun z => sub_add_cancel _ _
  have hunsh4_sh4 : ∀ z, unsh4 (sh4 z) = z := fun z => add_sub_cancel_right _ _
  have hunsh4_fst : ∀ z, (euc4ToEuc2Prod (unsh4 z)).1 = (euc4ToEuc2Prod z).1 - u_c := fun z => by
    ext i; fin_cases i <;> simp [unsh4, euc4ToEuc2Prod, euc2ProdToEuc4]
  have hunsh4_snd : ∀ z, (euc4ToEuc2Prod (unsh4 z)).2 = (euc4ToEuc2Prod z).2 := fun z => by
    ext i; fin_cases i <;> simp [unsh4, euc4ToEuc2Prod, euc2ProdToEuc4]
  refine ⟨σ, G, K_supp, c₀, K_lip, hσ, ?_, hK'_cpt.image (continuous_id.add continuous_const), ?_,
    hc₀, hK_lip, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_id.add contDiff_const).comp (hG'_cd.comp (contDiff_id.sub contDiff_const))
  · rintro _ ⟨u, hu, rfl⟩; exact hK'_V' hu
  · intro u; dsimp only [G]; rw [hunsh4_eq, hG'_core, hsh4_eq, sub_add_cancel]
  · intro z hz
    have hz' : (euc4ToEuc2Prod (unsh4 z)).1 ∉ K' := fun h =>
      hz ⟨(euc4ToEuc2Prod (unsh4 z)).1, h, by rw [hunsh4_fst]; simp [sh]⟩
    dsimp only [G]; rw [hG'_off _ hz', hsh4_unsh4]
  · intro u hu v hv
    have hu' : u - u_c ∈ C' := by simpa [C', sh] using hu
    dsimp only [G]; rw [hunsh4_eq, hG'_C' _ hu' v hv]
    dsimp only [F']; rw [sub_add_cancel, hsh4_unsh4]
  · intro z₁ hz₁ z₂ hz₂ hEq
    have hEq' : G' (unsh4 z₁) = G' (unsh4 z₂) := by
      have := congrArg unsh4 hEq; simpa [G, hunsh4_sh4] using this
    have hu_eq : unsh4 z₁ = unsh4 z₂ := hG'_inj (by simpa [hunsh4_snd] using hz₁) (by simpa [hunsh4_snd] using hz₂) hEq'
    have := congrArg sh4 hu_eq; simpa [hsh4_unsh4] using this
  · intro z hz
    have hsh_hfd : HasFDerivAt sh4 (ContinuousLinearMap.id ℝ Euc4) (G' (unsh4 z)) :=
      (hasFDerivAt_id (𝕜 := ℝ) (G' (unsh4 z))).add_const (euc2ProdToEuc4 (u_c, 0))
    have hunsh_hfd : HasFDerivAt unsh4 (ContinuousLinearMap.id ℝ Euc4) z :=
      (hasFDerivAt_id (𝕜 := ℝ) z).sub_const (euc2ProdToEuc4 (u_c, 0))
    have hcomp := (hsh_hfd.comp z ((hG'_cd.differentiable (by simp) (unsh4 z)).hasFDerivAt.comp z hunsh_hfd)).fderiv
    change Function.Bijective (fderiv ℝ (sh4 ∘ (G' ∘ unsh4)) z)
    rw [hcomp]
    simpa using hG'_bij (unsh4 z) (by simpa [hunsh4_snd] using hz)
  · intro z hz
    have hlip := hG'_lip (unsh4 z) (by simpa [hunsh4_snd] using hz)
    have hdiff : G z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0) =
        G' (unsh4 z) - euc2ProdToEuc4 ((euc4ToEuc2Prod (unsh4 z)).1, 0) := by
      dsimp only [G, sh4]; rw [hunsh4_fst]
      ext i; fin_cases i <;> simp [euc2ProdToEuc4] <;> ring
    rw [hdiff]; simpa [hunsh4_snd] using hlip

end SheetRectangles

/-! ## Section 2: Per-Strip Polar Normal Patch & Exact Collar Preimage Characterization -/

section StripPolarPatches

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- Centered strip diffeomorphism `φ_strip fam k side : Euc 2 ≃ₜ Euc 2` mapping `0` to the midpoint
of strip `(k, side)` inside `OpenD2`. -/
def close2StripDiffeo (fam : Close2CollarCornerFamily A) (k : fam.D.κ) (side : Bool) : Euc 2 ≃ₜ Euc 2 :=
  (Homeomorph.addRight (mkEuc2 0 (fam.D.stripY k side))).trans (fam.D.stripMap k side)

lemma close2StripDiffeo_apply (fam : Close2CollarCornerFamily A) (k : fam.D.κ) (side : Bool) (w : Euc 2) :
    close2StripDiffeo fam k side w = fam.D.stripMap k side (mkEuc2 (w 0) (fam.D.stripY k side + w 1)) := by
  change fam.D.stripMap k side (w + mkEuc2 0 (fam.D.stripY k side)) = _
  congr 1; ext i; fin_cases i <;> simp [mkEuc2, add_comm]

lemma contDiff_close2StripDiffeo (fam : Close2CollarCornerFamily A) (k : fam.D.κ) (side : Bool) :
    ContDiff ℝ ∞ (close2StripDiffeo fam k side) :=
  (fam.D.stripSmooth k side).comp (contDiff_id.add contDiff_const)

lemma contDiff_close2StripDiffeo_symm (fam : Close2CollarCornerFamily A) (k : fam.D.κ) (side : Bool) :
    ContDiff ℝ ∞ (close2StripDiffeo fam k side).symm :=
  (contDiff_id.sub contDiff_const).comp (fam.D.stripInverseSmooth k side)

lemma bijective_fderiv_close2StripDiffeo (fam : Close2CollarCornerFamily A) (k : fam.D.κ) (side : Bool) (w : Euc 2) :
    Function.Bijective (fderiv ℝ (close2StripDiffeo fam k side) w) :=
  stage3_strip_base_diffeo_regular (close2StripDiffeo fam k side)
    (contDiff_close2StripDiffeo fam k side) (contDiff_close2StripDiffeo_symm fam k side) w

lemma bijective_fderiv_close2StripDiffeo_symm (fam : Close2CollarCornerFamily A) (k : fam.D.κ) (side : Bool) (u : Euc 2) :
    Function.Bijective (fderiv ℝ (close2StripDiffeo fam k side).symm u) :=
  stage3_strip_base_diffeo_regular (close2StripDiffeo fam k side).symm
    (contDiff_close2StripDiffeo_symm fam k side) (contDiff_close2StripDiffeo fam k side) u

/-- Open strip box `{|w 0| < 1/4 + m/2, |w 1| < m/2}` mapped into `OpenD2` by `close2StripDiffeo`. -/
def close2StripOpenBox (fam : Close2CollarCornerFamily A) (k : fam.D.κ) (side : Bool) : Set (Euc 2) :=
  close2StripDiffeo fam k side ''
    {w : Euc 2 | |w 0| < 1 / 4 + fam.D.stripMargin k side / 2 ∧ |w 1| < fam.D.stripMargin k side / 2}

lemma isOpen_close2StripOpenBox (fam : Close2CollarCornerFamily A) (k : fam.D.κ) (side : Bool) :
    IsOpen (close2StripOpenBox fam k side) := by
  have h1 : IsOpen {w : Euc 2 | |w 0| < 1 / 4 + fam.D.stripMargin k side / 2 ∧
      |w 1| < fam.D.stripMargin k side / 2} :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
  exact (close2StripDiffeo fam k side).isOpenMap _ h1

lemma close2StripOpenBox_subset_openD2 (fam : Close2CollarCornerFamily A) (k : fam.D.κ) (side : Bool) :
    close2StripOpenBox fam k side ⊆ OpenD2 := by
  rintro _ ⟨w, ⟨hw0, hw1⟩, rfl⟩
  rw [close2StripDiffeo_apply]
  have hm := fam.D.stripMargin_pos k side
  exact (fam.D.stripRect k side _
    (by change |w 0| ≤ _; linarith only [hw0, hm])
    (by change |fam.D.stripY k side + w 1 - fam.D.stripY k side| ≤ _; rw [add_sub_cancel_left]; linarith only [hw1, hm])).1

/-- Distinct strips on the SAME disc have pairwise-disjoint `close2StripOpenBox`! -/
lemma close2StripOpenBox_disjoint (fam : Close2CollarCornerFamily A)
    {k l : fam.D.κ} {b₁ b₂ : Bool} (hne : (k, b₁) ≠ (l, b₂))
    (hsame : pairArcIndex A fam.D.pair (k, b₁) = pairArcIndex A fam.D.pair (l, b₂)) :
    Disjoint (close2StripOpenBox fam k b₁) (close2StripOpenBox fam l b₂) := by
  rw [Set.disjoint_left]
  rintro _ ⟨w₁, ⟨_, hw1⟩, rfl⟩ ⟨w₂, ⟨_, hw2⟩, hEq⟩
  rw [close2StripDiffeo_apply, close2StripDiffeo_apply, fam.D.stripMap_same k l b₁ b₂ hsame] at hEq
  have hinj := (fam.D.stripMap l b₂).injective hEq
  have hy := congrArg (fun p : Euc 2 => p 1) hinj
  change fam.D.stripY l b₂ + w₂ 1 = fam.D.stripY k b₁ + w₁ 1 at hy
  have hsep1 := fam.D.stripSep k l b₁ b₂ hne hsame
  have hsep2 := fam.D.stripSep l k b₂ b₁ hne.symm hsame.symm
  rw [abs_sub_comm] at hsep2
  have hdiff : |fam.D.stripY k b₁ - fam.D.stripY l b₂| ≤ |w₁ 1| + |w₂ 1| := by
    rw [show fam.D.stripY k b₁ - fam.D.stripY l b₂ = w₂ 1 - w₁ 1 by linarith only [hy]]
    simpa [abs_neg, add_comm] using abs_sub (w₂ 1) (w₁ 1)
  linarith only [hsep1, hsep2, hw1, hw2, hdiff, abs_nonneg (fam.D.stripY k b₁ - fam.D.stripY l b₂)]

/-- Finiteness of strip arcs landing on any disc `i : ι`. -/
lemma close2_finite_arcs_on_disc (fam : Close2CollarCornerFamily A) (i : ι) :
    {a : fam.D.κ × Bool | pairArcIndex A fam.D.pair a = i}.Finite := by
  have hfin_pts := stage3Casson_finite_double_preimages_Boost A i
  let f : {a : fam.D.κ × Bool // pairArcIndex A fam.D.pair a = i} → ClosedD2 := fun a =>
    ((fam.D.pair a.1.1).endpoint a.1.2 true).2
  have hf_mem : ∀ a, f a ∈ {x : ClosedD2 | ∃ (j : ι) (y : ClosedD2), (j ≠ i ∨ x ≠ y) ∧
      (A.F i).core x = (A.F j).core y} := fun ⟨⟨k, side⟩, hside⟩ => by
    cases side
    · change pairArcIndex A fam.D.pair (k, false) = i at hside
      dsimp only [pairArcIndex] at hside
      refine ⟨(fam.D.pair k).firstDisc, (fam.D.pair k).firstPoint true, ?_, ?_⟩
      · by_cases hij : (fam.D.pair k).firstDisc = i
        · right; intro hEq
          have hpair : (fam.D.pair k).endpoint true true = (fam.D.pair k).endpoint false true :=
            Prod.ext (hij.trans hside.symm) hEq.symm
          have := fam.D.endpoint_inj (a₁ := (k, true, true)) (a₂ := (k, false, true)) hpair
          cases this
        · left; exact hij
      · subst hside; exact ((fam.D.pair k).same_image true).symm
    · change pairArcIndex A fam.D.pair (k, true) = i at hside
      dsimp only [pairArcIndex] at hside
      refine ⟨(fam.D.pair k).secondDisc, (fam.D.pair k).secondPoint true, ?_, ?_⟩
      · by_cases hij : (fam.D.pair k).secondDisc = i
        · right; intro hEq
          have hpair : (fam.D.pair k).endpoint true true = (fam.D.pair k).endpoint false true :=
            Prod.ext (hside.trans hij.symm) hEq
          have := fam.D.endpoint_inj (a₁ := (k, true, true)) (a₂ := (k, false, true)) hpair
          cases this
        · left; exact hij
      · subst hside; exact (fam.D.pair k).same_image true
  have hf_inj : Function.Injective f := fun ⟨⟨k₁, b₁⟩, h₁⟩ ⟨⟨k₂, b₂⟩, h₂⟩ hEq => by
    have hp1 : ((fam.D.pair k₁).endpoint b₁ true).1 = i := by cases b₁ <;> exact h₁
    have hp2 : ((fam.D.pair k₂).endpoint b₂ true).1 = i := by cases b₂ <;> exact h₂
    have hpair : (fam.D.pair k₁).endpoint b₁ true = (fam.D.pair k₂).endpoint b₂ true :=
      Prod.ext (hp1.trans hp2.symm) hEq
    have h := fam.D.endpoint_inj (a₁ := (k₁, b₁, true)) (a₂ := (k₂, b₂, true)) hpair
    exact Subtype.ext (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
  have : Finite {x : ClosedD2 // x ∈ {x : ClosedD2 | ∃ (j : ι) (y : ClosedD2), (j ≠ i ∨ x ≠ y) ∧
      (A.F i).core x = (A.F j).core y}} := hfin_pts.to_subtype
  have hfin_a : Finite {a : fam.D.κ × Bool // a ∈ {a : fam.D.κ × Bool | pairArcIndex A fam.D.pair a = i}} :=
    Finite.of_injective (fun a => (⟨f ⟨a.1, a.2⟩, hf_mem ⟨a.1, a.2⟩⟩ :
      {x : ClosedD2 // x ∈ {x : ClosedD2 | ∃ (j : ι) (y : ClosedD2), (j ≠ i ∨ x ≠ y) ∧
        (A.F i).core x = (A.F j).core y}}))
      (fun a₁ a₂ h => Subtype.ext (congrArg Subtype.val (hf_inj (congrArg Subtype.val h))))
  exact Set.finite_coe_iff.mp hfin_a

/-- Every point `y ∈ Metric.thickening r_e parabLensBdry4D` has `|y 0| < r_e`, `|y 1| < 1 + r_e`, `|y 3| < r_e`. -/
lemma thickening_parabLensBdry4D_coord_bounds {r_e : ℝ} {y : Euc4}
    (hy : y ∈ Metric.thickening r_e parabLensBdry4D) :
    |y 0| < r_e ∧ |y 1| < 1 + r_e ∧ |y 3| < r_e := by
  obtain ⟨q, hq, hdist⟩ := Metric.mem_thickening_iff.mp hy
  have hq0 : q 0 = 0 := hq.1
  have hq3 : q 3 = 0 := hq.2.1
  have hq1 : |q 1| ≤ 1 := hq.2.2.1
  have hd : ∀ j : Fin 4, |y j - q j| < r_e := fun j =>
    (show |y j - q j| ≤ dist y q by
      rw [dist_eq_norm]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - q) j).trans_lt hdist
  refine ⟨by simpa [hq0] using hd 0, ?_, by simpa [hq3] using hd 3⟩
  have h1 := hd 1
  have htri : |y 1| ≤ |y 1 - q 1| + |q 1| := by simpa [sub_add_cancel] using abs_add_le (y 1 - q 1) (q 1)
  linarith only [htri, h1, hq1]

/-- Exact evaluation of `fam.Φ_col k` on `parabSheetF` / `parabSheetG` in `close2StripDiffeo` coordinates. -/
lemma close2_strip_sheet_eq (fam : Close2CollarCornerFamily A) (k : fam.D.κ) (side : Bool)
    {w : Euc 2} (hw0 : |4 * w 0| ≤ 1 + fam.ρ_c k / 4) (hw1 : |w 1| < fam.ρ_c k / 4) :
    fam.Φ_col k (if side then
        parabSheetF (WithLp.toLp 2 ![4 * w 0, if fam.b k then -w 1 else w 1])
      else
        parabSheetG (WithLp.toLp 2 ![w 1, 4 * w 0])) =
      (A.F (pairArcIndex A fam.D.pair (k, side))).extMap
        (euc2ProdToEuc4 (close2StripDiffeo fam k side w, 0)) := by
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte, pairArcIndex]
    rw [fam.hΦ_G k (w 1) (4 * w 0) hw0 hw1]
    unfold Stage3DiscWhitneyArcs_A4.secondStripMap Stage3DiscWhitneyArcs_A4.secondStripBase
      stage3StripBaseLift
    simp only [Function.comp_apply]
    congr 1; ext i; fin_cases i
    · change fam.D.stripMap k false (stage3ArcAffine (fam.D.stripY k false) true (WithLp.toLp 2 ![w 1, 4 * w 0])) 0 =
        close2StripDiffeo fam k false w 0
      rw [close2StripDiffeo_apply]
      exact congrArg (fun p : Euc 2 => p 0) (congrArg (fam.D.stripMap k false)
        (by ext j; fin_cases j <;> simp [stage3ArcAffine, mkEuc2]))
    · change fam.D.stripMap k false (stage3ArcAffine (fam.D.stripY k false) true (WithLp.toLp 2 ![w 1, 4 * w 0])) 1 =
        close2StripDiffeo fam k false w 1
      rw [close2StripDiffeo_apply]
      exact congrArg (fun p : Euc 2 => p 1) (congrArg (fam.D.stripMap k false)
        (by ext j; fin_cases j <;> simp [stage3ArcAffine, mkEuc2]))
    · rfl
    · rfl
  · simp only [↓reduceIte, pairArcIndex]
    have ht_lt : |if fam.b k then -w 1 else w 1| < fam.ρ_c k / 4 := by
      cases fam.b k <;> simpa using hw1
    rw [fam.hΦ_F k (4 * w 0) (if fam.b k then -w 1 else w 1) hw0 ht_lt]
    unfold Stage3DiscWhitneyArcs_A4.orientedFirstStripMap Stage3DiscWhitneyArcs_A4.firstStripMap
      Stage3DiscWhitneyArcs_A4.firstStripBase stage3StripBaseLift
    simp only [Function.comp_apply]
    congr 1; ext i; fin_cases i
    · change fam.D.stripMap k true (stage3ArcAffine (fam.D.stripY k true) false
          (flipEuc2 (fam.b k) (WithLp.toLp 2 ![4 * w 0, if fam.b k then -w 1 else w 1]))) 0 =
        close2StripDiffeo fam k true w 0
      rw [close2StripDiffeo_apply]
      exact congrArg (fun p : Euc 2 => p 0) (congrArg (fam.D.stripMap k true)
        (by cases fam.b k <;> ext j <;> fin_cases j <;> simp [stage3ArcAffine, flipEuc2, mkEuc2]))
    · change fam.D.stripMap k true (stage3ArcAffine (fam.D.stripY k true) false
          (flipEuc2 (fam.b k) (WithLp.toLp 2 ![4 * w 0, if fam.b k then -w 1 else w 1]))) 1 =
        close2StripDiffeo fam k true w 1
      rw [close2StripDiffeo_apply]
      exact congrArg (fun p : Euc 2 => p 1) (congrArg (fam.D.stripMap k true)
        (by cases fam.b k <;> ext j <;> fin_cases j <;> simp [stage3ArcAffine, flipEuc2, mkEuc2]))
    · rfl
    · rfl

/-- On the compact closure of `close2StripOpenBox fam k side`, `(A.F i).core` is INJECTIVE! -/
lemma close2_core_injOn_stripClosedBox (fam : Close2CollarCornerFamily A) (k : fam.D.κ) (side : Bool) :
    let i := pairArcIndex A fam.D.pair (k, side)
    let S_cl : Set (Euc 2) := close2StripDiffeo fam k side ''
      {w : Euc 2 | |w 0| ≤ 1 / 4 + fam.D.stripMargin k side / 2 ∧ |w 1| ≤ fam.D.stripMargin k side / 2}
    ∀ u₁ u₂ : ClosedD2, u₁.1 ∈ S_cl → u₂.1 ∈ S_cl → (A.F i).core u₁ = (A.F i).core u₂ → u₁ = u₂ := by
  intro i S_cl u₁ u₂ hu₁ hu₂ hEq
  by_contra hne
  obtain ⟨l, s, hcas⟩ := fam.D.covers i i u₁ u₂ (fun h => hne (Prod.mk.inj h).2) hEq
  -- Both `(i, u₁)` and `(i, u₂)` are endpoints of pair `l` on OPPOSITE sides (`true` vs `false`)!
  have hmem_side : ∀ (b' : Bool) (u : ClosedD2), u.1 ∈ S_cl →
      (fam.D.pair l).endpoint b' s = (i, u) → (l, b') = (k, side) := by
    intro b' u hu hpt
    have hidx : pairArcIndex A fam.D.pair (l, b') = i := by
      have := congrArg Prod.fst hpt; cases b' <;> exact this
    rcases hu with ⟨w, ⟨_, hw1⟩, hwu⟩
    have hu_end : u.1 = fam.D.stripMap l b' (WithLp.toLp 2 ![(if s then 1 / 4 else -(1 / 4) : ℝ), fam.D.stripY l b']) := by
      have h2 := congrArg Prod.snd hpt
      rw [← congrArg Subtype.val h2]
      cases s
      · exact (fam.D.stripLo l b').symm
      · exact (fam.D.stripHi l b').symm
    rw [close2StripDiffeo_apply] at hwu
    rw [← hwu, fam.D.stripMap_same k l side b' hidx.symm] at hu_end
    have hinj := (fam.D.stripMap l b').injective hu_end
    have hy := congrArg (fun p : Euc 2 => p 1) hinj
    change fam.D.stripY k side + w 1 = fam.D.stripY l b' at hy
    by_contra hne'
    have hsep := fam.D.stripSep k l side b' (Ne.symm hne') hidx.symm
    have hdiff : |fam.D.stripY k side - fam.D.stripY l b'| = |w 1| := by
      rw [show fam.D.stripY k side - fam.D.stripY l b' = -(w 1) by linarith only [hy], abs_neg]
    linarith only [hsep, hdiff, hw1, fam.D.stripMargin_pos k side]
  rcases hcas with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hA := hmem_side true u₁ hu₁ h1
    have hB := hmem_side false u₂ hu₂ h2
    have := hA.trans hB.symm; cases this
  · have hA := hmem_side true u₂ hu₂ h1
    have hB := hmem_side false u₁ hu₁ h2
    have := hA.trans hB.symm; cases this

/-- **Exact Collar-Preimage Decomposition Lemma**:
For EVERY disc `i`, `u : ClosedD2`, and Whitney pair `k`, `(A.F i).core u ∈ Set.range (fam.item k).outerCollar.collarMap`
IF AND ONLY IF there exists `side : Bool` with `pairArcIndex A fam.D.pair (k, side) = i` and
`u.1 ∈ close2StripOpenBox fam k side` (and in fact `(A.F i).core u` lies in the image of `close2OuterCollarBox ∩ sheet`)! -/
lemma close2_core_in_collar_iff (fam : Close2CollarCornerFamily A) (i : ι) (u : ClosedD2) (k : fam.D.κ) :
    (A.F i).core u ∈ Set.range (fam.item k).outerCollar.collarMap ↔
      ∃ side : Bool, pairArcIndex A fam.D.pair (k, side) = i ∧
        u.1 ∈ close2StripOpenBox fam k side ∧
        (A.F i).core u ∈ Set.range (fam.item k).outerCollar.collarMap := by
  constructor
  · intro hmem
    rcases hmem with ⟨p, hp⟩
    set x : Euc4 := handleToEuc4 p.1
    have hx_dom : x ∈ close2CollarDomain := outerCollarAnnulus_mem_close2CollarDomain p
    have hcol_eq : (fam.item k).collarExt x = (A.F i).core u := ((fam.item k).collarExt_eq p).trans hp
    have hobs : (fam.item k).collarExt x ∈ stage3WhitneyObstacle P A.F := by
      rw [hcol_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨i, u, rfl⟩)
    have hsh := ((fam.item k).collarExt_obstacle_iff x hx_dom).mp hobs
    have hr_pos := (fam.item k).hr_e_pos
    have hr_le := (fam.item k).hr_e_le
    have hth := close2CollarEmbed_mem_thickening hr_pos hr_le hx_dom
    obtain ⟨hy0, hy1, hy3⟩ := thickening_parabLensBdry4D_coord_bounds hth
    have hr_ρ : (fam.item k).r_e < fam.ρ_c k / 4 := by
      have h1 := (fam.item k).hr_e_lt_corner
      have h2 := (fam.item k).hε_c_ρ
      linarith only [h1, h2, (fam.hρ k).1]
    have hr_sr : (fam.item k).r_e < fam.D.stripRadius k / 4 := by
      have h1 := (fam.item k).hr_e_lt_corner
      have h2 := (fam.item k).hε_c_strip
      linarith only [h1, h2, fam.D.stripRadius_pos k]
    have hsr_m : ∀ b' : Bool, fam.D.stripRadius k ≤ fam.D.stripMargin k b' := fun b' => by
      cases b'
      · exact (min_le_right _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
    -- Helper: if `(A.F i).core u = (A.F (pairArcIndex (k, b₀))).core u'` with `u' ∈ close2StripOpenBox fam k b₀`,
    -- then EITHER `(i, u) = (pairArcIndex (k, b₀), u')` OR it is a double point of pair `k` so `(i, u)` lands in `!b₀`!
    have hresolve : ∀ (b₀ : Bool) (u' : ClosedD2), u'.1 ∈ close2StripOpenBox fam k b₀ →
        (A.F i).core u = (A.F (pairArcIndex A fam.D.pair (k, b₀))).core u' →
        ∃ side : Bool, pairArcIndex A fam.D.pair (k, side) = i ∧ u.1 ∈ close2StripOpenBox fam k side := by
      intro b₀ u' hu' hcore_eq
      set j := pairArcIndex A fam.D.pair (k, b₀)
      by_cases hEq_iu : (i, u) = (j, u')
      · refine ⟨b₀, (Prod.mk.inj hEq_iu).1.symm, ?_⟩
        rw [(Prod.mk.inj hEq_iu).2]; exact hu'
      · obtain ⟨l, s, hcas⟩ := fam.D.covers i j u u' hEq_iu hcore_eq
        -- `u'` is an endpoint of `l` AND lies in `close2StripOpenBox fam k b₀`, forcing `(l, b') = (k, b₀)`!
        have hloc : ∀ (b' : Bool), (fam.D.pair l).endpoint b' s = (j, u') → (l, b') = (k, b₀) := fun b' hpt => by
          have hidx : pairArcIndex A fam.D.pair (l, b') = j := by
            have := congrArg Prod.fst hpt; cases b' <;> exact this
          rcases hu' with ⟨w, ⟨_, hw1⟩, hwu⟩
          have hu_end : u'.1 = fam.D.stripMap l b' (WithLp.toLp 2 ![(if s then 1 / 4 else -(1 / 4) : ℝ), fam.D.stripY l b']) := by
            have h2 := congrArg Prod.snd hpt
            rw [← congrArg Subtype.val h2]
            cases s; exact (fam.D.stripLo l b').symm; exact (fam.D.stripHi l b').symm
          rw [close2StripDiffeo_apply] at hwu
          rw [← hwu, fam.D.stripMap_same k l b₀ b' hidx.symm] at hu_end
          have hinj := (fam.D.stripMap l b').injective hu_end
          have hy := congrArg (fun q : Euc 2 => q 1) hinj
          change fam.D.stripY k b₀ + w 1 = fam.D.stripY l b' at hy
          by_contra hne'
          have hsep := fam.D.stripSep k l b₀ b' (Ne.symm hne') hidx.symm
          have hdiff : |fam.D.stripY k b₀ - fam.D.stripY l b'| = |w 1| := by
            rw [show fam.D.stripY k b₀ - fam.D.stripY l b' = -(w 1) by linarith only [hy], abs_neg]
          linarith only [hsep, hdiff, hw1, fam.D.stripMargin_pos k b₀]
        have hpt_in_box : ∀ (b₁ : Bool),
            (((fam.D.pair k).endpoint b₁ s).2 : Euc 2) ∈ close2StripOpenBox fam k b₁ := fun b₁ => by
          refine ⟨mkEuc2 (if s then 1 / 4 else -(1 / 4)) 0, ⟨?_, ?_⟩, ?_⟩
          · change |if s then (1 / 4 : ℝ) else -(1 / 4)| < 1 / 4 + fam.D.stripMargin k b₁ / 2
            cases s <;> norm_num <;> linarith [fam.D.stripMargin_pos k b₁]
          · change |(0 : ℝ)| < fam.D.stripMargin k b₁ / 2
            rw [abs_zero]; linarith [fam.D.stripMargin_pos k b₁]
          · rw [close2StripDiffeo_apply]
            have harg : mkEuc2 ((mkEuc2 (if s then 1 / 4 else -(1 / 4)) 0) 0)
                  (fam.D.stripY k b₁ + (mkEuc2 (if s then 1 / 4 else -(1 / 4)) 0) 1) =
                WithLp.toLp 2 ![(if s then 1 / 4 else -(1 / 4) : ℝ), fam.D.stripY k b₁] := by
              ext r; fin_cases r <;> simp [mkEuc2]
            rw [harg]; cases s; exact fam.D.stripLo k b₁; exact fam.D.stripHi k b₁
        rcases hcas with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hl := hloc false h2
          have hlk : l = k := (Prod.mk.inj hl).1
          subst hlk
          refine ⟨true, (Prod.mk.inj h1).1, ?_⟩
          have hu_eq : u = ((fam.D.pair l).endpoint true s).2 := (Prod.mk.inj h1).2.symm
          rw [hu_eq]; exact hpt_in_box true
        · have hl := hloc true h1
          have hlk : l = k := (Prod.mk.inj hl).1
          subst hlk
          refine ⟨false, (Prod.mk.inj h2).1, ?_⟩
          have hu_eq : u = ((fam.D.pair l).endpoint false s).2 := (Prod.mk.inj h2).2.symm
          rw [hu_eq]; exact hpt_in_box false
    rcases hsh with ⟨qF, hqF⟩ | ⟨qG, hqG⟩
    · set s := close2CollarEmbed (fam.item k).r_e x 1
      set t := close2CollarEmbed (fam.item k).r_e x 3
      have hqF1 : qF 0 = s := by have := congrArg (fun p : Euc4 => p 1) hqF; simpa [s, parabSheetF] using this
      have hqF3 : qF 1 = t := by have := congrArg (fun p : Euc4 => p 3) hqF; simpa [t, parabSheetF] using this
      have hce_eq : close2CollarEmbed (fam.item k).r_e x = parabSheetF (WithLp.toLp 2 ![s, t]) := by
        rw [← hqF]; congr 1; ext j; fin_cases j <;> simp [hqF1, hqF3]
      let w : Euc 2 := mkEuc2 (s / 4) (if fam.b k then -t else t)
      have hw0 : |w 0| < 1 / 4 + fam.D.stripMargin k true / 2 := by
        change |s / 4| < _; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith only [hy1, hr_sr, hsr_m true, fam.D.stripRadius_pos k]
      have hw1 : |w 1| < fam.D.stripMargin k true / 2 := by
        change |if fam.b k then -t else t| < _
        have : |if fam.b k then -t else t| = |t| := by cases fam.b k <;> simp
        rw [this]; linarith only [hy3, hr_sr, hsr_m true, fam.D.stripRadius_pos k]
      have hbox_mem : close2StripDiffeo fam k true w ∈ close2StripOpenBox fam k true :=
        ⟨w, ⟨hw0, hw1⟩, rfl⟩
      let u' : ClosedD2 := ⟨close2StripDiffeo fam k true w,
        ball_subset_closedBall (close2StripOpenBox_subset_openD2 fam k true hbox_mem)⟩
      have hcol_u' : (fam.item k).collarExt x = (A.F (pairArcIndex A fam.D.pair (k, true))).core u' := by
        rw [(fam.item k).collarExt_def x, hce_eq, topTwistDiffeo_fixes_parabSheetF]
        have h4w0 : 4 * w 0 = s := by change 4 * (s / 4) = s; ring
        have hw1_fl : (if fam.b k then -w 1 else w 1) = t := by
          change (if fam.b k then -(if fam.b k then -t else t) else (if fam.b k then -t else t)) = t
          cases fam.b k <;> simp
        have hEq := close2_strip_sheet_eq fam k true (w := w)
          (by rw [h4w0]; linarith only [hy1, hr_ρ])
          (by
            have : |w 1| = |t| := by change |if fam.b k then -t else t| = |t|; cases fam.b k <;> simp
            rw [this]; linarith only [hy3, hr_ρ])
        simp only [↓reduceIte] at hEq
        rw [h4w0, hw1_fl] at hEq
        rw [hEq]
        exact (A.F (pairArcIndex A fam.D.pair (k, true))).extMap_eq (u', ⟨0, mem_closedBall_self zero_le_one⟩)
      obtain ⟨side, hside, hbox'⟩ := hresolve true u' hbox_mem (hcol_eq.symm.trans hcol_u')
      exact ⟨side, hside, hbox', ⟨p, hp⟩⟩
    · set t := close2CollarEmbed (fam.item k).r_e x 0
      set s := close2CollarEmbed (fam.item k).r_e x 1
      have hqG0 : qG 0 = t := by have := congrArg (fun p : Euc4 => p 0) hqG; simpa [t, parabSheetG] using this
      have hqG1 : qG 1 = s := by have := congrArg (fun p : Euc4 => p 1) hqG; simpa [s, parabSheetG] using this
      have hce_eq : close2CollarEmbed (fam.item k).r_e x = parabSheetG (WithLp.toLp 2 ![t, s]) := by
        rw [← hqG]; congr 1; ext j; fin_cases j <;> simp [hqG0, hqG1]
      let w : Euc 2 := mkEuc2 (s / 4) t
      have hw0 : |w 0| < 1 / 4 + fam.D.stripMargin k false / 2 := by
        change |s / 4| < _; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith only [hy1, hr_sr, hsr_m false, fam.D.stripRadius_pos k]
      have hw1 : |w 1| < fam.D.stripMargin k false / 2 := by
        change |t| < _; linarith only [hy0, hr_sr, hsr_m false, fam.D.stripRadius_pos k]
      have hbox_mem : close2StripDiffeo fam k false w ∈ close2StripOpenBox fam k false :=
        ⟨w, ⟨hw0, hw1⟩, rfl⟩
      let u' : ClosedD2 := ⟨close2StripDiffeo fam k false w,
        ball_subset_closedBall (close2StripOpenBox_subset_openD2 fam k false hbox_mem)⟩
      have hcol_u' : (fam.item k).collarExt x = (A.F (pairArcIndex A fam.D.pair (k, false))).core u' := by
        rw [(fam.item k).collarExt_def x, hce_eq, topTwistDiffeo_fixes_parabSheetG]
        have h4w0 : 4 * w 0 = s := by change 4 * (s / 4) = s; ring
        have hw1_eq : w 1 = t := rfl
        have hEq := close2_strip_sheet_eq fam k false (w := w)
          (by rw [h4w0]; linarith only [hy1, hr_ρ])
          (by rw [hw1_eq]; linarith only [hy0, hr_ρ])
        simp only [Bool.false_eq_true, ↓reduceIte] at hEq
        rw [h4w0, hw1_eq] at hEq
        rw [hEq]
        exact (A.F (pairArcIndex A fam.D.pair (k, false))).extMap_eq (u', ⟨0, mem_closedBall_self zero_le_one⟩)
      obtain ⟨side, hside, hbox'⟩ := hresolve false u' hbox_mem (hcol_eq.symm.trans hcol_u')
      exact ⟨side, hside, hbox', ⟨p, hp⟩⟩
  · rintro ⟨_, _, _, hmem⟩; exact hmem

/-- Complete per-strip polar normal patch bundle for a single strip `(k, side)` on disc `i`. -/
structure Close2StripPatch (fam : Close2CollarCornerFamily A) (k : fam.D.κ) (side : Bool) where
  C_disc : Set (Euc 2)
  K_supp : Set (Euc 2)
  σ : ℝ
  hσ : σ = 1 ∨ σ = -1
  G_arc : Euc4 → Euc4
  γ_disc : Euc 2 → Euc4
  c₀ : ℝ
  K_lip : ℝ
  hc₀_pos : 0 < c₀
  hK_lip_pos : 0 < K_lip
  hC_cpt : IsCompact C_disc
  hC_sub_box : C_disc ⊆ close2StripOpenBox fam k side
  hK_cpt : IsCompact K_supp
  hK_sub_box : K_supp ⊆ close2StripOpenBox fam k side
  hG_cd : ContDiff ℝ ∞ G_arc
  hG_core : ∀ u : Euc 2, G_arc (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0)
  hG_off : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∉ K_supp → G_arc z = z
  hG_inj : Set.InjOn G_arc {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 3 * c₀}
  hG_bij : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).2‖ < 3 * c₀ → Function.Bijective (fderiv ℝ G_arc z)
  hG_stay_box : ∀ u ∈ K_supp, ∀ v : Euc 2, ‖v‖ < 3 * c₀ →
    (euc4ToEuc2Prod (G_arc (euc2ProdToEuc4 (u, v)))).1 ∈ close2StripOpenBox fam k side
  hG_lip : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).2‖ ≤ 2 * c₀ →
    ‖G_arc z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)‖ ≤ K_lip * ‖(euc4ToEuc2Prod z).2‖
  hCol_in_intC : ∀ u : ClosedD2, u.1 ∈ close2StripOpenBox fam k side →
    (A.F (pairArcIndex A fam.D.pair (k, side))).core u ∈ Set.range (fam.item k).outerCollar.collarMap →
    u.1 ∈ interior C_disc
  hγ_mem : ∀ u ∈ C_disc, γ_disc u ∈ close2CollarDomain ∧
    γ_disc u ∈ (if side then close2SheetF else close2SheetG)
  hγ_box_iff : ∀ u : ClosedD2, u.1 ∈ C_disc →
    (γ_disc u.1 ∈ close2OuterCollarBox ↔
      (A.F (pairArcIndex A fam.D.pair (k, side))).core u ∈ Set.range (fam.item k).outerCollar.collarMap)
  hPolar_dom : ∀ u ∈ C_disc, ∀ v : Euc 2, ‖v‖ ≤ 2 * c₀ →
    close2PolarFrame (!side) (γ_disc u) (mkEuc2 (v 0) (σ * v 1)) ∈ close2CollarDomain
  hPolar_eq : ∀ u ∈ C_disc, ∀ v : Euc 2, ‖v‖ ≤ 2 * c₀ →
    (A.F (pairArcIndex A fam.D.pair (k, side))).extMap (G_arc (euc2ProdToEuc4 (u, v))) =
      (fam.item k).collarExt (close2PolarFrame (!side) (γ_disc u) (mkEuc2 (v 0) (σ * v 1)))
  hPolar_inj : Set.InjOn
    (fun z : Euc4 => (A.F (pairArcIndex A fam.D.pair (k, side))).extMap (G_arc z))
    {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ C_disc ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 2 * c₀}

omit [SecondCountableTopology M] in
/-- Helper: smoothness and `fderiv` bijectivity of a local inverse of a smooth regular map `Φ : Euc4 → M`. -/
private lemma contMDiffOn_openPartialHomeomorph_of_injOn_bijective_fderiv
    {Φ : Euc4 → M} {U : Set Euc4} (hU : IsOpen U)
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ U)
    (hΦ_inj : Set.InjOn Φ U)
    (hΦ_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)) :
    ∃ e : OpenPartialHomeomorph M Euc4,
      e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M ∧
      e.source = Φ '' U ∧ e.target = U ∧
      (∀ z ∈ U, e.symm z = Φ z) ∧ (∀ z ∈ U, e (Φ z) = z) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source := by
  obtain ⟨e, he_max, he_src, he_tgt, he_symm, he_apply⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv hU hΦ_sm hΦ_inj hΦ_bij
  have he_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas he_max
  exact ⟨e, he_max, he_src, he_tgt, he_symm, he_apply, he_sm⟩

/-- Compactness tube lemma for `C × {0}` inside an open `W ⊆ (Euc 2) × (Euc 2)`. -/
private lemma exists_open_tube_around_compact_zero
    {C U : Set (Euc 2)} {W : Set (Euc 2 × Euc 2)}
    (hC_cpt : IsCompact C) (hC_ne : C.Nonempty) (hU_open : IsOpen U) (hW_open : IsOpen W)
    (hCU : C ⊆ U) (hCW : ∀ w ∈ C, (w, (0 : Euc 2)) ∈ W) :
    ∃ (V : Set (Euc 2)) (r_loc : ℝ), IsOpen V ∧ C ⊆ V ∧ V ⊆ U ∧ 0 < r_loc ∧
      ∀ w ∈ V, ∀ v : Euc 2, ‖v‖ < r_loc → (w, v) ∈ W := by
  classical
  have hUW_open : IsOpen ((U ×ˢ Set.univ) ∩ W) := (hU_open.prod isOpen_univ).inter hW_open
  have hcov : ∀ w ∈ C, ∃ r > 0, Metric.ball w r ×ˢ Metric.ball (0 : Euc 2) r ⊆ (U ×ˢ Set.univ) ∩ W := fun w hw => by
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hUW_open (w, 0) ⟨⟨hCU hw, mem_univ _⟩, hCW w hw⟩
    refine ⟨r, hr, fun p hp => hb ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hp.1) (Metric.mem_ball.mp hp.2)
  choose r_pt hr_pos hr_sub using hcov
  obtain ⟨fin, hfin⟩ := hC_cpt.elim_finite_subcover
    (fun w : C => Metric.ball w.1 (r_pt w.1 w.2)) (fun _ => Metric.isOpen_ball)
    (fun w hw => mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hr_pos w hw)⟩)
  obtain ⟨w0, hw0⟩ := hC_ne
  have hne : fin.Nonempty := by
    obtain ⟨q, hq, _⟩ := mem_iUnion₂.mp (hfin hw0)
    exact ⟨q, hq⟩
  let V := ⋃ q ∈ fin, Metric.ball q.1 (r_pt q.1 q.2)
  let r_loc := fin.inf' hne (fun q => r_pt q.1 q.2)
  refine ⟨V, r_loc, isOpen_biUnion fun _ _ => Metric.isOpen_ball, hfin, ?_,
    (Finset.lt_inf'_iff hne).mpr fun q _ => hr_pos q.1 q.2, ?_⟩
  · intro w hw
    obtain ⟨q, hq, hwq⟩ := mem_iUnion₂.mp hw
    have hp : (w, (0 : Euc 2)) ∈ Metric.ball q.1 (r_pt q.1 q.2) ×ˢ Metric.ball (0 : Euc 2) (r_pt q.1 q.2) :=
      ⟨hwq, Metric.mem_ball_self (hr_pos q.1 q.2)⟩
    exact (hr_sub q.1 q.2 hp).1.1
  · intro w hw v hv
    obtain ⟨q, hq, hwq⟩ := mem_iUnion₂.mp hw
    have hle : r_loc ≤ r_pt q.1 q.2 := Finset.inf'_le (fun q => r_pt q.1 q.2) hq
    have hp : (w, v) ∈ Metric.ball q.1 (r_pt q.1 q.2) ×ˢ Metric.ball (0 : Euc 2) (r_pt q.1 q.2) :=
      ⟨hwq, mem_ball_zero_iff.mpr (hv.trans_le hle)⟩
    exact (hr_sub q.1 q.2 hp).2

/-- Internal setup bundle for `exists_close2StripPatch`, isolating chart and neighborhood
construction to keep each declaration fast and well below default heartbeats. -/
private structure Close2StripLocalSetup (fam : Close2CollarCornerFamily A) (k : fam.D.κ) (side : Bool) where
  B_cl : Set (Euc 2)
  B_op : Set (Euc 2)
  hB_cl_def : B_cl = {w : Euc 2 | |w 0| ≤ 1 / 4 + fam.D.stripMargin k side / 2 ∧ |w 1| ≤ fam.D.stripMargin k side / 2}
  hB_op_def : B_op = {w : Euc 2 | |w 0| < 1 / 4 + fam.D.stripMargin k side / 2 ∧ |w 1| < fam.D.stripMargin k side / 2}
  hB_op_open : IsOpen B_op
  Ω_F : Set Euc4
  hΩF_inj : Set.InjOn (A.F (pairArcIndex A fam.D.pair (k, side))).extMap Ω_F
  e_Fi : OpenPartialHomeomorph M Euc4
  heFi_max : e_Fi ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M
  heFi_src : e_Fi.source = (A.F (pairArcIndex A fam.D.pair (k, side))).extMap '' Ω_F
  heFi_tgt : e_Fi.target = Ω_F
  heFi_symm : ∀ z ∈ Ω_F, e_Fi.symm z = (A.F (pairArcIndex A fam.D.pair (k, side))).extMap z
  heFi_apply : ∀ z ∈ Ω_F, e_Fi ((A.F (pairArcIndex A fam.D.pair (k, side))).extMap z) = z
  heFi_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e_Fi e_Fi.source
  hB_in_ΩF : ∀ w ∈ B_op, euc2ProdToEuc4 (close2StripDiffeo fam k side w, 0) ∈ Ω_F
  e_ce : OpenPartialHomeomorph Euc4 Euc4
  hece_src : e_ce.source = close2CollarEmbed (fam.item k).r_e '' close2CollarDomain
  hece_tgt : e_ce.target = close2CollarDomain
  hece_apply : ∀ z ∈ close2CollarDomain, e_ce (close2CollarEmbed (fam.item k).r_e z) = z
  sheetOfW : Euc 2 → Euc4
  hsheet_def : sheetOfW = fun w =>
    if side then parabSheetF (WithLp.toLp 2 ![4 * w 0, if fam.b k then -w 1 else w 1])
    else parabSheetG (WithLp.toLp 2 ![w 1, 4 * w 0])
  U_w : Set (Euc 2)
  hUw_open : IsOpen U_w
  hUw_Bop : ∀ w ∈ U_w, w ∈ B_op
  γ_w : Euc 2 → Euc4
  hγw_def : γ_w = fun w => e_ce (sheetOfW w)
  hγw_cd : ContDiffOn ℝ ∞ γ_w U_w
  hγw_dom : ∀ w ∈ U_w, γ_w w ∈ close2CollarDomain
  hγw_sheet : ∀ w ∈ U_w, γ_w w ∈ (if !side then close2SheetG else close2SheetF)
  hγw_col_eq : ∀ w ∈ U_w, (fam.item k).collarExt (γ_w w) =
    (A.F (pairArcIndex A fam.D.pair (k, side))).extMap (euc2ProdToEuc4 (close2StripDiffeo fam k side w, 0))
  R_w : Set (Euc 2)
  hRw_eq : R_w = {w : Euc 2 | ∃ x ∈ close2OuterCollarBox ∩ (if side then close2SheetF else close2SheetG),
    close2CollarEmbed (fam.item k).r_e x = sheetOfW w}
  hRw_sub_Uw : R_w ⊆ U_w
  C_w : Set (Euc 2)
  w_c : Euc 2
  hCw_cpt : IsCompact C_w
  hCw_conv : Convex ℝ C_w
  hwc_Cw : w_c ∈ C_w
  hCw_sub_Uw : C_w ⊆ U_w
  hRw_int_Cw : R_w ⊆ interior C_w
  M_open : Set Euc4
  hM_open_def : M_open = close2CollarDomain ∩ (fam.item k).collarExt ⁻¹' e_Fi.source
  hM_open : IsOpen M_open
  PolW : Euc 2 × Euc 2 → Euc4
  hPolW_def : PolW = fun p => close2PolarFrame (!side) (γ_w p.1) p.2
  hPolW_cd : ContDiffOn ℝ ∞ PolW (U_w ×ˢ Set.univ)
  V_w : Set (Euc 2)
  r_loc : ℝ
  hVw_open : IsOpen V_w
  hCw_Vw : C_w ⊆ V_w
  hVw_Uw : V_w ⊆ U_w
  hr_loc_pos : 0 < r_loc
  hVw_maps_M : ∀ w ∈ V_w, ∀ v : Euc 2, ‖v‖ < r_loc → PolW (w, v) ∈ M_open

private lemma exists_close2StripLocalSetup (fam : Close2CollarCornerFamily A) (k : fam.D.κ) (side : Bool) :
    Nonempty (Close2StripLocalSetup fam k side) := by
  classical
  set i := pairArcIndex A fam.D.pair (k, side)
  let φ : Euc 2 ≃ₜ Euc 2 := close2StripDiffeo fam k side
  let B_cl : Set (Euc 2) := {w : Euc 2 | |w 0| ≤ 1 / 4 + fam.D.stripMargin k side / 2 ∧
    |w 1| ≤ fam.D.stripMargin k side / 2}
  let B_op : Set (Euc 2) := {w : Euc 2 | |w 0| < 1 / 4 + fam.D.stripMargin k side / 2 ∧
    |w 1| < fam.D.stripMargin k side / 2}
  have hB_op_open : IsOpen B_op :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
  have hB_cl_cpt : IsCompact B_cl := by
    have hEq : B_cl = (fun p : ℝ × ℝ => mkEuc2 p.1 p.2) ''
        (Set.Icc (-(1 / 4 + fam.D.stripMargin k side / 2)) (1 / 4 + fam.D.stripMargin k side / 2) ×ˢ
         Set.Icc (-(fam.D.stripMargin k side / 2)) (fam.D.stripMargin k side / 2)) := by
      ext w; simp only [B_cl, mem_ofPred_eq, mem_image, mem_prod, mem_Icc, abs_le]
      constructor
      · intro hw; exact ⟨(w 0, w 1), hw, by ext r; fin_cases r <;> rfl⟩
      · rintro ⟨⟨x, y⟩, hxy, rfl⟩; exact hxy
    rw [hEq]
    have hcont : Continuous (fun p : ℝ × ℝ => mkEuc2 p.1 p.2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => by
        fin_cases j; exact continuous_fst; exact continuous_snd)
    exact (isCompact_Icc.prod isCompact_Icc).image hcont
  let S_cl : Set (Euc 2) := φ '' B_cl
  have hS_cl_sub_open : S_cl ⊆ OpenD2 := by
    rintro _ ⟨w, ⟨hw0, hw1⟩, rfl⟩
    rw [close2StripDiffeo_apply]
    have hm := fam.D.stripMargin_pos k side
    exact (fam.D.stripRect k side _
      (by change |w 0| ≤ _; linarith only [hw0, hm])
      (by change |fam.D.stripY k side + w 1 - fam.D.stripY k side| ≤ _; rw [add_sub_cancel_left]; linarith only [hw1, hm])).1
  let K_F : Set Euc4 := (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) '' S_cl
  have hKF_cpt : IsCompact K_F :=
    (hB_cl_cpt.image φ.continuous).image
      (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))
  have hKF_inj : Set.InjOn (A.F i).extMap K_F := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hEq
    let d₁ : ClosedD2 := ⟨u₁, ball_subset_closedBall (hS_cl_sub_open hu₁)⟩
    let d₂ : ClosedD2 := ⟨u₂, ball_subset_closedBall (hS_cl_sub_open hu₂)⟩
    have hc : (A.F i).core d₁ = (A.F i).core d₂ := by
      have h1 := (A.F i).extMap_eq (d₁, ⟨0, mem_closedBall_self zero_le_one⟩)
      have h2 := (A.F i).extMap_eq (d₂, ⟨0, mem_closedBall_self zero_le_one⟩)
      exact h1.symm.trans (hEq.trans h2)
    have hd : d₁ = d₂ := close2_core_injOn_stripClosedBox fam k side d₁ d₂ hu₁ hu₂ hc
    dsimp only; rw [show u₁ = u₂ from congrArg Subtype.val hd]
  have hKF_bij : ∀ z ∈ K_F, Function.Bijective (fderiv ℝ (chartAt Euc4 ((A.F i).extMap z) ∘ (A.F i).extMap) z) := by
    rintro _ ⟨u, hu, rfl⟩
    let d : ClosedD2 := ⟨u, ball_subset_closedBall (hS_cl_sub_open hu)⟩
    exact A.F_bij i (d, ⟨0, mem_closedBall_self zero_le_one⟩)
  obtain ⟨ε_F, hεF_pos, hF_inj_th⟩ :=
    exists_injOn_thickening_of_bijective_fderiv_Boost (A.F i).contMDiff_extMap hKF_cpt hKF_inj hKF_bij
  have hS_cl_dist : ∃ δ_b > 0, ∀ u ∈ S_cl, ‖u‖ + δ_b < 1 := by
    have hS_cpt : IsCompact S_cl := hB_cl_cpt.image φ.continuous
    have hne : S_cl.Nonempty := ⟨φ 0, 0, ⟨by simp; linarith [fam.D.stripMargin_pos k side],
      by simp; linarith [fam.D.stripMargin_pos k side]⟩, rfl⟩
    obtain ⟨u₀, hu₀, hmax⟩ := hS_cpt.exists_isMaxOn hne continuous_norm.continuousOn
    have hlt : ‖u₀‖ < 1 := mem_ball_zero_iff.mp (hS_cl_sub_open hu₀)
    refine ⟨(1 - ‖u₀‖) / 2, by linarith only [hlt], fun u hu => by
      have hle : ‖u‖ ≤ ‖u₀‖ := hmax hu; linarith only [hle, hlt]⟩
  obtain ⟨δ_b, hδb_pos, hδb_lt⟩ := hS_cl_dist
  let ε_F' : ℝ := min ε_F (min δ_b (1 / 2))
  have hεF'_pos : 0 < ε_F' := lt_min hεF_pos (lt_min hδb_pos (by norm_num))
  let Ω_F : Set Euc4 := Metric.thickening ε_F' K_F
  have hΩF_sub_handle : ∀ z ∈ Ω_F, ∃ p : StandardHandle, handleToEuc4 p = z := by
    intro z hz
    obtain ⟨z₀, ⟨u₀, hu₀, rfl⟩, hd⟩ := Metric.mem_thickening_iff.mp hz
    have hdu : ‖(euc4ToEuc2Prod z).1 - u₀‖ < ε_F' := by
      have hle : ‖(euc4ToEuc2Prod z).1 - u₀‖ ≤ dist z (euc2ProdToEuc4 (u₀, 0)) := by
        rw [dist_eq_norm]
        have hsq : ‖(euc4ToEuc2Prod z).1 - u₀‖ ^ 2 ≤ ‖z - euc2ProdToEuc4 (u₀, 0)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp [PiLp.sub_apply, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4, Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
        nlinarith only [hsq, norm_nonneg ((euc4ToEuc2Prod z).1 - u₀), norm_nonneg (z - euc2ProdToEuc4 (u₀, 0))]
      exact hle.trans_lt hd
    have hdv : ‖(euc4ToEuc2Prod z).2‖ < ε_F' := by
      have hle : ‖(euc4ToEuc2Prod z).2‖ ≤ dist z (euc2ProdToEuc4 (u₀, 0)) := by
        rw [dist_eq_norm]
        have hsq : ‖(euc4ToEuc2Prod z).2‖ ^ 2 ≤ ‖z - euc2ProdToEuc4 (u₀, 0)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp [PiLp.sub_apply, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4, Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (z 0 - u₀ 0), sq_nonneg (z 1 - u₀ 1)]
        nlinarith only [hsq, norm_nonneg (euc4ToEuc2Prod z).2, norm_nonneg (z - euc2ProdToEuc4 (u₀, 0))]
      exact hle.trans_lt hd
    have hu1 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 := by
      have htri := norm_add_le ((euc4ToEuc2Prod z).1 - u₀) u₀
      rw [sub_add_cancel] at htri
      have hε_δ : ε_F' ≤ δ_b := (min_le_right _ _).trans (min_le_left _ _)
      linarith [htri, hdu, hε_δ, hδb_lt u₀ hu₀]
    have hv1 : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := by
      have hε_half : ε_F' ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith only [hdv, hε_half]
    exact ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu1⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv1⟩), euc2ProdToEuc4_euc4ToEuc2Prod z⟩
  have hΩF_bij : ∀ z ∈ Ω_F, Function.Bijective (fderiv ℝ (chartAt Euc4 ((A.F i).extMap z) ∘ (A.F i).extMap) z) := by
    intro z hz; obtain ⟨p, rfl⟩ := hΩF_sub_handle z hz; exact A.F_bij i p
  have hΩF_inj : Set.InjOn (A.F i).extMap Ω_F :=
    hF_inj_th.mono (Metric.thickening_mono (min_le_left _ _) _)
  obtain ⟨e_Fi, heFi_max, heFi_src, heFi_tgt, heFi_symm, heFi_apply, heFi_sm⟩ :=
    contMDiffOn_openPartialHomeomorph_of_injOn_bijective_fderiv Metric.isOpen_thickening
      (A.F i).contMDiff_extMap.contMDiffOn hΩF_inj hΩF_bij
  have hB_in_ΩF : ∀ w ∈ B_op, euc2ProdToEuc4 (φ w, 0) ∈ Ω_F := fun w hw =>
    Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (φ w, 0),
      ⟨φ w, ⟨w, ⟨hw.1.le, hw.2.le⟩, rfl⟩, rfl⟩, by simp [hεF'_pos]⟩
  set r_e := (fam.item k).r_e
  have hr_pos := (fam.item k).hr_e_pos
  have hr_le := (fam.item k).hr_e_le
  obtain ⟨e_ce, _, hece_src, hece_tgt, hece_symm, hece_apply, hece_sm⟩ :=
    contMDiffOn_openPartialHomeomorph_of_injOn_bijective_fderiv (M := Euc4)
      isOpen_close2CollarDomain (contDiff_close2CollarEmbed hr_pos hr_le).contMDiff.contMDiffOn
      (injective_close2CollarEmbed hr_pos hr_le).injOn
      (fun z _ => by simpa [chartAt_self_eq] using bijective_fderiv_close2CollarEmbed hr_pos hr_le z)
  have hece_cd : ContDiffOn ℝ ∞ e_ce e_ce.source := contMDiffOn_iff_contDiffOn.mp hece_sm
  let sheetOfW : Euc 2 → Euc4 := fun w =>
    if side then parabSheetF (WithLp.toLp 2 ![4 * w 0, if fam.b k then -w 1 else w 1])
    else parabSheetG (WithLp.toLp 2 ![w 1, 4 * w 0])
  have hsheet_cd : ContDiff ℝ ∞ sheetOfW := by
    have hp0 : ContDiff ℝ ∞ (fun w : Euc 2 => w 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun w : Euc 2 => w 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    cases side
    · dsimp only [sheetOfW, ite_false]
      exact contDiff_mkEuc4 hp1 (contDiff_const.mul hp0)
        (contDiff_const.sub ((contDiff_const.mul hp0).pow 2)) contDiff_const
    · dsimp only [sheetOfW, ite_true]
      have ht : ContDiff ℝ ∞ (fun w : Euc 2 => if fam.b k then -w 1 else w 1) := by
        cases fam.b k; exact hp1; exact hp1.neg
      exact contDiff_mkEuc4 contDiff_const (contDiff_const.mul hp0)
        (((contDiff_const.mul hp0).pow 2).sub contDiff_const) ht
  let U_w : Set (Euc 2) :=
    {w : Euc 2 | w ∈ B_op ∧ |4 * w 0| < 1 + fam.ρ_c k / 4 ∧ |w 1| < fam.ρ_c k / 4 ∧
      sheetOfW w ∈ e_ce.source}
  have hUw_open : IsOpen U_w :=
    hB_op_open.inter
      ((isOpen_lt (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).abs continuous_const).inter
        ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const).inter
          (e_ce.open_source.preimage hsheet_cd.continuous)))
  let γ_w : Euc 2 → Euc4 := fun w => e_ce (sheetOfW w)
  have hγw_cd : ContDiffOn ℝ ∞ γ_w U_w :=
    hece_cd.comp hsheet_cd.contDiffOn fun _ hw => hw.2.2.2
  have hγw_dom : ∀ w ∈ U_w, γ_w w ∈ close2CollarDomain := fun w hw => by
    rw [← hece_tgt]; exact e_ce.map_source hw.2.2.2
  have hγw_ce : ∀ w ∈ U_w, close2CollarEmbed r_e (γ_w w) = sheetOfW w := fun w hw => by
    have h1 := hece_symm (γ_w w) (hγw_dom w hw)
    rw [← h1]; exact e_ce.left_inv hw.2.2.2
  have hγw_sheet : ∀ w ∈ U_w, γ_w w ∈ (if !side then close2SheetG else close2SheetF) := fun w hw => by
    cases side
    · simp only [Bool.not_false, ↓reduceIte]
      exact (close2CollarEmbed_mem_parabSheetG_iff hr_pos hr_le (γ_w w)).mp
        ⟨WithLp.toLp 2 ![w 1, 4 * w 0], (hγw_ce w hw).symm⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact (close2CollarEmbed_mem_parabSheetF_iff hr_pos hr_le (γ_w w)).mp
        ⟨WithLp.toLp 2 ![4 * w 0, if fam.b k then -w 1 else w 1], (hγw_ce w hw).symm⟩
  have hγw_col_eq : ∀ w ∈ U_w, (fam.item k).collarExt (γ_w w) = (A.F i).extMap (euc2ProdToEuc4 (φ w, 0)) := fun w hw => by
    rw [(fam.item k).collarExt_def, hγw_ce w hw]
    have hfix : topTwistDiffeo (fam.W k).m (sheetOfW w) = sheetOfW w := by
      cases side
      · exact topTwistDiffeo_fixes_parabSheetG _ _ _
      · exact topTwistDiffeo_fixes_parabSheetF _ _ _
    rw [hfix]
    exact close2_strip_sheet_eq fam k side hw.2.1.le hw.2.2.1
  have hr_ρ : r_e < fam.ρ_c k / 4 := by
    have h1 := (fam.item k).hr_e_lt_corner
    have h2 := (fam.item k).hε_c_ρ
    linarith only [h1, h2, (fam.hρ k).1]
  have hr_sr : r_e < fam.D.stripRadius k / 4 := by
    have h1 := (fam.item k).hr_e_lt_corner
    have h2 := (fam.item k).hε_c_strip
    linarith only [h1, h2, fam.D.stripRadius_pos k]
  have hsr_m : fam.D.stripRadius k ≤ fam.D.stripMargin k side := by
    cases side
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨a_w, b_w, c_w, d_w, hab_w, hcd_w, hRw_eq⟩ :
      ∃ a_w b_w c_w d_w : ℝ, a_w < b_w ∧ c_w < d_w ∧
        {w : Euc 2 | w 0 ∈ Set.Icc a_w b_w ∧ w 1 ∈ Set.Icc c_w d_w} =
          {w : Euc 2 | ∃ x ∈ close2OuterCollarBox ∩ (if side then close2SheetF else close2SheetG),
            close2CollarEmbed r_e x = sheetOfW w} := by
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨s_lo, s_hi, t_lo, t_hi, hs_lt, ht_lt, hrect⟩ := close2OuterCollarBox_sheetG_proj_rect hr_pos hr_le
      refine ⟨s_lo / 4, s_hi / 4, t_lo, t_hi, by linarith only [hs_lt], ht_lt, ?_⟩
      ext w
      have hmem_iff : mkEuc2 (4 * w 0) (w 1) ∈ {q : Euc 2 | q 0 ∈ Set.Icc s_lo s_hi ∧ q 1 ∈ Set.Icc t_lo t_hi} ↔
          w 0 ∈ Set.Icc (s_lo / 4) (s_hi / 4) ∧ w 1 ∈ Set.Icc t_lo t_hi := by
        simp only [mem_ofPred_eq, mem_Icc, mkEuc2, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        constructor <;> (rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨h3, h4⟩⟩)
      simp only [mem_ofPred_eq]
      rw [← hmem_iff, ← hrect]
      constructor
      · rintro ⟨x, ⟨hbox, hG⟩, hproj⟩
        refine ⟨x, ⟨hbox, hG⟩, ?_⟩
        obtain ⟨qG, hqG⟩ := (close2CollarEmbed_mem_parabSheetG_iff hr_pos hr_le x).mpr hG
        have h1 : close2CollarEmbed r_e x 1 = 4 * w 0 := congrArg (fun p : Euc 2 => p 0) hproj
        have h0 : close2CollarEmbed r_e x 0 = w 1 := congrArg (fun p : Euc 2 => p 1) hproj
        rw [← hqG] at h0 h1 ⊢
        ext j; fin_cases j <;> simp [sheetOfW, parabSheetG] at h0 h1 ⊢ <;> first | exact h0 | exact h1 | rw [h1]
      · rintro ⟨x, ⟨hbox, hG⟩, hce⟩
        refine ⟨x, ⟨hbox, hG⟩, ?_⟩
        ext j; fin_cases j <;> (simp only [mkEuc2]; rw [hce]; rfl)
    · simp only [↓reduceIte]
      obtain ⟨s_lo, s_hi, t_lo, t_hi, hs_lt, ht_lt, hrect⟩ := close2OuterCollarBox_sheetF_proj_rect hr_pos hr_le
      let c_w := if fam.b k then -t_hi else t_lo
      let d_w := if fam.b k then -t_lo else t_hi
      have hcd : c_w < d_w := by
        cases hb : fam.b k <;> simp only [c_w, d_w, hb, Bool.false_eq_true, ↓reduceIte] <;> linarith only [ht_lt]
      refine ⟨s_lo / 4, s_hi / 4, c_w, d_w, by linarith only [hs_lt], hcd, ?_⟩
      ext w
      have hmem_iff : mkEuc2 (4 * w 0) (if fam.b k then -w 1 else w 1) ∈
            {q : Euc 2 | q 0 ∈ Set.Icc s_lo s_hi ∧ q 1 ∈ Set.Icc t_lo t_hi} ↔
          w 0 ∈ Set.Icc (s_lo / 4) (s_hi / 4) ∧ w 1 ∈ Set.Icc c_w d_w := by
        simp only [mem_ofPred_eq, mem_Icc, mkEuc2, c_w, d_w, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
        cases fam.b k <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          constructor <;> (rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
      simp only [mem_ofPred_eq]
      rw [← hmem_iff, ← hrect]
      constructor
      · rintro ⟨x, ⟨hbox, hF⟩, hproj⟩
        refine ⟨x, ⟨hbox, hF⟩, ?_⟩
        obtain ⟨qF, hqF⟩ := (close2CollarEmbed_mem_parabSheetF_iff hr_pos hr_le x).mpr hF
        have h1 : close2CollarEmbed r_e x 1 = 4 * w 0 := congrArg (fun p : Euc 2 => p 0) hproj
        have h3 : close2CollarEmbed r_e x 3 = (if fam.b k then -w 1 else w 1) := congrArg (fun p : Euc 2 => p 1) hproj
        rw [← hqF] at h1 h3 ⊢
        ext j; fin_cases j <;> simp [sheetOfW, parabSheetF] at h1 h3 ⊢ <;> first | exact h1 | exact h3 | rw [h1]
      · rintro ⟨x, ⟨hbox, hF⟩, hce⟩
        refine ⟨x, ⟨hbox, hF⟩, ?_⟩
        ext j; fin_cases j <;> (simp only [mkEuc2]; rw [hce]; rfl)
  let R_w : Set (Euc 2) := {w : Euc 2 | w 0 ∈ Set.Icc a_w b_w ∧ w 1 ∈ Set.Icc c_w d_w}
  have hRw_sub_Uw : R_w ⊆ U_w := by
    intro w hw
    dsimp only [R_w] at hw
    rw [hRw_eq] at hw
    rcases hw with ⟨x, ⟨hbox, _⟩, hce⟩
    have hx_dom : x ∈ close2CollarDomain := ⟨by linarith only [hbox.1], by linarith only [hbox.2.1], by linarith only [hbox.2.2]⟩
    have hth := close2CollarEmbed_mem_thickening hr_pos hr_le hx_dom
    obtain ⟨hy0, hy1, hy3⟩ := thickening_parabLensBdry4D_coord_bounds hth
    have h4w0 : |4 * w 0| < 1 + r_e := by
      have : close2CollarEmbed r_e x 1 = 4 * w 0 := by rw [hce]; cases side <;> rfl
      rwa [← this]
    have hw1_r : |w 1| < r_e := by
      cases side
      · have : close2CollarEmbed r_e x 0 = w 1 := by rw [hce]; rfl
        rwa [← this]
      · have : close2CollarEmbed r_e x 3 = if fam.b k then -w 1 else w 1 := by rw [hce]; rfl
        rw [this] at hy3
        cases hb : fam.b k <;> simp only [hb, Bool.false_eq_true, ↓reduceIte, abs_neg] at hy3 <;> exact hy3
    refine ⟨⟨?_, ?_⟩, by linarith only [h4w0, hr_ρ], by linarith only [hw1_r, hr_ρ], ?_⟩
    · have : |w 0| < (1 + r_e) / 4 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h4w0; linarith only [h4w0]
      linarith only [this, hr_sr, hsr_m, fam.D.stripRadius_pos k]
    · linarith only [hw1_r, hr_sr, hsr_m, fam.D.stripRadius_pos k]
    · rw [hece_src]; exact ⟨x, hx_dom, hce⟩
  obtain ⟨C_w, w_c, hCw_cpt, hCw_conv, hwc_Cw, hCw_sub_Uw, hRw_int_Cw⟩ :=
    exists_enlarged_convex_rect_in_open hab_w hcd_w hUw_open hRw_sub_Uw
  let M_open : Set Euc4 := close2CollarDomain ∩ (fam.item k).collarExt ⁻¹' e_Fi.source
  have hM_open : IsOpen M_open :=
    (fam.item k).collarExt_smooth.continuousOn.isOpen_inter_preimage isOpen_close2CollarDomain e_Fi.open_source
  let PolW : Euc 2 × Euc 2 → Euc4 := fun p => close2PolarFrame (!side) (γ_w p.1) p.2
  have hPolW_cd : ContDiffOn ℝ ∞ PolW (U_w ×ˢ Set.univ) := by
    have h1 : ContDiffOn ℝ ∞ (fun p : Euc 2 × Euc 2 => (γ_w p.1, p.2)) (U_w ×ˢ Set.univ) :=
      (hγw_cd.comp contDiff_fst.contDiffOn fun _ hp => (by exact hp.1)).prodMk contDiff_snd.contDiffOn
    change ContDiffOn ℝ ∞ ((fun q : Euc4 × Euc 2 => close2PolarFrame (!side) q.1 q.2) ∘
      fun p : Euc 2 × Euc 2 => (γ_w p.1, p.2)) (U_w ×ˢ Set.univ)
    exact (contDiff_close2PolarFrame (!side)).contDiffOn.comp h1 (fun _ _ => mem_univ _)
  have hCw_maps_M : ∀ w ∈ C_w, PolW (w, 0) ∈ M_open := fun w hw => by
    have hwU := hCw_sub_Uw hw
    dsimp only [PolW]; rw [close2PolarFrame_zero]
    refine ⟨hγw_dom w hwU, ?_⟩
    rw [Set.mem_preimage, hγw_col_eq w hwU, heFi_src]
    exact ⟨euc2ProdToEuc4 (φ w, 0), hB_in_ΩF w hwU.1, rfl⟩
  have hTube_open : IsOpen ((U_w ×ˢ Set.univ) ∩ PolW ⁻¹' M_open) :=
    hPolW_cd.continuousOn.isOpen_inter_preimage (hUw_open.prod isOpen_univ) hM_open
  obtain ⟨V_w, r_loc, hVw_open, hCw_Vw, hVw_Uw, hr_loc_pos, hVw_maps_M'⟩ :=
    exists_open_tube_around_compact_zero hCw_cpt ⟨w_c, hwc_Cw⟩ hUw_open hTube_open hCw_sub_Uw
      (fun w hw => ⟨⟨hCw_sub_Uw hw, mem_univ _⟩, hCw_maps_M w hw⟩)
  have hVw_maps_M : ∀ w ∈ V_w, ∀ v : Euc 2, ‖v‖ < r_loc → PolW (w, v) ∈ M_open := fun w hw v hv =>
    (hVw_maps_M' w hw v hv).2
  exact ⟨{
    B_cl := B_cl, B_op := B_op, hB_cl_def := rfl, hB_op_def := rfl, hB_op_open := hB_op_open
    Ω_F := Ω_F, hΩF_inj := hΩF_inj
    e_Fi := e_Fi, heFi_max := heFi_max, heFi_src := heFi_src, heFi_tgt := heFi_tgt
    heFi_symm := heFi_symm, heFi_apply := heFi_apply, heFi_sm := heFi_sm, hB_in_ΩF := hB_in_ΩF
    e_ce := e_ce, hece_src := hece_src, hece_tgt := hece_tgt, hece_apply := hece_apply
    sheetOfW := sheetOfW, hsheet_def := rfl
    U_w := U_w, hUw_open := hUw_open, hUw_Bop := fun _ hw => hw.1
    γ_w := γ_w, hγw_def := rfl, hγw_cd := hγw_cd, hγw_dom := hγw_dom
    hγw_sheet := hγw_sheet, hγw_col_eq := hγw_col_eq
    R_w := R_w, hRw_eq := hRw_eq, hRw_sub_Uw := hRw_sub_Uw
    C_w := C_w, w_c := w_c, hCw_cpt := hCw_cpt, hCw_conv := hCw_conv, hwc_Cw := hwc_Cw
    hCw_sub_Uw := hCw_sub_Uw, hRw_int_Cw := hRw_int_Cw
    M_open := M_open, hM_open_def := rfl, hM_open := hM_open
    PolW := PolW, hPolW_def := rfl, hPolW_cd := hPolW_cd
    V_w := V_w, r_loc := r_loc, hVw_open := hVw_open, hCw_Vw := hCw_Vw
    hVw_Uw := hVw_Uw, hr_loc_pos := hr_loc_pos, hVw_maps_M := hVw_maps_M
  }⟩

/-- Regularity (`ContDiffOn`, core identity, and `fderiv` bijectivity) of `F_loc_w` from a `Close2StripLocalSetup`. -/
private lemma close2_strip_local_fderiv_bij {fam : Close2CollarCornerFamily A} {k : fam.D.κ} {side : Bool}
    (S : Close2StripLocalSetup fam k side) :
    let φ := close2StripDiffeo fam k side
    let Lφinv := stage3StripBaseLift φ.symm
    let F_loc_w : Euc 2 × Euc 2 → Euc4 := fun p => Lφinv (S.e_Fi ((fam.item k).collarExt (S.PolW p)))
    ContDiffOn ℝ ∞ F_loc_w (S.V_w ×ˢ Metric.ball (0 : Euc 2) S.r_loc) ∧
    (∀ w ∈ S.V_w, F_loc_w (w, 0) = euc2ProdToEuc4 (w, 0)) ∧
    (∀ w ∈ S.V_w, Function.Bijective
      (fderiv ℝ (fun z : Euc4 => F_loc_w (euc4ToEuc2Prod z)) (euc2ProdToEuc4 (w, 0)))) := by
  let φ := close2StripDiffeo fam k side
  have hφ_cd : ContDiff ℝ ∞ φ := contDiff_close2StripDiffeo fam k side
  have hφinv_cd : ContDiff ℝ ∞ φ.symm := contDiff_close2StripDiffeo_symm fam k side
  have hφ_bij : ∀ w, Function.Bijective (fderiv ℝ φ w) := bijective_fderiv_close2StripDiffeo fam k side
  have hφinv_bij : ∀ u, Function.Bijective (fderiv ℝ φ.symm u) := bijective_fderiv_close2StripDiffeo_symm fam k side
  let Lφinv := stage3StripBaseLift φ.symm
  have hLφinv_reg := stage3_strip_baseLift_regular φ.symm hφinv_cd hφinv_bij
  let F_loc_w : Euc 2 × Euc 2 → Euc4 := fun p => Lφinv (S.e_Fi ((fam.item k).collarExt (S.PolW p)))
  have hFloc_cd : ContDiffOn ℝ ∞ F_loc_w (S.V_w ×ˢ Metric.ball (0 : Euc 2) S.r_loc) := by
    have h1 : ContMDiffOn (𝓘(ℝ, Euc 2 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ S.PolW (S.V_w ×ˢ Metric.ball (0 : Euc 2) S.r_loc) :=
      (S.hPolW_cd.mono (Set.prod_mono S.hVw_Uw (subset_univ _))).contMDiffOn
    have h2 : ContMDiffOn (𝓘(ℝ, Euc 2 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
        (fun p => (fam.item k).collarExt (S.PolW p)) (S.V_w ×ˢ Metric.ball (0 : Euc 2) S.r_loc) :=
      (fam.item k).collarExt_smooth.comp h1 fun p hp => by
        have hm := S.hVw_maps_M p.1 hp.1 p.2 (mem_ball_zero_iff.mp hp.2)
        rw [S.hM_open_def] at hm; exact hm.1
    have h3 : ContMDiffOn (𝓘(ℝ, Euc 2 × Euc 2)) (𝓘(ℝ, Euc4)) ∞
        (fun p => S.e_Fi ((fam.item k).collarExt (S.PolW p))) (S.V_w ×ˢ Metric.ball (0 : Euc 2) S.r_loc) :=
      S.heFi_sm.comp h2 fun p hp => by
        have hm := S.hVw_maps_M p.1 hp.1 p.2 (mem_ball_zero_iff.mp hp.2)
        rw [S.hM_open_def] at hm; exact hm.2
    exact contMDiffOn_iff_contDiffOn.mp (hLφinv_reg.1.contMDiff.comp_contMDiffOn h3)
  have hFloc_core : ∀ w ∈ S.V_w, F_loc_w (w, 0) = euc2ProdToEuc4 (w, 0) := fun w hw => by
    dsimp only [F_loc_w]; rw [S.hPolW_def]; dsimp only
    rw [close2PolarFrame_zero, S.hγw_col_eq w (S.hVw_Uw hw)]
    rw [S.heFi_apply _ (S.hB_in_ΩF w (S.hUw_Bop w (S.hVw_Uw hw)))]
    unfold Lφinv stage3StripBaseLift
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, φ.symm_apply_apply]
  refine ⟨hFloc_cd, hFloc_core, fun w hw => ?_⟩
  have hwU := S.hVw_Uw hw
  have hx0 : S.γ_w w ∈ S.M_open := by
    have hm := S.hVw_maps_M w hw 0 (by simpa using S.hr_loc_pos)
    rw [S.hPolW_def] at hm; dsimp only at hm
    rwa [close2PolarFrame_zero] at hm
  have hx0_pair : S.γ_w w ∈ close2CollarDomain ∧ (fam.item k).collarExt (S.γ_w w) ∈ S.e_Fi.source := by
    rwa [S.hM_open_def] at hx0
  have hψ_cd : ContDiffOn ℝ ∞ (fun x : Euc4 => S.e_Fi ((fam.item k).collarExt x)) S.M_open :=
    contMDiffOn_iff_contDiffOn.mp (S.heFi_sm.comp ((fam.item k).collarExt_smooth.mono (by rw [S.hM_open_def]; exact Set.inter_subset_left))
      fun _ hx => by rw [S.hM_open_def] at hx; exact hx.2)
  have hψ_diff : DifferentiableAt ℝ (fun x : Euc4 => S.e_Fi ((fam.item k).collarExt x)) (S.γ_w w) :=
    (hψ_cd.contDiffAt (S.hM_open.mem_nhds hx0)).differentiableAt (by simp)
  have hγw_inj : Function.Injective (fderiv ℝ S.γ_w w) := by
    have hEq_ev : (fun q : Euc 2 => S.e_Fi ((fam.item k).collarExt (S.γ_w q))) =ᶠ[𝓝 w]
        fun q => euc2ProdToEuc4 (φ q, 0) := by
      filter_upwards [S.hVw_open.mem_nhds hw] with q hq
      rw [S.hγw_col_eq q (S.hVw_Uw hq)]
      exact S.heFi_apply _ (S.hB_in_ΩF q (S.hUw_Bop q (S.hVw_Uw hq)))
    have hγ_diff : DifferentiableAt ℝ S.γ_w w := (S.hγw_cd.contDiffAt (S.hUw_open.mem_nhds hwU)).differentiableAt (by simp)
    have hcomp := (hψ_diff.hasFDerivAt.comp w hγ_diff.hasFDerivAt).fderiv
    have hRHS_inj : Function.Injective (fderiv ℝ (fun q : Euc 2 => euc2ProdToEuc4 (φ q, 0)) w) := by
      let emb : Euc 2 →L[ℝ] Euc4 :=
        { toLinearMap :=
            { toFun := fun u => euc2ProdToEuc4 (u, 0)
              map_add' := fun a b => by ext j; fin_cases j <;> simp [euc2ProdToEuc4]
              map_smul' := fun c a => by ext j; fin_cases j <;> simp [euc2ProdToEuc4] }
          cont := continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const) }
      have hcomp2 : fderiv ℝ (fun q : Euc 2 => euc2ProdToEuc4 (φ q, 0)) w = emb.comp (fderiv ℝ φ w) :=
        (emb.hasFDerivAt.comp w (hφ_cd.differentiable (by simp) w).hasFDerivAt).fderiv
      rw [hcomp2]
      have hemb_inj : Function.Injective emb := fun a b h => by
        simpa [emb, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) h
      exact hemb_inj.comp (hφ_bij w).1
    have hEq_fd : fderiv ℝ (fun q : Euc 2 => S.e_Fi ((fam.item k).collarExt (S.γ_w q))) w =
        fderiv ℝ (fun q : Euc 2 => euc2ProdToEuc4 (φ q, 0)) w := hEq_ev.fderiv_eq
    rw [← hEq_fd] at hRHS_inj
    change Function.Injective (fderiv ℝ ((fun x : Euc4 => S.e_Fi ((fam.item k).collarExt x)) ∘ S.γ_w) w) at hRHS_inj
    rw [hcomp] at hRHS_inj
    exact Function.Injective.of_comp hRHS_inj
  let Pol4 : Euc4 → Euc4 := fun z => close2PolarFrame (!side) (S.γ_w (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod z).2
  have hPol4_eq : ∀ z, Pol4 z = S.PolW (euc4ToEuc2Prod z) := fun z => by rw [S.hPolW_def]
  have hPol4_bij : Function.Bijective (fderiv ℝ Pol4 (euc2ProdToEuc4 (w, 0))) :=
    bijective_fderiv_close2PolarFrame_of_sheet (!side) S.hUw_open S.hγw_cd S.hγw_sheet hwU hγw_inj
  have hPol4_diff : DifferentiableAt ℝ Pol4 (euc2ProdToEuc4 (w, 0)) := by
    have h1 : ContDiffOn ℝ ∞ Pol4 {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ S.U_w} := by
      have : Pol4 = S.PolW ∘ fun z : Euc4 => ((euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) := by
        funext z; exact hPol4_eq z
      rw [this]
      exact S.hPolW_cd.comp (contDiff_euc4ToEuc2Prod_fst_Boost.prodMk contDiff_euc4ToEuc2Prod_snd_Boost).contDiffOn
        fun _ hz => ⟨hz, mem_univ _⟩
    exact (h1.contDiffAt ((S.hUw_open.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)).mem_nhds
      (by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hwU))).differentiableAt (by simp)
  have hψ_bij : Function.Bijective (fderiv ℝ (fun x : Euc4 => S.e_Fi ((fam.item k).collarExt x)) (S.γ_w w)) := by
    have hc_bij := (fam.item k).collarExt_regular (S.γ_w w) hx0_pair.1
    set y0 := (fam.item k).collarExt (S.γ_w w)
    let c := chartAt Euc4 y0
    have hc_max : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := IsManifold.chart_mem_maximalAtlas y0
    have hy0_c : y0 ∈ c.source := mem_chart_source Euc4 y0
    have hy0_e : y0 ∈ S.e_Fi.source := hx0_pair.2
    have hcd1 : ContDiffOn ℝ ∞ (c.symm.trans S.e_Fi) (c.symm.trans S.e_Fi).source :=
      contMDiffOn_iff_contDiffOn.mp
        (S.heFi_sm.comp ((contMDiffOn_symm_of_mem_maximalAtlas hc_max).mono Set.inter_subset_left) fun _ hz => hz.2)
    have hcd2 : ContDiffOn ℝ ∞ (S.e_Fi.symm.trans c) (S.e_Fi.symm.trans c).source :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas hc_max).comp
          ((contMDiffOn_symm_of_mem_maximalAtlas S.heFi_max).mono Set.inter_subset_left) fun _ hz => hz.2)
    have hcy0_src : c y0 ∈ (c.symm.trans S.e_Fi).source :=
      ⟨c.map_source hy0_c, by simpa [c.left_inv hy0_c] using hy0_e⟩
    have hey0_src : S.e_Fi y0 ∈ (S.e_Fi.symm.trans c).source :=
      ⟨S.e_Fi.map_source hy0_e, by simpa [S.e_Fi.left_inv hy0_e] using hy0_c⟩
    have hd1 : DifferentiableAt ℝ (c.symm.trans S.e_Fi) (c y0) :=
      (hcd1.contDiffAt ((c.symm.trans S.e_Fi).open_source.mem_nhds hcy0_src)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (S.e_Fi.symm.trans c) (S.e_Fi y0) :=
      (hcd2.contDiffAt ((S.e_Fi.symm.trans c).open_source.mem_nhds hey0_src)).differentiableAt (by simp)
    have hval1 : (c.symm.trans S.e_Fi) (c y0) = S.e_Fi y0 := by
      change S.e_Fi (c.symm (c y0)) = S.e_Fi y0; rw [c.left_inv hy0_c]
    have hcomp_id : ((S.e_Fi.symm.trans c) ∘ (c.symm.trans S.e_Fi)) =ᶠ[𝓝 (c y0)] id := by
      filter_upwards [(c.symm.trans S.e_Fi).open_source.mem_nhds hcy0_src] with z hz
      change c (S.e_Fi.symm (S.e_Fi (c.symm z))) = z
      have hz2 : c.symm z ∈ S.e_Fi.source := hz.2
      rw [S.e_Fi.left_inv hz2, c.right_inv hz.1]
    have hfd_comp := ((hval1 ▸ hd2).hasFDerivAt.comp (c y0) hd1.hasFDerivAt).fderiv
    have hfd_id : fderiv ℝ ((S.e_Fi.symm.trans c) ∘ (c.symm.trans S.e_Fi)) (c y0) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [hcomp_id.fderiv_eq, fderiv_id]
    have htr_inj : Function.Injective (fderiv ℝ (c.symm.trans S.e_Fi) (c y0)) := by
      intro v₁ v₂ hv
      have hEq := hfd_comp.symm.trans hfd_id
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hEq
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hEq
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [hv] at h1; exact h1.symm.trans h2
    have htr_bij : Function.Bijective (fderiv ℝ (c.symm.trans S.e_Fi) (c y0)) :=
      ⟨htr_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp htr_inj⟩
    have hcol_c_cd : ContDiffOn ℝ ∞ (c ∘ (fam.item k).collarExt)
        (close2CollarDomain ∩ (fam.item k).collarExt ⁻¹' c.source) :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_chart (x := y0)).comp ((fam.item k).collarExt_smooth.mono Set.inter_subset_left)
          fun _ hx => hx.2)
    have hΩc_open : IsOpen (close2CollarDomain ∩ (fam.item k).collarExt ⁻¹' c.source) :=
      (fam.item k).collarExt_smooth.continuousOn.isOpen_inter_preimage isOpen_close2CollarDomain c.open_source
    have hcol_c_diff : DifferentiableAt ℝ (c ∘ (fam.item k).collarExt) (S.γ_w w) :=
      (hcol_c_cd.contDiffAt (hΩc_open.mem_nhds ⟨hx0_pair.1, hy0_c⟩)).differentiableAt (by simp)
    have hloc_eq : (fun x : Euc4 => S.e_Fi ((fam.item k).collarExt x)) =ᶠ[𝓝 (S.γ_w w)]
        ((c.symm.trans S.e_Fi) ∘ (c ∘ (fam.item k).collarExt)) := by
      filter_upwards [hΩc_open.mem_nhds ⟨hx0_pair.1, hy0_c⟩] with x hx
      change S.e_Fi ((fam.item k).collarExt x) = S.e_Fi (c.symm (c ((fam.item k).collarExt x)))
      rw [c.left_inv hx.2]
    have hfd_tot := (hd1.hasFDerivAt.comp (S.γ_w w) hcol_c_diff.hasFDerivAt).fderiv
    rw [hloc_eq.fderiv_eq, hfd_tot]
    exact htr_bij.comp hc_bij
  have hPol4_val : Pol4 (euc2ProdToEuc4 (w, 0)) = S.γ_w w := by
    dsimp only [Pol4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, close2PolarFrame_zero]
  have hL_diff := (hLφinv_reg.1.differentiable (by simp) (S.e_Fi ((fam.item k).collarExt (S.γ_w w)))).hasFDerivAt
  have hψ_at : HasFDerivAt (fun x : Euc4 => S.e_Fi ((fam.item k).collarExt x))
      (fderiv ℝ (fun x : Euc4 => S.e_Fi ((fam.item k).collarExt x)) (S.γ_w w)) (Pol4 (euc2ProdToEuc4 (w, 0))) := by
    rw [hPol4_val]; exact hψ_diff.hasFDerivAt
  have hL_at : HasFDerivAt Lφinv (fderiv ℝ Lφinv (S.e_Fi ((fam.item k).collarExt (S.γ_w w))))
      (S.e_Fi ((fam.item k).collarExt (Pol4 (euc2ProdToEuc4 (w, 0))))) := by
    rw [hPol4_val]; exact hL_diff
  have hcomp1 := hψ_at.comp (euc2ProdToEuc4 (w, 0)) hPol4_diff.hasFDerivAt
  have hcomp2 := hL_at.comp (euc2ProdToEuc4 (w, 0)) hcomp1
  have hfun_eq : (fun z : Euc4 => F_loc_w (euc4ToEuc2Prod z)) =
      Lφinv ∘ ((fun x : Euc4 => S.e_Fi ((fam.item k).collarExt x)) ∘ Pol4) := by
    funext z; dsimp only [F_loc_w, Function.comp_apply]; rw [hPol4_eq]
  rw [hfun_eq, hcomp2.fderiv]
  exact (hLφinv_reg.2 _).comp (hψ_bij.comp hPol4_bij)

/-- Collar-preimage containment (`hCol_in_intC`) and exact box equivalence (`hγ_box_iff`) from a `Close2StripLocalSetup`. -/
private lemma close2_strip_col_in_intC {fam : Close2CollarCornerFamily A} {k : fam.D.κ} {side : Bool}
    (S : Close2StripLocalSetup fam k side) :
    let i := pairArcIndex A fam.D.pair (k, side)
    let φ := close2StripDiffeo fam k side
    let C_disc := φ '' S.C_w
    let γ_disc := fun u => S.γ_w (φ.symm u)
    (∀ u : ClosedD2, u.1 ∈ close2StripOpenBox fam k side →
      (A.F i).core u ∈ Set.range (fam.item k).outerCollar.collarMap → u.1 ∈ interior C_disc) ∧
    (∀ u : ClosedD2, u.1 ∈ C_disc →
      (γ_disc u.1 ∈ close2OuterCollarBox ↔
        (A.F i).core u ∈ Set.range (fam.item k).outerCollar.collarMap)) := by
  set i := pairArcIndex A fam.D.pair (k, side)
  let φ := close2StripDiffeo fam k side
  let C_disc := φ '' S.C_w
  let γ_disc := fun u => S.γ_w (φ.symm u)
  set r_e := (fam.item k).r_e
  have hr_pos := (fam.item k).hr_e_pos
  have hr_le := (fam.item k).hr_e_le
  have hr_ρ : r_e < fam.ρ_c k / 4 := by
    have h1 := (fam.item k).hr_e_lt_corner
    have h2 := (fam.item k).hε_c_ρ
    linarith only [h1, h2, (fam.hρ k).1]
  have hr_sr : r_e < fam.D.stripRadius k / 4 := by
    have h1 := (fam.item k).hr_e_lt_corner
    have h2 := (fam.item k).hε_c_strip
    linarith only [h1, h2, fam.D.stripRadius_pos k]
  refine ⟨?_, ?_⟩
  · intro u hu_box ⟨p, hp⟩
    set x := handleToEuc4 p.1
    have hx_dom : x ∈ close2CollarDomain := outerCollarAnnulus_mem_close2CollarDomain p
    have hx_box : x ∈ close2OuterCollarBox := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_handleToEuc4]
      · exact p.2
      · exact norm_le_one_of_closedD2 p.1.1
      · exact norm_le_one_of_closedD2 p.1.2
    have hcol_eq : (fam.item k).collarExt x = (A.F i).core u := ((fam.item k).collarExt_eq p).trans hp
    have hobs : (fam.item k).collarExt x ∈ stage3WhitneyObstacle P A.F := by
      rw [hcol_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨i, u, rfl⟩)
    have hsh := ((fam.item k).collarExt_obstacle_iff x hx_dom).mp hobs
    have hth := close2CollarEmbed_mem_thickening hr_pos hr_le hx_dom
    obtain ⟨hy0, hy1, hy3⟩ := thickening_parabLensBdry4D_coord_bounds hth
    have hw_in_Rw : φ.symm u.1 ∈ S.R_w := by
      have hx_on_side : x ∈ (if side then close2SheetF else close2SheetG) := by
        rcases hsh with hF_ce | hG_ce
        · have hxF : x ∈ close2SheetF := (close2CollarEmbed_mem_parabSheetF_iff hr_pos hr_le x).mp hF_ce
          cases side
          · set s := close2CollarEmbed r_e x 1
            set t := close2CollarEmbed r_e x 3
            rcases hF_ce with ⟨qF, hqF⟩
            have hqF1 : qF 0 = s := by have := congrArg (fun p : Euc4 => p 1) hqF; simpa [s, parabSheetF] using this
            have hqF3 : qF 1 = t := by have := congrArg (fun p : Euc4 => p 3) hqF; simpa [t, parabSheetF] using this
            have hce_eq : close2CollarEmbed r_e x = parabSheetF (WithLp.toLp 2 ![s, t]) := by
              rw [← hqF]; congr 1; ext j; fin_cases j <;> simp [hqF1, hqF3]
            let w' : Euc 2 := mkEuc2 (s / 4) (if fam.b k then -t else t)
            have hsr_t : fam.D.stripRadius k ≤ fam.D.stripMargin k true := (min_le_right _ _).trans (min_le_left _ _)
            have hw'_box : close2StripDiffeo fam k true w' ∈ close2StripOpenBox fam k true :=
              ⟨w', ⟨by change |s / 4| < _; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith only [hy1, hr_sr, hsr_t, fam.D.stripRadius_pos k],
                by change |if fam.b k then -t else t| < _; have : |if fam.b k then -t else t| = |t| := by cases fam.b k <;> simp
                   rw [this]; linarith only [hy3, hr_sr, hsr_t, fam.D.stripRadius_pos k]⟩, rfl⟩
            let u' : ClosedD2 := ⟨close2StripDiffeo fam k true w',
              ball_subset_closedBall (close2StripOpenBox_subset_openD2 fam k true hw'_box)⟩
            have hEq_core : (A.F i).core u = (A.F (pairArcIndex A fam.D.pair (k, true))).core u' := by
              rw [← hcol_eq, (fam.item k).collarExt_def x, hce_eq, topTwistDiffeo_fixes_parabSheetF]
              have h4w0 : 4 * w' 0 = s := by change 4 * (s / 4) = s; ring
              have hw1_fl : (if fam.b k then -w' 1 else w' 1) = t := by
                change (if fam.b k then -(if fam.b k then -t else t) else (if fam.b k then -t else t)) = t
                cases fam.b k <;> simp
              have hEq := close2_strip_sheet_eq fam k true (w := w')
                (by rw [h4w0]; linarith only [hy1, hr_ρ])
                (by have : |w' 1| = |t| := by change |if fam.b k then -t else t| = |t|; cases fam.b k <;> simp
                    rw [this]; linarith only [hy3, hr_ρ])
              simp only [↓reduceIte] at hEq; rw [h4w0, hw1_fl] at hEq; rw [hEq]
              exact (A.F (pairArcIndex A fam.D.pair (k, true))).extMap_eq (u', ⟨0, mem_closedBall_self zero_le_one⟩)
            have hne_iu : (i, u) ≠ (pairArcIndex A fam.D.pair (k, true), u') := by
              intro hEq_p
              have hi_eq : pairArcIndex A fam.D.pair (k, false) = pairArcIndex A fam.D.pair (k, true) := (Prod.mk.inj hEq_p).1
              have hu_eq : u.1 = u'.1 := congrArg Subtype.val (Prod.mk.inj hEq_p).2
              exact Set.disjoint_left.mp (close2StripOpenBox_disjoint fam (by simp) hi_eq) hu_box (hu_eq ▸ hw'_box)
            obtain ⟨l, sb, hcas⟩ := fam.D.covers i (pairArcIndex A fam.D.pair (k, true)) u u' hne_iu hEq_core
            have hpt_eq : (A.F i).core u = (A.F (fam.D.pair k).firstDisc).core ((fam.D.pair k).firstPoint sb) := by
              have hloc : ∀ (b' : Bool), (fam.D.pair l).endpoint b' sb = (i, u) → (l, b') = (k, false) := fun b' hpt => by
                have hidx : pairArcIndex A fam.D.pair (l, b') = i := by
                  have := congrArg Prod.fst hpt; cases b' <;> exact this
                rcases hu_box with ⟨w, ⟨_, hw1⟩, hwu⟩
                have hu_end : u.1 = fam.D.stripMap l b' (WithLp.toLp 2 ![(if sb then 1 / 4 else -(1 / 4) : ℝ), fam.D.stripY l b']) := by
                  have h2 := congrArg Prod.snd hpt; rw [← congrArg Subtype.val h2]
                  cases sb; exact (fam.D.stripLo l b').symm; exact (fam.D.stripHi l b').symm
                rw [close2StripDiffeo_apply] at hwu
                rw [← hwu, fam.D.stripMap_same k l false b' hidx.symm] at hu_end
                have hy := congrArg (fun q : Euc 2 => q 1) ((fam.D.stripMap l b').injective hu_end)
                change fam.D.stripY k false + w 1 = fam.D.stripY l b' at hy
                by_contra hne'
                have hsep := fam.D.stripSep k l false b' (Ne.symm hne') hidx.symm
                have hdiff : |fam.D.stripY k false - fam.D.stripY l b'| = |w 1| := by
                  rw [show fam.D.stripY k false - fam.D.stripY l b' = -(w 1) by linarith only [hy], abs_neg]
                linarith only [hsep, hdiff, hw1, fam.D.stripMargin_pos k false]
              rcases hcas with ⟨h1, _⟩ | ⟨_, h2⟩
              · have := hloc true h1; cases (Prod.mk.inj this).2
              · have hl := hloc false h2
                have hlk : l = k := (Prod.mk.inj hl).1
                subst hlk
                have hu_p : u = (fam.D.pair l).secondPoint sb := (Prod.mk.inj h2).2.symm
                rw [hu_p]; exact ((fam.D.pair l).same_image sb).symm
            let dp : Euc4 := handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm
              (if sb then fingerPosPt else fingerNegPt)))
            have hdp_mem : dp ∈ close2SheetF ∩ close2SheetG := by
              rw [close2SheetF_inter_close2SheetG_eq]; cases sb <;> simp [dp]
            have hdp_dom : dp ∈ close2CollarDomain := by
              let hp := Outer.euc4ToHandleInterior (twistedWhitneyModel.symm (if sb then fingerPosPt else fingerNegPt))
              have hhv : ‖(hp.2 : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 hp.2
              have hhu1 : ‖(hp.1 : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 hp.1
              have hgt : 1 / 2 < ‖(euc4ToEuc2Prod dp).1‖ :=
                close2Sheets_norm_u_gt_half (Or.inl hdp_mem.1) (by rw [euc4ToEuc2Prod_handleToEuc4]; linarith only [hhv])
              exact ⟨by linarith only [hgt],
                     by rw [euc4ToEuc2Prod_handleToEuc4]; linarith only [hhu1],
                     by rw [euc4ToEuc2Prod_handleToEuc4]; linarith only [hhv]⟩
            have hdp_col : (fam.item k).collarExt dp = (A.F (fam.D.pair k).firstDisc).core ((fam.D.pair k).firstPoint sb) := by
              rw [(fam.item k).collarExt_def dp]
              have hce_dp : close2CollarEmbed r_e dp = mkEuc4 0 (if sb then 1 else -1) 0 0 := by
                cases sb; exact (close2CollarEmbed_doublePoints hr_pos hr_le).2
                exact (close2CollarEmbed_doublePoints hr_pos hr_le).1
              rw [hce_dp, topTwistDiffeo_eq_self_of_abs_ge (fam.W k).m (by cases sb <;> norm_num)]
              have hEq := close2_strip_sheet_eq fam k true (w := mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0)
                (by cases sb <;> norm_num <;> linarith [(fam.hρ k).1])
                (by simp; linarith [(fam.hρ k).1])
              simp only [↓reduceIte] at hEq
              have harg : parabSheetF (WithLp.toLp 2 ![4 * (mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0) 0,
                  if fam.b k then -(mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0) 1 else (mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0) 1])
                = mkEuc4 0 (if sb then 1 else -1) 0 0 := by
                cases sb <;> cases fam.b k <;> ext j <;> fin_cases j <;> simp [parabSheetF, mkEuc4, mkEuc2]
              rw [← harg, hEq]
              have hbase : close2StripDiffeo fam k true (mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0) =
                  ((fam.D.pair k).firstPoint sb : Euc 2) := by
                rw [close2StripDiffeo_apply]
                have h2 : mkEuc2 ((mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0) 0)
                      (fam.D.stripY k true + (mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0) 1) =
                    WithLp.toLp 2 ![(if sb then 1 / 4 else -(1 / 4) : ℝ), fam.D.stripY k true] := by
                  ext j; fin_cases j <;> simp [mkEuc2]
                rw [h2]; cases sb; exact fam.D.stripLo k true; exact fam.D.stripHi k true
              rw [hbase]
              exact (A.F (fam.D.pair k).firstDisc).extMap_eq ((fam.D.pair k).firstPoint sb, ⟨0, mem_closedBall_self zero_le_one⟩)
            have hx_eq_dp : x = dp := (fam.item k).collarExt_injOn hx_dom hdp_dom (hcol_eq.trans (hpt_eq.trans hdp_col.symm))
            rw [hx_eq_dp]; exact hdp_mem.2
          · exact hxF
        · have hxG : x ∈ close2SheetG := (close2CollarEmbed_mem_parabSheetG_iff hr_pos hr_le x).mp hG_ce
          cases side
          · exact hxG
          · set t := close2CollarEmbed r_e x 0
            set s := close2CollarEmbed r_e x 1
            rcases hG_ce with ⟨qG, hqG⟩
            have hqG0 : qG 0 = t := by have := congrArg (fun p : Euc4 => p 0) hqG; simpa [t, parabSheetG] using this
            have hqG1 : qG 1 = s := by have := congrArg (fun p : Euc4 => p 1) hqG; simpa [s, parabSheetG] using this
            have hce_eq : close2CollarEmbed r_e x = parabSheetG (WithLp.toLp 2 ![t, s]) := by
              rw [← hqG]; congr 1; ext j; fin_cases j <;> simp [hqG0, hqG1]
            let w' : Euc 2 := mkEuc2 (s / 4) t
            have hsr_f : fam.D.stripRadius k ≤ fam.D.stripMargin k false := (min_le_right _ _).trans (min_le_right _ _)
            have hw'_box : close2StripDiffeo fam k false w' ∈ close2StripOpenBox fam k false :=
              ⟨w', ⟨by change |s / 4| < _; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith only [hy1, hr_sr, hsr_f, fam.D.stripRadius_pos k],
                by change |t| < _; linarith only [hy0, hr_sr, hsr_f, fam.D.stripRadius_pos k]⟩, rfl⟩
            let u' : ClosedD2 := ⟨close2StripDiffeo fam k false w',
              ball_subset_closedBall (close2StripOpenBox_subset_openD2 fam k false hw'_box)⟩
            have hEq_core : (A.F i).core u = (A.F (pairArcIndex A fam.D.pair (k, false))).core u' := by
              rw [← hcol_eq, (fam.item k).collarExt_def x, hce_eq, topTwistDiffeo_fixes_parabSheetG]
              have h4w0 : 4 * w' 0 = s := by change 4 * (s / 4) = s; ring
              have hw1_eq : w' 1 = t := rfl
              have hEq := close2_strip_sheet_eq fam k false (w := w')
                (by rw [h4w0]; linarith only [hy1, hr_ρ])
                (by rw [hw1_eq]; linarith only [hy0, hr_ρ])
              simp only [Bool.false_eq_true, ↓reduceIte] at hEq; rw [h4w0, hw1_eq] at hEq; rw [hEq]
              exact (A.F (pairArcIndex A fam.D.pair (k, false))).extMap_eq (u', ⟨0, mem_closedBall_self zero_le_one⟩)
            have hne_iu : (i, u) ≠ (pairArcIndex A fam.D.pair (k, false), u') := by
              intro hEq_p
              have hi_eq : pairArcIndex A fam.D.pair (k, true) = pairArcIndex A fam.D.pair (k, false) := (Prod.mk.inj hEq_p).1
              have hu_eq : u.1 = u'.1 := congrArg Subtype.val (Prod.mk.inj hEq_p).2
              exact Set.disjoint_left.mp (close2StripOpenBox_disjoint fam (by simp) hi_eq) hu_box (hu_eq ▸ hw'_box)
            obtain ⟨l, sb, hcas⟩ := fam.D.covers i (pairArcIndex A fam.D.pair (k, false)) u u' hne_iu hEq_core
            have hpt_eq : (A.F i).core u = (A.F (fam.D.pair k).firstDisc).core ((fam.D.pair k).firstPoint sb) := by
              have hloc : ∀ (b' : Bool), (fam.D.pair l).endpoint b' sb = (i, u) → (l, b') = (k, true) := fun b' hpt => by
                have hidx : pairArcIndex A fam.D.pair (l, b') = i := by
                  have := congrArg Prod.fst hpt; cases b' <;> exact this
                rcases hu_box with ⟨w, ⟨_, hw1⟩, hwu⟩
                have hu_end : u.1 = fam.D.stripMap l b' (WithLp.toLp 2 ![(if sb then 1 / 4 else -(1 / 4) : ℝ), fam.D.stripY l b']) := by
                  have h2 := congrArg Prod.snd hpt; rw [← congrArg Subtype.val h2]
                  cases sb; exact (fam.D.stripLo l b').symm; exact (fam.D.stripHi l b').symm
                rw [close2StripDiffeo_apply] at hwu
                rw [← hwu, fam.D.stripMap_same k l true b' hidx.symm] at hu_end
                have hy := congrArg (fun q : Euc 2 => q 1) ((fam.D.stripMap l b').injective hu_end)
                change fam.D.stripY k true + w 1 = fam.D.stripY l b' at hy
                by_contra hne'
                have hsep := fam.D.stripSep k l true b' (Ne.symm hne') hidx.symm
                have hdiff : |fam.D.stripY k true - fam.D.stripY l b'| = |w 1| := by
                  rw [show fam.D.stripY k true - fam.D.stripY l b' = -(w 1) by linarith only [hy], abs_neg]
                linarith only [hsep, hdiff, hw1, fam.D.stripMargin_pos k true]
              rcases hcas with ⟨h1, _⟩ | ⟨_, h2⟩
              · have hl := hloc true h1
                have hlk : l = k := (Prod.mk.inj hl).1
                subst hlk
                have hu_p : u = (fam.D.pair l).firstPoint sb := (Prod.mk.inj h1).2.symm
                rw [hu_p]; rfl
              · have := hloc false h2; cases (Prod.mk.inj this).2
            let dp : Euc4 := handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm
              (if sb then fingerPosPt else fingerNegPt)))
            have hdp_mem : dp ∈ close2SheetF ∩ close2SheetG := by
              rw [close2SheetF_inter_close2SheetG_eq]; cases sb <;> simp [dp]
            have hdp_dom : dp ∈ close2CollarDomain := by
              let hp := Outer.euc4ToHandleInterior (twistedWhitneyModel.symm (if sb then fingerPosPt else fingerNegPt))
              have hhv : ‖(hp.2 : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 hp.2
              have hhu1 : ‖(hp.1 : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 hp.1
              have hgt : 1 / 2 < ‖(euc4ToEuc2Prod dp).1‖ :=
                close2Sheets_norm_u_gt_half (Or.inl hdp_mem.1) (by rw [euc4ToEuc2Prod_handleToEuc4]; linarith only [hhv])
              exact ⟨by linarith only [hgt],
                     by rw [euc4ToEuc2Prod_handleToEuc4]; linarith only [hhu1],
                     by rw [euc4ToEuc2Prod_handleToEuc4]; linarith only [hhv]⟩
            have hdp_col : (fam.item k).collarExt dp = (A.F (fam.D.pair k).firstDisc).core ((fam.D.pair k).firstPoint sb) := by
              rw [(fam.item k).collarExt_def dp]
              have hce_dp : close2CollarEmbed r_e dp = mkEuc4 0 (if sb then 1 else -1) 0 0 := by
                cases sb; exact (close2CollarEmbed_doublePoints hr_pos hr_le).2
                exact (close2CollarEmbed_doublePoints hr_pos hr_le).1
              rw [hce_dp, topTwistDiffeo_eq_self_of_abs_ge (fam.W k).m (by cases sb <;> norm_num)]
              have hEq := close2_strip_sheet_eq fam k true (w := mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0)
                (by cases sb <;> norm_num <;> linarith [(fam.hρ k).1])
                (by simp; linarith [(fam.hρ k).1])
              simp only [↓reduceIte] at hEq
              have harg : parabSheetF (WithLp.toLp 2 ![4 * (mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0) 0,
                  if fam.b k then -(mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0) 1 else (mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0) 1])
                = mkEuc4 0 (if sb then 1 else -1) 0 0 := by
                cases sb <;> cases fam.b k <;> ext j <;> fin_cases j <;> simp [parabSheetF, mkEuc4, mkEuc2]
              rw [← harg, hEq]
              have hbase : close2StripDiffeo fam k true (mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0) =
                  ((fam.D.pair k).firstPoint sb : Euc 2) := by
                rw [close2StripDiffeo_apply]
                have h2 : mkEuc2 ((mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0) 0)
                      (fam.D.stripY k true + (mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0) 1) =
                    WithLp.toLp 2 ![(if sb then 1 / 4 else -(1 / 4) : ℝ), fam.D.stripY k true] := by
                  ext j; fin_cases j <;> simp [mkEuc2]
                rw [h2]; cases sb; exact fam.D.stripLo k true; exact fam.D.stripHi k true
              rw [hbase]
              exact (A.F (fam.D.pair k).firstDisc).extMap_eq ((fam.D.pair k).firstPoint sb, ⟨0, mem_closedBall_self zero_le_one⟩)
            have hx_eq_dp : x = dp := (fam.item k).collarExt_injOn hx_dom hdp_dom (hcol_eq.trans (hpt_eq.trans hdp_col.symm))
            rw [hx_eq_dp]; exact hdp_mem.1
      let w_x : Euc 2 := if side then
          mkEuc2 (close2CollarEmbed r_e x 1 / 4) (if fam.b k then -close2CollarEmbed r_e x 3 else close2CollarEmbed r_e x 3)
        else mkEuc2 (close2CollarEmbed r_e x 1 / 4) (close2CollarEmbed r_e x 0)
      have hce_wx : close2CollarEmbed r_e x = S.sheetOfW w_x := by
        rw [S.hsheet_def]
        cases side
        · rcases (close2CollarEmbed_mem_parabSheetG_iff hr_pos hr_le x).mpr hx_on_side with ⟨qG, hqG⟩
          have h0 : qG 0 = close2CollarEmbed r_e x 0 := by have := congrArg (fun p : Euc4 => p 0) hqG; simpa [r_e, parabSheetG] using this
          have h1 : qG 1 = close2CollarEmbed r_e x 1 := by have := congrArg (fun p : Euc4 => p 1) hqG; simpa [r_e, parabSheetG] using this
          rw [← hqG]; ext j; fin_cases j <;> simp [w_x, parabSheetG, mkEuc2, h0, h1] <;> ring
        · rcases (close2CollarEmbed_mem_parabSheetF_iff hr_pos hr_le x).mpr hx_on_side with ⟨qF, hqF⟩
          have h1 : qF 0 = close2CollarEmbed r_e x 1 := by have := congrArg (fun p : Euc4 => p 1) hqF; simpa [r_e, parabSheetF] using this
          have h3 : qF 1 = close2CollarEmbed r_e x 3 := by have := congrArg (fun p : Euc4 => p 3) hqF; simpa [r_e, parabSheetF] using this
          rw [← hqF]; cases hb : fam.b k <;> ext j <;> fin_cases j <;> simp [w_x, hb, parabSheetF, mkEuc2, h1, h3] <;> ring
      have hwx_Rw : w_x ∈ S.R_w := by rw [S.hRw_eq]; exact ⟨x, ⟨hx_box, hx_on_side⟩, hce_wx⟩
      have hwx_Uw : w_x ∈ S.U_w := S.hRw_sub_Uw hwx_Rw
      have hwx_Bop : w_x ∈ S.B_op := S.hUw_Bop w_x hwx_Uw
      rw [S.hB_op_def] at hwx_Bop
      let u_x : ClosedD2 := ⟨φ w_x, ball_subset_closedBall (close2StripOpenBox_subset_openD2 fam k side ⟨w_x, hwx_Bop, rfl⟩)⟩
      have hcore_ux : (A.F i).core u_x = (A.F i).core u := by
        have h1 : (A.F i).core u_x = (fam.item k).collarExt (S.γ_w w_x) := by
          rw [S.hγw_col_eq w_x hwx_Uw]
          exact ((A.F i).extMap_eq (u_x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        have hγx : S.γ_w w_x = x := by rw [S.hγw_def]; dsimp only; rw [← hce_wx, S.hece_apply x hx_dom]
        rw [h1, hγx, hcol_eq]
      have hu_eq : u_x = u := close2_core_injOn_stripClosedBox fam k side u_x u
        ⟨w_x, ⟨hwx_Bop.1.le, hwx_Bop.2.le⟩, rfl⟩
        (by rcases hu_box with ⟨w, hw, hwu⟩; exact ⟨w, ⟨hw.1.le, hw.2.le⟩, hwu⟩) hcore_ux
      have hwu : φ.symm u.1 = w_x := by
        have : u.1 = φ w_x := (congrArg Subtype.val hu_eq).symm
        rw [this, φ.symm_apply_apply]
      rw [hwu]; exact hwx_Rw
    have hint_eq : interior C_disc = φ '' interior S.C_w := (φ.image_interior S.C_w).symm
    rw [hint_eq]
    exact ⟨φ.symm u.1, S.hRw_int_Cw hw_in_Rw, φ.apply_symm_apply u.1⟩
  · rintro u ⟨w, hwCw, hwu⟩
    have hwU := S.hCw_sub_Uw hwCw
    have hcol_u : (fam.item k).collarExt (S.γ_w w) = (A.F i).core u := by
      rw [S.hγw_col_eq w hwU, hwu]
      exact (A.F i).extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    dsimp only [γ_disc]; rw [← hwu, φ.symm_apply_apply]; constructor
    · intro hbox
      let p : outerCollarAnnulus :=
        ⟨(⟨(euc4ToEuc2Prod (S.γ_w w)).1, mem_closedBall_zero_iff.mpr hbox.2.1⟩,
          ⟨(euc4ToEuc2Prod (S.γ_w w)).2, mem_closedBall_zero_iff.mpr hbox.2.2⟩), hbox.1⟩
      refine ⟨p, ?_⟩
      rw [← (fam.item k).collarExt_eq p, show handleToEuc4 p.1 = S.γ_w w from euc2ProdToEuc4_euc4ToEuc2Prod _, hcol_u]
    · rintro ⟨p, hp⟩
      have hx_dom : handleToEuc4 p.1 ∈ close2CollarDomain := outerCollarAnnulus_mem_close2CollarDomain p
      have hEq : S.γ_w w = handleToEuc4 p.1 :=
        (fam.item k).collarExt_injOn (S.hγw_dom w hwU) hx_dom (hcol_u.trans (hp.symm.trans ((fam.item k).collarExt_eq p).symm))
      rw [hEq]; refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_handleToEuc4]
      · exact p.2
      · exact norm_le_one_of_closedD2 p.1.1
      · exact norm_le_one_of_closedD2 p.1.2

/-- **Existence of Per-Strip Polar Normal Patch** for every Whitney pair `k` and side `side : Bool`. -/
theorem exists_close2StripPatch (fam : Close2CollarCornerFamily A) (k : fam.D.κ) (side : Bool) :
    Nonempty (Close2StripPatch fam k side) := by
  classical
  obtain ⟨S⟩ := exists_close2StripLocalSetup fam k side
  set i := pairArcIndex A fam.D.pair (k, side)
  let φ : Euc 2 ≃ₜ Euc 2 := close2StripDiffeo fam k side
  have hφ_cd : ContDiff ℝ ∞ φ := contDiff_close2StripDiffeo fam k side
  have hφinv_cd : ContDiff ℝ ∞ φ.symm := contDiff_close2StripDiffeo_symm fam k side
  have hφ_bij : ∀ w, Function.Bijective (fderiv ℝ φ w) := bijective_fderiv_close2StripDiffeo fam k side
  have hφinv_bij : ∀ u, Function.Bijective (fderiv ℝ φ.symm u) := bijective_fderiv_close2StripDiffeo_symm fam k side
  let Lφ := stage3StripBaseLift φ
  let Lφinv := stage3StripBaseLift φ.symm
  have hLφ_reg := stage3_strip_baseLift_regular φ hφ_cd hφ_bij
  have hLφinv_reg := stage3_strip_baseLift_regular φ.symm hφinv_cd hφinv_bij
  have hLφ_inv : ∀ z, Lφ (Lφinv z) = z := fun z => by
    unfold Lφ Lφinv stage3StripBaseLift
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, φ.apply_symm_apply, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hLφinv_inv : ∀ z, Lφinv (Lφ z) = z := fun z => by
    unfold Lφ Lφinv stage3StripBaseLift
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, φ.symm_apply_apply, euc2ProdToEuc4_euc4ToEuc2Prod]
  obtain ⟨hFloc_cd, hFloc_core, hFloc_bij⟩ := close2_strip_local_fderiv_bij S
  let F_loc_w : Euc 2 × Euc 2 → Euc4 := fun p => Lφinv (S.e_Fi ((fam.item k).collarExt (S.PolW p)))
  obtain ⟨σ, G_w, K_supp_w, c₀_raw, K_lip_w, hσ, hGw_cd, hKw_cpt, hKw_Vw, hc₀_raw_pos, hKlipw_pos,
    hGw_core, hGw_off, hGw_Cw, hGw_inj, hGw_bij, hGw_lip⟩ :=
    close2_exists_local_normal_patch_reframe_centered S.hCw_cpt S.hCw_conv S.hwc_Cw S.hVw_open S.hCw_Vw
      S.hVw_open subset_rfl S.hr_loc_pos hFloc_cd hFloc_core hFloc_bij
  obtain ⟨ε_box, hε_box_pos, hGw_stay_w⟩ : ∃ ε > 0, ∀ w ∈ K_supp_w, ∀ v : Euc 2, ‖v‖ < ε →
      (euc4ToEuc2Prod (G_w (euc2ProdToEuc4 (w, v)))).1 ∈ S.B_op := by
    let K_ts : Set Euc4 := (fun w : Euc 2 => euc2ProdToEuc4 (w, 0)) '' K_supp_w
    have hK_ts_cpt : IsCompact K_ts :=
      hKw_cpt.image (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))
    let U_st : Set Euc4 := (fun z : Euc4 => (euc4ToEuc2Prod (G_w z)).1) ⁻¹' S.B_op
    have hUst_open : IsOpen U_st :=
      S.hB_op_open.preimage ((continuous_fst.comp continuous_euc4ToEuc2Prod).comp hGw_cd.continuous)
    have hsub : K_ts ⊆ U_st := by
      rintro _ ⟨w, hw, rfl⟩
      change (euc4ToEuc2Prod (G_w (euc2ProdToEuc4 (w, 0)))).1 ∈ S.B_op
      rw [hGw_core, euc4ToEuc2Prod_euc2ProdToEuc4]; exact S.hUw_Bop w (S.hVw_Uw (hKw_Vw hw))
    have hcov : ∀ z ∈ K_ts, ∃ δ > 0, Metric.ball z (2 * δ) ⊆ U_st := fun z hz => by
      obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hUst_open z (hsub hz)
      exact ⟨r / 2, half_pos hr, by simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hb⟩
    choose δ hδ_pos hδ_sub using hcov
    obtain ⟨fin, hfin⟩ := hK_ts_cpt.elim_finite_subcover
      (fun z : K_ts => Metric.ball z.1 (δ z.1 z.2)) (fun _ => Metric.isOpen_ball)
      (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hδ_pos z hz)⟩)
    by_cases hemp : fin.Nonempty
    · let ε := fin.inf' hemp (fun z => δ z.1 z.2)
      have hε_pos : 0 < ε := (Finset.lt_inf'_iff hemp).mpr fun z _ => hδ_pos z.1 z.2
      refine ⟨ε, hε_pos, fun w hw v hv => ?_⟩
      obtain ⟨c, hcfin, hzc⟩ := mem_iUnion₂.mp (hfin ⟨w, hw, rfl⟩)
      have hε_le : ε ≤ δ c.1 c.2 := Finset.inf'_le (fun z => δ z.1 z.2) hcfin
      have hdist : dist (euc2ProdToEuc4 (w, v)) (euc2ProdToEuc4 (w, 0)) = ‖v‖ := by
        rw [dist_eq_norm]
        have hsq : ‖euc2ProdToEuc4 (w, v) - euc2ProdToEuc4 (w, 0)‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [euc2ProdToEuc4, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 (w, v) - euc2ProdToEuc4 (w, 0)), norm_nonneg v]
      exact hδ_sub c.1 c.2 (lt_of_le_of_lt (dist_triangle _ _ c.1) (by linarith [hdist, hv, Metric.mem_ball.mp hzc, hε_le]))
    · refine ⟨1, zero_lt_one, fun w hw _ _ => ?_⟩
      obtain ⟨c, hcfin, _⟩ := mem_iUnion₂.mp (hfin ⟨w, hw, rfl⟩)
      exact absurd ⟨c, hcfin⟩ hemp
  let c₀ : ℝ := min c₀_raw (min (S.r_loc / 3) (ε_box / 4))
  have hc₀_pos : 0 < c₀ := lt_min hc₀_raw_pos (lt_min (div_pos S.hr_loc_pos (by norm_num)) (by positivity))
  have hc₀_le_raw : c₀ ≤ c₀_raw := min_le_left _ _
  have hc₀_lt_rloc : 2 * c₀ < S.r_loc := by
    have : c₀ ≤ S.r_loc / 3 := (min_le_right _ _).trans (min_le_left _ _); linarith only [this, S.hr_loc_pos]
  have hc₀_lt_box : 3 * c₀ < ε_box := by
    have : c₀ ≤ ε_box / 4 := (min_le_right _ _).trans (min_le_right _ _); linarith only [this, hε_box_pos]
  let G_arc : Euc4 → Euc4 := fun z => Lφ (G_w (Lφinv z))
  have hG_arc_cd : ContDiff ℝ ∞ G_arc := hLφ_reg.1.comp (hGw_cd.comp hLφinv_reg.1)
  have hLφ_fst : ∀ z, (euc4ToEuc2Prod (Lφ z)).1 = φ (euc4ToEuc2Prod z).1 := fun z => by
    unfold Lφ stage3StripBaseLift; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hLφinv_fst : ∀ z, (euc4ToEuc2Prod (Lφinv z)).1 = φ.symm (euc4ToEuc2Prod z).1 := fun z => by
    unfold Lφinv stage3StripBaseLift; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hLφinv_snd : ∀ z, (euc4ToEuc2Prod (Lφinv z)).2 = (euc4ToEuc2Prod z).2 := fun z => by
    unfold Lφinv stage3StripBaseLift; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  let C_disc : Set (Euc 2) := φ '' S.C_w
  let K_supp : Set (Euc 2) := φ '' K_supp_w
  let γ_disc : Euc 2 → Euc4 := fun u => S.γ_w (φ.symm u)
  let K_lip_box : Set Euc4 := (fun p : Euc 2 × Euc 2 => euc2ProdToEuc4 p) ''
    ((Metric.closedBall (0 : Euc 2) 1) ×ˢ Metric.closedBall (0 : Euc 2) (2 * c₀))
  have hKlb_cpt : IsCompact K_lip_box :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image contDiff_euc2ProdToEuc4_Boost.continuous
  obtain ⟨M_lip, hM_lip⟩ := (hKlb_cpt.image (hG_arc_cd.continuous_fderiv (by simp)).norm).bddAbove
  let K_lip : ℝ := max M_lip 1
  have hK_lip_pos : 0 < K_lip := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKlb_conv : Convex ℝ K_lip_box := by
    let L : Euc 2 × Euc 2 →ₗ[ℝ] Euc4 :=
      { toFun := euc2ProdToEuc4
        map_add' := fun a b => by ext j; fin_cases j <;> rfl
        map_smul' := fun c a => by ext j; fin_cases j <;> rfl }
    exact ((convex_closedBall _ _).prod (convex_closedBall _ _)).linear_image L
  have hG_arc_core : ∀ u : Euc 2, G_arc (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := fun u => by
    dsimp only [G_arc, Lφ, Lφinv, stage3StripBaseLift]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hGw_core, euc4ToEuc2Prod_euc2ProdToEuc4, φ.apply_symm_apply]
  have hG_arc_off : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∉ K_supp → G_arc z = z := fun z hz => by
    have hz' : (euc4ToEuc2Prod (Lφinv z)).1 ∉ K_supp_w := fun h =>
      hz ⟨φ.symm (euc4ToEuc2Prod z).1, by rwa [← hLφinv_fst], φ.apply_symm_apply _⟩
    dsimp only [G_arc]; rw [hGw_off _ hz', hLφ_inv]
  have hK_sub_box : K_supp ⊆ close2StripOpenBox fam k side := by
    rintro _ ⟨w, hw, rfl⟩
    have hwB := S.hUw_Bop w (S.hVw_Uw (hKw_Vw hw))
    rw [S.hB_op_def] at hwB; exact ⟨w, hwB, rfl⟩
  have hC_sub_box : C_disc ⊆ close2StripOpenBox fam k side := by
    rintro _ ⟨w, hw, rfl⟩
    have hwB := S.hUw_Bop w (S.hCw_sub_Uw hw)
    rw [S.hB_op_def] at hwB; exact ⟨w, hwB, rfl⟩
  have hG_arc_lip : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).2‖ ≤ 2 * c₀ →
      ‖G_arc z - euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0)‖ ≤ K_lip * ‖(euc4ToEuc2Prod z).2‖ := fun z hz => by
    set u := (euc4ToEuc2Prod z).1
    set v := (euc4ToEuc2Prod z).2
    have hdist_eq : ‖z - euc2ProdToEuc4 (u, 0)‖ = ‖v‖ := by
      have hsq : ‖z - euc2ProdToEuc4 (u, 0)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [u, v, euc4ToEuc2Prod, euc2ProdToEuc4, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith only [hsq, norm_nonneg (z - euc2ProdToEuc4 (u, 0)), norm_nonneg v]
    by_cases hu : u ∈ K_supp
    · have hu_open : u ∈ OpenD2 := close2StripOpenBox_subset_openD2 fam k side (hK_sub_box hu)
      have hu_cb : u ∈ Metric.closedBall (0 : Euc 2) 1 := ball_subset_closedBall hu_open
      have hz_box : z ∈ K_lip_box := ⟨(u, v), ⟨hu_cb, mem_closedBall_zero_iff.mpr hz⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      have hz0_box : euc2ProdToEuc4 (u, 0) ∈ K_lip_box :=
        ⟨(u, 0), ⟨hu_cb, Metric.mem_closedBall_self (by positivity)⟩, rfl⟩
      have hmv := hKlb_conv.norm_image_sub_le_of_norm_fderiv_le
        (fun w _ => hG_arc_cd.differentiable (by simp) w)
        (fun w hw => (hM_lip ⟨w, hw, rfl⟩).trans (le_max_left M_lip 1)) hz0_box hz_box
      rw [hG_arc_core u, hdist_eq] at hmv; exact hmv
    · rw [hG_arc_off z hu, hdist_eq]; exact le_mul_of_one_le_left (norm_nonneg v) (le_max_right _ _)
  have hv_norm_eq : ∀ v : Euc 2, ‖mkEuc2 (v 0) (σ * v 1)‖ = ‖v‖ := fun v => by
    have hsq : ‖mkEuc2 (v 0) (σ * v 1)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      rcases hσ with h | h <;> (rw [h]; simp [mkEuc2, Real.norm_eq_abs, sq_abs])
    nlinarith only [hsq, norm_nonneg (mkEuc2 (v 0) (σ * v 1)), norm_nonneg v]
  have hPolar_dom : ∀ u ∈ C_disc, ∀ v : Euc 2, ‖v‖ ≤ 2 * c₀ →
      close2PolarFrame (!side) (γ_disc u) (mkEuc2 (v 0) (σ * v 1)) ∈ close2CollarDomain := by
    rintro _ ⟨w, hwCw, rfl⟩ v hv
    have hM := S.hVw_maps_M w (S.hCw_Vw hwCw) (mkEuc2 (v 0) (σ * v 1)) (by rw [hv_norm_eq]; exact hv.trans_lt hc₀_lt_rloc)
    rw [S.hM_open_def, S.hPolW_def] at hM
    simpa [γ_disc] using hM.1
  have hPolar_eq : ∀ u ∈ C_disc, ∀ v : Euc 2, ‖v‖ ≤ 2 * c₀ →
      (A.F i).extMap (G_arc (euc2ProdToEuc4 (u, v))) =
        (fam.item k).collarExt (close2PolarFrame (!side) (γ_disc u) (mkEuc2 (v 0) (σ * v 1))) := by
    rintro _ ⟨w, hwCw, rfl⟩ v hv
    have hM := S.hVw_maps_M w (S.hCw_Vw hwCw) (mkEuc2 (v 0) (σ * v 1)) (by rw [hv_norm_eq]; exact hv.trans_lt hc₀_lt_rloc)
    rw [S.hM_open_def] at hM
    have hGarc_eq : G_arc (euc2ProdToEuc4 (φ w, v)) =
        S.e_Fi ((fam.item k).collarExt (close2PolarFrame (!side) (S.γ_w w) (mkEuc2 (v 0) (σ * v 1)))) := by
      dsimp only [G_arc]
      have harg : Lφinv (euc2ProdToEuc4 (φ w, v)) = euc2ProdToEuc4 (w, v) := by
        unfold Lφinv stage3StripBaseLift; rw [euc4ToEuc2Prod_euc2ProdToEuc4, φ.symm_apply_apply]
      rw [harg, hGw_Cw w hwCw v (hv.trans (by linarith only [hc₀_le_raw]))]
      dsimp only [F_loc_w]; rw [S.hPolW_def]; exact hLφ_inv _
    rw [hGarc_eq]
    have hmem_tgt : S.e_Fi ((fam.item k).collarExt (close2PolarFrame (!side) (S.γ_w w) (mkEuc2 (v 0) (σ * v 1)))) ∈ S.Ω_F := by
      rw [← S.heFi_tgt]; rw [S.hPolW_def] at hM; exact S.e_Fi.map_source hM.2
    rw [S.hPolW_def] at hM
    rw [← S.heFi_symm _ hmem_tgt, S.e_Fi.left_inv hM.2]
    simp [γ_disc]
  have hPolar_inj : Set.InjOn (fun z : Euc4 => (A.F i).extMap (G_arc z))
      {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ C_disc ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 2 * c₀} := by
    intro z₁ hz₁ z₂ hz₂ hEq
    rcases hz₁.1 with ⟨w₁, hw₁, hw₁_eq⟩
    rcases hz₂.1 with ⟨w₂, hw₂, hw₂_eq⟩
    have hM₁ := S.hVw_maps_M w₁ (S.hCw_Vw hw₁) (mkEuc2 ((euc4ToEuc2Prod z₁).2 0) (σ * (euc4ToEuc2Prod z₁).2 1))
      (by rw [hv_norm_eq]; exact hz₁.2.trans_lt hc₀_lt_rloc)
    have hM₂ := S.hVw_maps_M w₂ (S.hCw_Vw hw₂) (mkEuc2 ((euc4ToEuc2Prod z₂).2 0) (σ * (euc4ToEuc2Prod z₂).2 1))
      (by rw [hv_norm_eq]; exact hz₂.2.trans_lt hc₀_lt_rloc)
    rw [S.hM_open_def] at hM₁ hM₂
    have hG₁ : G_arc z₁ = S.e_Fi ((fam.item k).collarExt (S.PolW (w₁, mkEuc2 ((euc4ToEuc2Prod z₁).2 0) (σ * (euc4ToEuc2Prod z₁).2 1)))) := by
      have hz₁_eq : z₁ = euc2ProdToEuc4 (φ w₁, (euc4ToEuc2Prod z₁).2) := by
        rw [hw₁_eq]; exact (euc2ProdToEuc4_euc4ToEuc2Prod z₁).symm
      conv_lhs => rw [hz₁_eq]
      dsimp only [G_arc]
      have harg : Lφinv (euc2ProdToEuc4 (φ w₁, (euc4ToEuc2Prod z₁).2)) = euc2ProdToEuc4 (w₁, (euc4ToEuc2Prod z₁).2) := by
        unfold Lφinv stage3StripBaseLift; rw [euc4ToEuc2Prod_euc2ProdToEuc4, φ.symm_apply_apply]
      rw [harg, hGw_Cw w₁ hw₁ _ (hz₁.2.trans (by linarith only [hc₀_le_raw]))]; exact hLφ_inv _
    have hG₂ : G_arc z₂ = S.e_Fi ((fam.item k).collarExt (S.PolW (w₂, mkEuc2 ((euc4ToEuc2Prod z₂).2 0) (σ * (euc4ToEuc2Prod z₂).2 1)))) := by
      have hz₂_eq : z₂ = euc2ProdToEuc4 (φ w₂, (euc4ToEuc2Prod z₂).2) := by
        rw [hw₂_eq]; exact (euc2ProdToEuc4_euc4ToEuc2Prod z₂).symm
      conv_lhs => rw [hz₂_eq]
      dsimp only [G_arc]
      have harg : Lφinv (euc2ProdToEuc4 (φ w₂, (euc4ToEuc2Prod z₂).2)) = euc2ProdToEuc4 (w₂, (euc4ToEuc2Prod z₂).2) := by
        unfold Lφinv stage3StripBaseLift; rw [euc4ToEuc2Prod_euc2ProdToEuc4, φ.symm_apply_apply]
      rw [harg, hGw_Cw w₂ hw₂ _ (hz₂.2.trans (by linarith only [hc₀_le_raw]))]; exact hLφ_inv _
    have hm₁ : G_arc z₁ ∈ S.Ω_F := by rw [hG₁, ← S.heFi_tgt]; exact S.e_Fi.map_source hM₁.2
    have hm₂ : G_arc z₂ ∈ S.Ω_F := by rw [hG₂, ← S.heFi_tgt]; exact S.e_Fi.map_source hM₂.2
    have hGeq : G_arc z₁ = G_arc z₂ := S.hΩF_inj hm₁ hm₂ hEq
    have hGw_eq : G_w (Lφinv z₁) = G_w (Lφinv z₂) := by
      have := congrArg Lφinv hGeq; simpa [G_arc, hLφinv_inv] using this
    have hL_eq : Lφinv z₁ = Lφinv z₂ := hGw_inj
      (by change ‖(euc4ToEuc2Prod (Lφinv z₁)).2‖ < 3 * c₀_raw; rw [hLφinv_snd]; linarith only [hz₁.2, hc₀_pos, hc₀_le_raw])
      (by change ‖(euc4ToEuc2Prod (Lφinv z₂)).2‖ < 3 * c₀_raw; rw [hLφinv_snd]; linarith only [hz₂.2, hc₀_pos, hc₀_le_raw]) hGw_eq
    have := congrArg Lφ hL_eq; simpa [hLφ_inv] using this
  obtain ⟨hCol_in_intC, hγ_box_iff⟩ := close2_strip_col_in_intC S
  exact ⟨{
    C_disc := C_disc, K_supp := K_supp, σ := σ, hσ := hσ, G_arc := G_arc, γ_disc := γ_disc
    c₀ := c₀, K_lip := K_lip, hc₀_pos := hc₀_pos, hK_lip_pos := hK_lip_pos
    hC_cpt := S.hCw_cpt.image φ.continuous, hC_sub_box := hC_sub_box
    hK_cpt := hKw_cpt.image φ.continuous, hK_sub_box := hK_sub_box
    hG_cd := hG_arc_cd, hG_core := hG_arc_core, hG_off := hG_arc_off
    hG_inj := fun z₁ hz₁ z₂ hz₂ hEq => by
      have hGw_eq : G_w (Lφinv z₁) = G_w (Lφinv z₂) := by
        have := congrArg Lφinv hEq; simpa [G_arc, hLφinv_inv] using this
      have hL_eq : Lφinv z₁ = Lφinv z₂ := hGw_inj
        (by change ‖(euc4ToEuc2Prod (Lφinv z₁)).2‖ < 3 * c₀_raw; rw [hLφinv_snd]; exact hz₁.trans_le (by linarith only [hc₀_le_raw]))
        (by change ‖(euc4ToEuc2Prod (Lφinv z₂)).2‖ < 3 * c₀_raw; rw [hLφinv_snd]; exact hz₂.trans_le (by linarith only [hc₀_le_raw])) hGw_eq
      have := congrArg Lφ hL_eq; simpa [hLφ_inv] using this
    hG_bij := fun z hz => by
      have h1 := (hLφ_reg.1.differentiable (by simp) (G_w (Lφinv z))).hasFDerivAt
      have h2 := (hGw_cd.differentiable (by simp) (Lφinv z)).hasFDerivAt
      have h3 := (hLφinv_reg.1.differentiable (by simp) z).hasFDerivAt
      have hcomp := (h1.comp z (h2.comp z h3)).fderiv
      change Function.Bijective (fderiv ℝ (Lφ ∘ (G_w ∘ Lφinv)) z)
      rw [hcomp]
      exact (hLφ_reg.2 _).comp ((hGw_bij (Lφinv z) (by rw [hLφinv_snd]; exact hz.trans_le (by linarith only [hc₀_le_raw]))).comp (hLφinv_reg.2 z))
    hG_stay_box := by
      rintro _ ⟨w, hw, rfl⟩ v hv
      have harg : Lφinv (euc2ProdToEuc4 (φ w, v)) = euc2ProdToEuc4 (w, v) := by
        unfold Lφinv stage3StripBaseLift; rw [euc4ToEuc2Prod_euc2ProdToEuc4, φ.symm_apply_apply]
      dsimp only [G_arc]; rw [harg, hLφ_fst]
      have hst := hGw_stay_w w hw v (hv.trans hc₀_lt_box)
      rw [S.hB_op_def] at hst; exact ⟨_, hst, rfl⟩
    hG_lip := hG_arc_lip
    hCol_in_intC := hCol_in_intC
    hγ_mem := by
      rintro _ ⟨w, hwCw, rfl⟩
      have hγu : γ_disc (φ w) = S.γ_w w := by dsimp only [γ_disc]; rw [φ.symm_apply_apply]
      rw [hγu]
      refine ⟨S.hγw_dom w (S.hCw_sub_Uw hwCw), ?_⟩
      have hsh := S.hγw_sheet w (S.hCw_sub_Uw hwCw)
      cases side <;> simpa using hsh
    hγ_box_iff := hγ_box_iff
    hPolar_dom := hPolar_dom
    hPolar_eq := hPolar_eq
    hPolar_inj := hPolar_inj
  }⟩

end StripPolarPatches

/-! ## Section 3: Global Polar-Reframed Disc Family `A_polar` -/

section PolarReframedFamily

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- Bundled polar-reframed Casson disc family `A_polar`, ready for Step 2 radial thinning in `Close2_03C`. -/
structure Close2PolarReframedFamily (fam : Close2CollarCornerFamily A) where
  patch : ∀ (k : fam.D.κ) (side : Bool), Close2StripPatch fam k side
  c_0 : ι → ℝ
  δ_0 : ι → ℝ
  hc0_pos : ∀ i, 0 < c_0 i
  hc0_lt1 : ∀ i, c_0 i < 1
  hδ0_pos : ∀ i, 0 < δ_0 i
  hδ0_lt4 : ∀ i, δ_0 i < 1 / 4
  hc0_le_patch : ∀ k side, c_0 (pairArcIndex A fam.D.pair (k, side)) ≤ (patch k side).c₀
  hC_inside_flat : ∀ k side, (patch k side).C_disc ⊆
    Metric.closedBall (0 : Euc 2) (1 - 2 * δ_0 (pairArcIndex A fam.D.pair (k, side)))
  A_polar : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))
  core_eq : ∀ i, (A_polar.F i).core = (A.F i).core
  G_eq : A_polar.G = A.G
  extMap_on_C : ∀ (k : fam.D.κ) (side : Bool) (u : Euc 2) (v : Euc 2),
    u ∈ (patch k side).C_disc → ‖v‖ ≤ 1 →
    (A_polar.F (pairArcIndex A fam.D.pair (k, side))).extMap (euc2ProdToEuc4 (u, v)) =
      (fam.item k).collarExt (close2PolarFrame (!side) ((patch k side).γ_disc u)
        (mkEuc2 (c_0 (pairArcIndex A fam.D.pair (k, side)) * v 0)
          ((patch k side).σ * (c_0 (pairArcIndex A fam.D.pair (k, side)) * v 1))))
  extMap_inj_on_C : ∀ (k : fam.D.κ) (side : Bool),
    Set.InjOn (A_polar.F (pairArcIndex A fam.D.pair (k, side))).extMap
      {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ (patch k side).C_disc ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}

open Classical in
/-- Piecewise combination of the finitely many pairwise-disjoint strip patches on disc `i`. -/
private def close2DiscPatchMap (fam : Close2CollarCornerFamily A)
    (patch : ∀ k side, Close2StripPatch fam k side) (i : ι) (z : Euc4) : Euc4 :=
  if h : ∃ a : fam.D.κ × Bool, pairArcIndex A fam.D.pair a = i ∧
      (euc4ToEuc2Prod z).1 ∈ close2StripOpenBox fam a.1 a.2 then
    (patch (Classical.choose h).1 (Classical.choose h).2).G_arc z
  else z

/-- **Unconditional Existence of Polar-Reframed Casson Family `A_polar`**! -/
theorem exists_close2PolarReframedFamily (fam : Close2CollarCornerFamily A) :
    Nonempty (Close2PolarReframedFamily fam) := by
  classical
  let patch : ∀ k side, Close2StripPatch fam k side := fun k side =>
    Classical.choice (exists_close2StripPatch fam k side)
  let G_disc : ι → Euc4 → Euc4 := close2DiscPatchMap fam patch
  have hG_on_box : ∀ (k : fam.D.κ) (side : Bool) (z : Euc4),
      (euc4ToEuc2Prod z).1 ∈ close2StripOpenBox fam k side →
      G_disc (pairArcIndex A fam.D.pair (k, side)) z = (patch k side).G_arc z := by
    intro k side z hz
    set i := pairArcIndex A fam.D.pair (k, side)
    have hex : ∃ a : fam.D.κ × Bool, pairArcIndex A fam.D.pair a = i ∧
        (euc4ToEuc2Prod z).1 ∈ close2StripOpenBox fam a.1 a.2 := ⟨(k, side), rfl, hz⟩
    dsimp only [G_disc, close2DiscPatchMap]
    simp only [hex, ↓reduceDIte]
    have hch := Classical.choose_spec hex
    have ha_eq : Classical.choose hex = (k, side) := by
      by_contra hne
      exact Set.disjoint_left.mp (close2StripOpenBox_disjoint fam hne hch.1) hch.2 hz
    rw [ha_eq]
  -- Collect finite arc set on each disc `i`:
  let Arcs (i : ι) : Finset (fam.D.κ × Bool) := (close2_finite_arcs_on_disc fam i).toFinset
  have hArcs_mem : ∀ i a, a ∈ Arcs i ↔ pairArcIndex A fam.D.pair a = i := fun i a =>
    (close2_finite_arcs_on_disc fam i).mem_toFinset
  let K_all (i : ι) : Set (Euc 2) := ⋃ a ∈ Arcs i, (patch a.1 a.2).K_supp
  let CK_all (i : ι) : Set (Euc 2) := ⋃ a ∈ Arcs i, ((patch a.1 a.2).K_supp ∪ (patch a.1 a.2).C_disc)
  have hKall_cpt (i : ι) : IsCompact (K_all i) :=
    (Arcs i).finite_toSet.isCompact_biUnion fun a _ => (patch a.1 a.2).hK_cpt
  have hCKall_cpt (i : ι) : IsCompact (CK_all i) :=
    (Arcs i).finite_toSet.isCompact_biUnion fun a _ => (patch a.1 a.2).hK_cpt.union (patch a.1 a.2).hC_cpt
  have hCKall_open (i : ι) : CK_all i ⊆ OpenD2 := by
    rintro u hu
    obtain ⟨a, _, ha⟩ := mem_iUnion₂.mp hu
    rcases ha with hK | hC
    · exact close2StripOpenBox_subset_openD2 fam a.1 a.2 ((patch a.1 a.2).hK_sub_box hK)
    · exact close2StripOpenBox_subset_openD2 fam a.1 a.2 ((patch a.1 a.2).hC_sub_box hC)
  have hG_off_Kall : ∀ i (z : Euc4), (euc4ToEuc2Prod z).1 ∉ K_all i → G_disc i z = z := by
    intro i z hz
    dsimp only [G_disc, close2DiscPatchMap]
    split_ifs with h
    · have hch := Classical.choose_spec h
      have hnot : (euc4ToEuc2Prod z).1 ∉ (patch (Classical.choose h).1 (Classical.choose h).2).K_supp := fun hk =>
        hz (mem_iUnion₂.mpr ⟨Classical.choose h, (hArcs_mem i _).mpr hch.1, hk⟩)
      exact (patch _ _).hG_off z hnot
    · rfl
  have hG_core : ∀ i (u : Euc 2), G_disc i (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := fun i u => by
    dsimp only [G_disc, close2DiscPatchMap]
    split_ifs with h
    · exact (patch _ _).hG_core u
    · rfl
  have hG_cd : ∀ i, ContDiff ℝ ∞ (G_disc i) := fun i => by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : (euc4ToEuc2Prod z).1 ∈ K_all i
    · obtain ⟨a, ha_in, ha_K⟩ := mem_iUnion₂.mp hz
      have hi_eq : pairArcIndex A fam.D.pair a = i := (hArcs_mem i a).mp ha_in
      have hbox_mem : (euc4ToEuc2Prod z).1 ∈ close2StripOpenBox fam a.1 a.2 := (patch a.1 a.2).hK_sub_box ha_K
      have hopen : IsOpen {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ close2StripOpenBox fam a.1 a.2} :=
        (isOpen_close2StripOpenBox fam a.1 a.2).preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)
      have hev : G_disc i =ᶠ[𝓝 z] (patch a.1 a.2).G_arc := by
        filter_upwards [hopen.mem_nhds hbox_mem] with w hw
        rw [← hi_eq]; exact hG_on_box a.1 a.2 w hw
      exact (patch a.1 a.2).hG_cd.contDiffAt.congr_of_eventuallyEq hev
    · have hopen : IsOpen {w : Euc4 | (euc4ToEuc2Prod w).1 ∉ K_all i} :=
        (hKall_cpt i).isClosed.isOpen_compl.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)
      have hev : G_disc i =ᶠ[𝓝 z] id := by
        filter_upwards [hopen.mem_nhds hz] with w hw; exact hG_off_Kall i w hw
      exact contDiffAt_id.congr_of_eventuallyEq hev
  -- Choose per-disc parameters `δ_0 i ∈ (0, 1/4)` and `c_0 i ∈ (0, 1/4)`!
  have hδ0_ex : ∀ i : ι, ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 4 ∧
      CK_all i ⊆ Metric.closedBall (0 : Euc 2) (1 - 2 * δ) := fun i => by
    by_cases hne : (CK_all i).Nonempty
    · obtain ⟨u₀, hu₀, hmax⟩ := (hCKall_cpt i).exists_isMaxOn hne continuous_norm.continuousOn
      have hlt1 : ‖u₀‖ < 1 := mem_ball_zero_iff.mp (hCKall_open i hu₀)
      refine ⟨min (1 / 8) ((1 - ‖u₀‖) / 4), lt_min (by norm_num) (by linarith only [hlt1]),
        lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun u hu => ?_⟩
      rw [mem_closedBall_zero_iff]
      have h1 : ‖u‖ ≤ ‖u₀‖ := hmax hu
      have h2 : min (1 / 8) ((1 - ‖u₀‖) / 4) ≤ (1 - ‖u₀‖) / 4 := min_le_right _ _
      linarith only [h1, h2, hlt1]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1 / 8, by norm_num, by norm_num, by rw [hne]; exact empty_subset _⟩
  choose δ_0 hδ0_pos hδ0_lt4 hCK_cb using hδ0_ex
  have hc0_ex : ∀ i : ι, ∃ c : ℝ, 0 < c ∧ c < 1 / 4 ∧
      (∀ a ∈ Arcs i, c ≤ (patch a.1 a.2).c₀ ∧
        (patch a.1 a.2).K_lip * c < δ_0 i ∧ (patch a.1 a.2).K_lip * c < 1 / 2) := fun i => by
    by_cases hne : (Arcs i).Nonempty
    · let val : fam.D.κ × Bool → ℝ := fun a =>
        min (patch a.1 a.2).c₀ (min (δ_0 i / (2 * (patch a.1 a.2).K_lip)) (1 / (4 * (patch a.1 a.2).K_lip)))
      have hval_pos : ∀ a ∈ Arcs i, 0 < val a := fun a _ =>
        lt_min (patch a.1 a.2).hc₀_pos (lt_min
          (div_pos (hδ0_pos i) (mul_pos (by norm_num) (patch a.1 a.2).hK_lip_pos))
          (div_pos zero_lt_one (mul_pos (by norm_num) (patch a.1 a.2).hK_lip_pos)))
      let m := (Arcs i).inf' hne val
      have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).mpr hval_pos
      refine ⟨min (1 / 8) m, lt_min (by norm_num) hm_pos, lt_of_le_of_lt (min_le_left _ _) (by norm_num),
        fun a ha => ?_⟩
      have hle_val : min (1 / 8) m ≤ val a := (min_le_right _ _).trans (Finset.inf'_le val ha)
      have hKpos := (patch a.1 a.2).hK_lip_pos
      refine ⟨hle_val.trans (min_le_left _ _), ?_, ?_⟩
      · have h1 : min (1 / 8) m ≤ δ_0 i / (2 * (patch a.1 a.2).K_lip) :=
          hle_val.trans ((min_le_right _ _).trans (min_le_left _ _))
        have h2 : (patch a.1 a.2).K_lip * min (1 / 8) m ≤ δ_0 i / 2 := by
          have := (le_div_iff₀ (mul_pos (by norm_num) hKpos)).mp h1; linarith only [this]
        linarith only [h2, hδ0_pos i]
      · have h1 : min (1 / 8) m ≤ 1 / (4 * (patch a.1 a.2).K_lip) :=
          hle_val.trans ((min_le_right _ _).trans (min_le_right _ _))
        have h2 : (patch a.1 a.2).K_lip * min (1 / 8) m ≤ 1 / 4 := by
          have := (le_div_iff₀ (mul_pos (by norm_num) hKpos)).mp h1; linarith only [this]
        linarith only [h2]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1 / 8, by norm_num, by norm_num, fun a ha => by rw [hne] at ha; exact (Finset.notMem_empty a ha).elim⟩
  choose c_0 hc0_pos hc0_lt4 hc0_bound using hc0_ex
  -- Build `Ψ_polar i z := G_disc i (normalThinMap4D (boostRadialThinProfile (c_0 i) (δ_0 i)) z)`!
  let ρ₀ (i : ι) : Euc 2 → ℝ := boostRadialThinProfile (c_0 i) (δ_0 i)
  have hρ₀_cd (i : ι) : ContDiff ℝ ∞ (ρ₀ i) :=
    contDiff_boostRadialThinProfile (hδ0_pos i) ((hδ0_lt4 i).trans (by norm_num))
  have hρ₀_pos (i : ι) (u : Euc 2) : 0 < ρ₀ i u :=
    (hc0_pos i).trans_le (boostRadialThinProfile_bounds (δ_bdy := δ_0 i) ((hc0_lt4 i).le.trans (by norm_num)) u).1
  have hρ₀_le1 (i : ι) (u : Euc 2) : ρ₀ i u ≤ 1 :=
    (boostRadialThinProfile_bounds (δ_bdy := δ_0 i) ((hc0_lt4 i).le.trans (by norm_num)) u).2
  let Ψ_polar (i : ι) (z : Euc4) : Euc4 := G_disc i (normalThinMap4D (ρ₀ i) z)
  have hΨ_cd (i : ι) : ContDiff ℝ ∞ (Ψ_polar i) := (hG_cd i).comp (contDiff_normalThinMap4D (hρ₀_cd i))
  have hΨ_core (i : ι) (u : Euc 2) : Ψ_polar i (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
    dsimp only [Ψ_polar, normalThinMap4D]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero, hG_core]
  have hΨ_bdy (i : ι) (p : attachingRegion) : Ψ_polar i (handleToEuc4 p.1) = handleToEuc4 p.1 := by
    have hnorm1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hρ1 : ρ₀ i p.1.1 = 1 := boostRadialThinProfile_eq_one (hδ0_pos i) hnorm1.ge
    have hthin : normalThinMap4D (ρ₀ i) (handleToEuc4 p.1) = handleToEuc4 p.1 := by
      unfold normalThinMap4D handleToEuc4
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only; rw [hρ1, one_smul]
    have hnot : (euc4ToEuc2Prod (handleToEuc4 p.1)).1 ∉ K_all i := fun hk => by
      rw [euc4ToEuc2Prod_handleToEuc4] at hk
      have hopen : (p.1.1 : Euc 2) ∈ OpenD2 := hCKall_open i (by
        obtain ⟨a, ha, hka⟩ := mem_iUnion₂.mp hk; exact mem_iUnion₂.mpr ⟨a, ha, Or.inl hka⟩)
      exact (mem_ball_zero_iff.mp hopen).ne hnorm1
    dsimp only [Ψ_polar]; rw [hthin, hG_off_Kall i _ hnot]
  have hΨ_handle (i : ι) (p : StandardHandle) :
      ∃ q : StandardHandle, Ψ_polar i (handleToEuc4 p) = handleToEuc4 q ∧ (p ∈ handleInterior → q ∈ handleInterior) := by
    by_cases hu : (p.1 : Euc 2) ∈ K_all i
    · obtain ⟨a, ha_in, ha_K⟩ := mem_iUnion₂.mp hu
      have hi_eq : pairArcIndex A fam.D.pair a = i := (hArcs_mem i a).mp ha_in
      have hu_cb : ‖(p.1 : Euc 2)‖ ≤ 1 - 2 * δ_0 i := mem_closedBall_zero_iff.mp
        (hCK_cb i (mem_iUnion₂.mpr ⟨a, ha_in, Or.inl ha_K⟩))
      have hρ_eq : ρ₀ i p.1.1 = c_0 i := boostRadialThinProfile_eq_c (hδ0_pos i) (by linarith only [hu_cb, hδ0_pos i])
      have hthin : normalThinMap4D (ρ₀ i) (handleToEuc4 p) = euc2ProdToEuc4 (p.1.1, c_0 i • p.2.1) := by
        unfold normalThinMap4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only; rw [hρ_eq]
      have hbox : p.1.1 ∈ close2StripOpenBox fam a.1 a.2 := (patch a.1 a.2).hK_sub_box ha_K
      have hPsi_eq : Ψ_polar i (handleToEuc4 p) = (patch a.1 a.2).G_arc (euc2ProdToEuc4 (p.1.1, c_0 i • p.2.1)) := by
        dsimp only [Ψ_polar]; rw [hthin, ← hi_eq]
        exact hG_on_box a.1 a.2 _ (by rwa [euc4ToEuc2Prod_euc2ProdToEuc4])
      have hv_norm : ‖c_0 i • (p.2 : Euc 2)‖ ≤ c_0 i := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc0_pos i)]
        exact mul_le_of_le_one_right (hc0_pos i).le (norm_le_one_of_closedD2 p.2)
      have hlip := (patch a.1 a.2).hG_lip (euc2ProdToEuc4 (p.1.1, c_0 i • p.2.1)) (by
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith only [hv_norm, (hc0_bound i a ha_in).1, hc0_pos i])
      rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hlip
      set z' := Ψ_polar i (handleToEuc4 p)
      have hdiff_le : ‖z' - euc2ProdToEuc4 (p.1.1, 0)‖ ≤ (patch a.1 a.2).K_lip * c_0 i := by
        rw [show z' = (patch a.1 a.2).G_arc (euc2ProdToEuc4 (p.1.1, c_0 i • p.2.1)) from hPsi_eq]
        exact hlip.trans (mul_le_mul_of_nonneg_left hv_norm (patch a.1 a.2).hK_lip_pos.le)
      have hdu : ‖(euc4ToEuc2Prod z').1 - p.1.1‖ ≤ ‖z' - euc2ProdToEuc4 (p.1.1, 0)‖ := by
        have hsq : ‖(euc4ToEuc2Prod z').1 - p.1.1‖ ^ 2 ≤ ‖z' - euc2ProdToEuc4 (p.1.1, 0)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp [PiLp.sub_apply, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4, Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (z' 2), sq_nonneg (z' 3)]
        nlinarith only [hsq, norm_nonneg ((euc4ToEuc2Prod z').1 - p.1.1), norm_nonneg (z' - euc2ProdToEuc4 (p.1.1, 0))]
      have hdv : ‖(euc4ToEuc2Prod z').2‖ ≤ ‖z' - euc2ProdToEuc4 (p.1.1, 0)‖ := by
        have hsq : ‖(euc4ToEuc2Prod z').2‖ ^ 2 ≤ ‖z' - euc2ProdToEuc4 (p.1.1, 0)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp [PiLp.sub_apply, euc4ToEuc2Prod, euc2ProdToEuc4, mkEuc2, mkEuc4, Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (z' 0 - p.1.1 0), sq_nonneg (z' 1 - p.1.1 1)]
        nlinarith only [hsq, norm_nonneg (euc4ToEuc2Prod z').2, norm_nonneg (z' - euc2ProdToEuc4 (p.1.1, 0))]
      have hu'_lt : ‖(euc4ToEuc2Prod z').1‖ < 1 := by
        have htri := norm_add_le ((euc4ToEuc2Prod z').1 - p.1.1) p.1.1
        rw [sub_add_cancel] at htri
        linarith only [htri, hdu, hdiff_le, (hc0_bound i a ha_in).2.1, hu_cb, hδ0_pos i]
      have hv'_lt : ‖(euc4ToEuc2Prod z').2‖ < 1 := by
        linarith only [hdv, hdiff_le, (hc0_bound i a ha_in).2.2]
      refine ⟨(⟨(euc4ToEuc2Prod z').1, mem_closedBall_zero_iff.mpr hu'_lt.le⟩,
        ⟨(euc4ToEuc2Prod z').2, mem_closedBall_zero_iff.mpr hv'_lt.le⟩),
        (euc2ProdToEuc4_euc4ToEuc2Prod z').symm,
        fun _ => ⟨mem_ball_zero_iff.mpr hu'_lt, mem_ball_zero_iff.mpr hv'_lt⟩⟩
    · have hthin_not : (euc4ToEuc2Prod (normalThinMap4D (ρ₀ i) (handleToEuc4 p))).1 ∉ K_all i := by
        unfold normalThinMap4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu
      dsimp only [Ψ_polar]; rw [hG_off_Kall i _ hthin_not]
      exact normalThinMap4D_maps_handle (hρ₀_pos i) (hρ₀_le1 i) p
  have hΨ_bij (i : ι) (p : StandardHandle) : Function.Bijective (fderiv ℝ (Ψ_polar i) (handleToEuc4 p)) := by
    by_cases hu : (p.1 : Euc 2) ∈ K_all i
    · obtain ⟨a, ha_in, ha_K⟩ := mem_iUnion₂.mp hu
      have hi_eq : pairArcIndex A fam.D.pair a = i := (hArcs_mem i a).mp ha_in
      have hu_cb : ‖(p.1 : Euc 2)‖ ≤ 1 - 2 * δ_0 i := mem_closedBall_zero_iff.mp
        (hCK_cb i (mem_iUnion₂.mpr ⟨a, ha_in, Or.inl ha_K⟩))
      let W_nhd : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ close2StripOpenBox fam a.1 a.2 ∧
        ‖(euc4ToEuc2Prod z).1‖ < 1 - δ_0 i}
      have hW_open : IsOpen W_nhd :=
        ((isOpen_close2StripOpenBox fam a.1 a.2).preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)).inter
          (isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const)
      have hp_W : handleToEuc4 p ∈ W_nhd := by
        refine ⟨?_, ?_⟩ <;> rw [euc4ToEuc2Prod_handleToEuc4]
        · exact (patch a.1 a.2).hK_sub_box ha_K
        · linarith only [hu_cb, hδ0_pos i]
      let Sc : Euc4 →L[ℝ] Euc4 :=
        { toLinearMap :=
            { toFun := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, c_0 i • (euc4ToEuc2Prod z).2)
              map_add' := fun x y => by ext j; fin_cases j <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc2, mkEuc4, mul_add]
              map_smul' := fun r x => by ext j; fin_cases j <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc2, mkEuc4] <;> ring }
          cont := contDiff_euc2ProdToEuc4_Boost.continuous.comp
            ((continuous_fst.comp continuous_euc4ToEuc2Prod).prodMk
              ((continuous_snd.comp continuous_euc4ToEuc2Prod).const_smul (c_0 i))) }
      have hSc_apply : ∀ z : Euc4, Sc z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, c_0 i • (euc4ToEuc2Prod z).2) := fun _ => rfl
      have hev : Ψ_polar i =ᶠ[𝓝 (handleToEuc4 p)] (patch a.1 a.2).G_arc ∘ Sc := by
        filter_upwards [hW_open.mem_nhds hp_W] with z hz
        dsimp only [Ψ_polar, Function.comp_apply, normalThinMap4D, ρ₀]
        rw [hSc_apply z, boostRadialThinProfile_eq_c (hδ0_pos i) hz.2.le, ← hi_eq]
        exact hG_on_box a.1 a.2 _ (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hz.1)
      have hcomp := (((patch a.1 a.2).hG_cd.differentiable (by simp) (Sc (handleToEuc4 p))).hasFDerivAt.comp
        (handleToEuc4 p) Sc.hasFDerivAt).fderiv
      rw [hev.fderiv_eq, hcomp]
      have hSc_bij : Function.Bijective Sc := by
        have hinj : Function.Injective Sc := fun x y hxy => by
          have h1 := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) hxy
          have h2 := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).2) hxy
          rw [hSc_apply x, hSc_apply y, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
          have h2' := smul_right_injective (Euc 2) (hc0_pos i).ne' h2
          rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y]
          exact congrArg euc2ProdToEuc4 (Prod.ext h1 h2')
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      have hSc_v : ‖(euc4ToEuc2Prod (Sc (handleToEuc4 p))).2‖ < 3 * (patch a.1 a.2).c₀ := by
        change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 p)).1,
          c_0 i • (euc4ToEuc2Prod (handleToEuc4 p)).2))).2‖ < _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_handleToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (hc0_pos i)]
        have hv1 : ‖(p.2 : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 p.2
        have hc_le : c_0 i ≤ (patch a.1 a.2).c₀ := (hc0_bound i a ha_in).1
        nlinarith only [hv1, hc_le, hc0_pos i]
      exact ((patch a.1 a.2).hG_bij _ hSc_v).comp hSc_bij
    · have hopen : IsOpen {z : Euc4 | (euc4ToEuc2Prod z).1 ∉ K_all i} :=
        (hKall_cpt i).isClosed.isOpen_compl.preimage (continuous_fst.comp continuous_euc4ToEuc2Prod)
      have hev : Ψ_polar i =ᶠ[𝓝 (handleToEuc4 p)] normalThinMap4D (ρ₀ i) := by
        filter_upwards [hopen.mem_nhds (show (euc4ToEuc2Prod (handleToEuc4 p)).1 ∉ K_all i by
          rw [euc4ToEuc2Prod_handleToEuc4]; exact hu)] with z hz
        dsimp only [Ψ_polar]
        exact hG_off_Kall i _ (by unfold normalThinMap4D; rwa [euc4ToEuc2Prod_euc2ProdToEuc4])
      rw [hev.fderiv_eq]
      exact bijective_fderiv_normalThinMap4D (hρ₀_cd i) (hρ₀_pos i) (handleToEuc4 p)
  let A_polar := A.reframeFramings Ψ_polar hΨ_cd hΨ_core hΨ_bdy hΨ_handle hΨ_bij
  refine ⟨{
    patch := patch
    c_0 := c_0
    δ_0 := δ_0
    hc0_pos := hc0_pos
    hc0_lt1 := fun i => (hc0_lt4 i).trans (by norm_num)
    hδ0_pos := hδ0_pos
    hδ0_lt4 := hδ0_lt4
    hc0_le_patch := fun k side => (hc0_bound _ (k, side) ((hArcs_mem _ _).mpr rfl)).1
    hC_inside_flat := fun k side u hu =>
      hCK_cb _ (mem_iUnion₂.mpr ⟨(k, side), (hArcs_mem _ _).mpr rfl, Or.inr hu⟩)
    A_polar := A_polar
    core_eq := fun i => ContinuousMap.ext fun u =>
      reframeCInfFramedDisc_core (A.F i) (A.F_bij i) (Ψ_polar i) (hΨ_cd i) (hΨ_bdy i) (hΨ_handle i) (hΨ_bij i) (hΨ_core i) u
    G_eq := rfl
    extMap_on_C := fun k side u v huC hv1 => by
      set i := pairArcIndex A fam.D.pair (k, side)
      have hu_cb : ‖u‖ ≤ 1 - 2 * δ_0 i := mem_closedBall_zero_iff.mp
        (hCK_cb i (mem_iUnion₂.mpr ⟨(k, side), (hArcs_mem i _).mpr rfl, Or.inr huC⟩))
      have hρ_eq : ρ₀ i u = c_0 i := boostRadialThinProfile_eq_c (hδ0_pos i) (by linarith only [hu_cb, hδ0_pos i])
      have hthin : normalThinMap4D (ρ₀ i) (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, c_0 i • v) := by
        unfold normalThinMap4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only; rw [hρ_eq]
      have hG_eq : Ψ_polar i (euc2ProdToEuc4 (u, v)) = (patch k side).G_arc (euc2ProdToEuc4 (u, c_0 i • v)) := by
        dsimp only [Ψ_polar]; rw [hthin]
        exact hG_on_box k side _ (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact (patch k side).hC_sub_box huC)
      have hv_le : ‖c_0 i • v‖ ≤ 2 * (patch k side).c₀ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc0_pos i)]
        have h1 : c_0 i * ‖v‖ ≤ c_0 i := mul_le_of_le_one_right (hc0_pos i).le hv1
        linarith only [h1, (hc0_bound i (k, side) ((hArcs_mem i _).mpr rfl)).1, hc0_pos i]
      change (A.F i).extMap (Ψ_polar i (euc2ProdToEuc4 (u, v))) = _
      rw [hG_eq, (patch k side).hPolar_eq u huC (c_0 i • v) hv_le]
      rfl
    extMap_inj_on_C := fun k side z₁ hz₁ z₂ hz₂ hEq => by
      set i := pairArcIndex A fam.D.pair (k, side)
      have hPsi_eval : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ (patch k side).C_disc → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
          Ψ_polar i z = (patch k side).G_arc (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, c_0 i • (euc4ToEuc2Prod z).2)) := fun z huC _ => by
        have hu_cb : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - 2 * δ_0 i := mem_closedBall_zero_iff.mp
          (hCK_cb i (mem_iUnion₂.mpr ⟨(k, side), (hArcs_mem i _).mpr rfl, Or.inr huC⟩))
        have hρ_eq : ρ₀ i (euc4ToEuc2Prod z).1 = c_0 i :=
          boostRadialThinProfile_eq_c (hδ0_pos i) (by linarith only [hu_cb, hδ0_pos i])
        dsimp only [Ψ_polar, normalThinMap4D]; rw [hρ_eq]
        exact hG_on_box k side _ (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact (patch k side).hC_sub_box huC)
      change (A.F i).extMap (Ψ_polar i z₁) = (A.F i).extMap (Ψ_polar i z₂) at hEq
      rw [hPsi_eval z₁ hz₁.1 hz₁.2, hPsi_eval z₂ hz₂.1 hz₂.2] at hEq
      have hm : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ (patch k side).C_disc → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
          euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, c_0 i • (euc4ToEuc2Prod z).2) ∈
            {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ (patch k side).C_disc ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 2 * (patch k side).c₀} := fun z huC hv1 => by
        rw [mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
        refine ⟨huC, ?_⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc0_pos i)]
        have h1 : c_0 i * ‖(euc4ToEuc2Prod z).2‖ ≤ c_0 i := mul_le_of_le_one_right (hc0_pos i).le hv1
        linarith only [h1, (hc0_bound i (k, side) ((hArcs_mem i _).mpr rfl)).1, hc0_pos i]
      have hsc_eq := (patch k side).hPolar_inj (hm z₁ hz₁.1 hz₁.2) (hm z₂ hz₂.1 hz₂.2) hEq
      have h1 := congrArg (fun w : Euc4 => (euc4ToEuc2Prod w).1) hsc_eq
      have h2 := congrArg (fun w : Euc4 => (euc4ToEuc2Prod w).2) hsc_eq
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
      have h2' := smul_right_injective (Euc 2) (hc0_pos i).ne' h2
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod z₁, ← euc2ProdToEuc4_euc4ToEuc2Prod z₂]
      exact congrArg euc2ProdToEuc4 (Prod.ext h1 h2')
  }⟩

end PolarReframedFamily

#print axioms close2OuterCollarBox_sheetF_proj_rect
#print axioms close2OuterCollarBox_sheetG_proj_rect
#print axioms close2_core_in_collar_iff
#print axioms exists_close2StripPatch
#print axioms exists_close2PolarReframedFamily

end Poincare4DModern.Core
