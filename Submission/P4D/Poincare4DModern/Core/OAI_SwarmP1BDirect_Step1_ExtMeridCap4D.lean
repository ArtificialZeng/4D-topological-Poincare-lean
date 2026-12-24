import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_ExtRadShift4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 1c-ii): Exterior Linking-Annulus Meridian Boundary & Cap
(`OAI_SwarmP1BDirect_Step1_ExtMeridCap4D`)

Constructs `extLinkAnnMeridBdry` and the embedded exterior meridian cap `extLinkAnnMeridCap`
spanning it strictly inside `S.torusMap j '' W_ext`, with core center
`S.torusMap j (torusThickMap torusAntiE0 torusAntiE0 ((1 + ε / 2) • torusAntiE0))` and
unique intersection with `torusThickMap torusAntiE0 φ (r' • torusAntiE0)` (`1 ≤ r' ≤ 1 + ε`).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

section ExtMeridCap

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma extLinkAnnMeridBdry_mem_ann (p : attachingRegion) :
    1 / 2 ≤ ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p.1))).1‖ ∧
    ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p.1))).1‖ ≤ 3 / 2 ∧
    ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p.1))).2‖ ≤ 1 := by
  have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hmp := mobiusPants2D_on_unit_circle hp1
  have hnf : ‖(1 / 4 : ℝ) • flipV2 p.1.1.1‖ = 1 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_flipV2, hp1, mul_one]
  have hle : ‖mobiusPants2D p.1.1.1‖ ≤ 5 / 4 := by
    rw [hmp]; calc _ ≤ ‖torusAntiE0‖ + ‖(1 / 4 : ℝ) • flipV2 p.1.1.1‖ := norm_add_le _ _
      _ = 5 / 4 := by rw [norm_torusAntiE0, hnf]; norm_num
  have hge : 3 / 4 ≤ ‖mobiusPants2D p.1.1.1‖ := by
    rw [hmp]; have htri := norm_sub_norm_le torusAntiE0 (-((1 / 4 : ℝ) • flipV2 p.1.1.1))
    rw [sub_neg_eq_add, norm_torusAntiE0, norm_neg, hnf] at htri; linarith
  simp only [mobiusPants4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  exact ⟨by linarith, by linarith, mem_closedBall_zero_iff.mp p.1.2.2⟩

/-- Exterior framed meridian boundary `extLinkAnnMeridBdry` on `S.torusMap j ∘ extLinkingAnnulus4D ε α ρ`. -/
def extLinkAnnMeridBdry
    {K : Set M} {b_S : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus)
    {W_ext : Set Euc4} (hWext_dom : W_ext ⊆ S.torusOpenDom j) (hWext_inj : Set.InjOn (S.torusMap j) W_ext)
    (hWext_K : Disjoint (S.torusMap j '' W_ext) K)
    {ε α ρ : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hα0 : 0 < α) (hα : α ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 4)
    (hAnn_W : ∀ z : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → extLinkingAnnulus4D ε α ρ z ∈ W_ext) :
    FramedDiskBoundary M K :=
  { map := fun p => S.torusMap j (extLinkingAnnulus4D ε α ρ (mobiusPants4D (handleToEuc4 p.1)))
    isEmbedding := by
      have hαabs : |α| ≤ 1 / 16 := by rwa [abs_of_pos hα0]
      have hρ32 : ρ ≤ 1 / 32 := by have := Real.sin_le hα0.le; linarith
      have hmem_W : ∀ p : attachingRegion,
          extLinkingAnnulus4D ε α ρ (mobiusPants4D (handleToEuc4 p.1)) ∈ W_ext := fun p =>
        hAnn_W _ (extLinkAnnMeridBdry_mem_ann p).1 (extLinkAnnMeridBdry_mem_ann p).2.1
          (extLinkAnnMeridBdry_mem_ann p).2.2
      have hcont : Continuous (fun p : attachingRegion =>
          S.torusMap j (extLinkingAnnulus4D ε α ρ (mobiusPants4D (handleToEuc4 p.1)))) := by
        have h1 : Continuous (fun p : attachingRegion => mobiusPants4D (handleToEuc4 p.1)) :=
          mobiusPants4D_contDiffOn.continuousOn.comp_continuous
            (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val) fun p => by
              change (euc4ToEuc2Prod (handleToEuc4 p.1)).1 ≠ 0
              simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
              exact norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)
        have h2 : Continuous (fun p : attachingRegion => modelLinkingAnnulus4D α ρ (mobiusPants4D (handleToEuc4 p.1))) :=
          (modelLinkingAnnulus4D_contDiffOn α ρ).continuousOn.comp_continuous h1 fun p => by
            change (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p.1))).1‖
            linarith [(extLinkAnnMeridBdry_mem_ann p).1]
        have h3 : Continuous (fun p : attachingRegion => extLinkingAnnulus4D ε α ρ (mobiusPants4D (handleToEuc4 p.1))) :=
          (contDiffOn_extRadShift4D ε).continuousOn.comp_continuous h2 fun p =>
            (modelLinkingAnnulus4D_mem_extRadShiftDom hαabs hρ0 hρ32
              (extLinkAnnMeridBdry_mem_ann p).1 (extLinkAnnMeridBdry_mem_ann p).2.1
              (extLinkAnnMeridBdry_mem_ann p).2.2).1
        exact (S.contMDiffOn_torusMap j).continuousOn.comp_continuous h3 fun p => hWext_dom (hmem_W p)
      have hinj : Function.Injective (fun p : attachingRegion =>
          S.torusMap j (extLinkingAnnulus4D ε α ρ (mobiusPants4D (handleToEuc4 p.1)))) := fun p₁ p₂ hEq => by
        have h1 := hWext_inj (hmem_W p₁) (hmem_W p₂) hEq
        have h2 := extLinkingAnnulus4D_injOn hε0 hε8 hα0 hα hρ0 hρ
          (extLinkAnnMeridBdry_mem_ann p₁) (extLinkAnnMeridBdry_mem_ann p₂) h1
        have hfst := congrArg (fun w => (euc4ToEuc2Prod w).1) h2
        have hsnd := congrArg (fun w => (euc4ToEuc2Prod w).2) h2
        simp only [mobiusPants4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hfst hsnd
        have hu : (p₁.1.1 : Euc2) = p₂.1.1.1 := by
          have := congrArg mobiusPants2DInv hfst
          rwa [mobiusPants2D_leftInv (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp p₁.2]; norm_num)),
            mobiusPants2D_leftInv (norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp p₂.2]; norm_num))] at this
        exact Subtype.ext (Prod.ext (Subtype.ext hu) (Subtype.ext hsnd))
      have : CompactSpace attachingRegion := by
        have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
        exact isCompact_iff_compactSpace.mp
          ((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
      exact (hcont.isClosedEmbedding hinj).isEmbedding
    disjoint_obstacle := hWext_K.mono_left (by
      rintro _ ⟨p, rfl⟩
      exact ⟨_, hAnn_W _ (extLinkAnnMeridBdry_mem_ann p).1 (extLinkAnnMeridBdry_mem_ann p).2.1
        (extLinkAnnMeridBdry_mem_ann p).2.2, rfl⟩) }

def extAffMerid (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (torusAntiE0 + (1 / 4 : ℝ) • flipV2 (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)

private def extAffMeridInv (w : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((4 : ℝ) • flipV2 ((euc4ToEuc2Prod w).1 - torusAntiE0), (euc4ToEuc2Prod w).2)

private lemma extAffMerid_center {ε α ρ : ℝ} :
    extLinkingAnnulus4D ε α ρ
      (extAffMerid (handleToEuc4 (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩))) =
      torusThickMap torusAntiE0 torusAntiE0 ((1 + ε / 2) • torusAntiE0) := by
  have haff0 : extAffMerid (handleToEuc4 (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩)) =
      euc2ProdToEuc4 (torusAntiE0, 0) := by
    simp only [extAffMerid, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hf0 : flipV2 (0 : Euc2) = 0 := flipV2CLM.map_zero
    rw [hf0, smul_zero, add_zero]
  rw [haff0]
  have hrot : rotAngle2D Real.pi torusBaseE0 = torusAntiE0 := by
    rw [rotAngle2D_torusBaseE0]; ext i; fin_cases i <;> simp [torusAntiE0, Real.cos_pi, Real.sin_pi]
  have hM0 : modelLinkingAnnulus4D α ρ (euc2ProdToEuc4 (torusAntiE0, 0)) =
      torusThickMap torusAntiE0 torusAntiE0 ((3 / 4 : ℝ) • torusAntiE0) := by
    dsimp only [modelLinkingAnnulus4D]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_torusAntiE0, inv_one, one_smul]
    have hv0 : ((0 : Euc2) 0) = 0 := rfl; have hv1 : ((0 : Euc2) 1) = 0 := rfl
    rw [hv0, hv1, show (1 / 8 : ℝ) * (2 * (1 - 1)) * (Real.sin α + ρ * 0) = 0 by ring,
      show Real.pi * (1 - 2 * (1 - 1)) - 1 / 8 * ρ * 0 = Real.pi by ring,
      show (1 : ℝ) - 1 / 4 * (1 - (2 * (1 - 1)) ^ 2) * (1 + 1 / 2 * ρ * 0) = 3 / 4 by ring,
      rotAngle2D_zero, hrot]
  rw [extLinkingAnnulus4D, hM0]
  have hvn : ‖(3 / 4 : ℝ) • torusAntiE0‖ = 3 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_torusAntiE0, mul_one]
  have hinv := torusThickMap_wide_inv_ext norm_torusAntiE0 norm_torusAntiE0 (by rw [hvn]; norm_num)
  unfold extRadShift4D; dsimp only; rw [hinv.2.1, hinv.2.2.1, hinv.2.2.2, hvn, smul_smul, smul_smul]
  congr 1; congr 1; ring

private lemma extAffMerid_unique_hit {ε α ρ : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (x : ClosedD2) (φ : BoundaryS1) (r' : ℝ) (hr'1 : 1 ≤ r') (hr'hi : r' ≤ 1 + ε)
    (h1 : extLinkingAnnulus4D ε α ρ (extAffMerid (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩))) =
      torusThickMap torusAntiE0 φ.1 (r' • torusAntiE0)) :
    x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ φ.1 = torusAntiE0 ∧ r' = 1 + ε / 2 := by
  let p : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  let u : Euc2 := torusAntiE0 + (1 / 4 : ℝ) • flipV2 x.1
  have hfx : ‖(1 / 4 : ℝ) • flipV2 x.1‖ ≤ 1 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_flipV2]
    linarith [mem_closedBall_zero_iff.mp x.2]
  have hu_lo : 5 / 8 < ‖u‖ := by
    have htri := norm_sub_norm_le torusAntiE0 (-((1 / 4 : ℝ) • flipV2 x.1))
    rw [sub_neg_eq_add, norm_torusAntiE0, norm_neg] at htri; dsimp only [u]; linarith
  have hu_hi : ‖u‖ < 11 / 8 := by
    have htri := norm_add_le torusAntiE0 ((1 / 4 : ℝ) • flipV2 x.1)
    rw [norm_torusAntiE0] at htri; dsimp only [u]; linarith
  have hAff_u : (euc4ToEuc2Prod (extAffMerid (handleToEuc4 p))).1 = u := by
    simp [extAffMerid, handleToEuc4, p, u]
  have hAff_v : (euc4ToEuc2Prod (extAffMerid (handleToEuc4 p))).2 = 0 := by
    simp [extAffMerid, handleToEuc4, p]
  have hm := (modelLinkingAnnulus4D_mem_extRadShiftDom hα hρ0 hρ
    (by rw [hAff_u]; linarith) (by rw [hAff_u]; linarith) (by rw [hAff_v, norm_zero]; norm_num)).1
  have hinv_t := torusThickMap_wide_inv_ext norm_torusAntiE0 (mem_sphere_zero_iff_norm.mp φ.2)
    (show ‖r' • torusAntiE0‖ < 2 by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), norm_torusAntiE0, mul_one]; linarith)
  have h2 : modelLinkingAnnulus4D α ρ (extAffMerid (handleToEuc4 p)) =
      torusThickMap torusAntiE0 φ.1 (((r' - (1 - ε)) / (2 * ε)) • torusAntiE0) := by
    have hli := congrArg (extRadShiftInv4D ε) h1
    dsimp only [extLinkingAnnulus4D] at hli
    rw [extRadShift4D_leftInv hε0 hε8 hm] at hli
    rw [hli]; unfold extRadShiftInv4D; dsimp only
    have hvn : ‖r' • torusAntiE0‖ = r' := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), norm_torusAntiE0, mul_one]
    rw [hinv_t.2.1, hinv_t.2.2.1, hinv_t.2.2.2, hvn, smul_smul r'⁻¹ r', inv_mul_cancel₀ (by linarith), one_smul]
  have hr_lo : 1 / 2 ≤ (r' - (1 - ε)) / (2 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hr_hi : (r' - (1 - ε)) / (2 * ε) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  let s : ℝ := 2 * (‖u‖ - 1)
  have hs_bd : |s| < 3 / 4 := abs_lt.mpr ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
  have hr_pos : 0 < (r' - (1 - ε)) / (2 * ε) := by linarith
  have hrad_pos : 0 < 1 - (1 / 4 : ℝ) * (1 - s ^ 2) := by
    linarith only [sq_nonneg s]
  have hrad_le1 : 1 - (1 / 4 : ℝ) * (1 - s ^ 2) ≤ 1 := by
    have hss : 0 ≤ 1 - s ^ 2 := by nlinarith only [(abs_lt.mp hs_bd).1, (abs_lt.mp hs_bd).2]
    linarith only [hss]
  have hφ_lhs : ‖rotAngle2D ((1 / 8 : ℝ) * s * Real.sin α) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv_lhs : ‖(1 - (1 / 4 : ℝ) * (1 - s ^ 2)) • rotAngle2D (Real.pi * (1 - s)) torusBaseE0‖ < 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrad_pos, norm_rotAngle2D, norm_torusBaseE0, mul_one]; linarith
  have hinv_lhs := torusThickMap_wide_inv_ext
    (show ‖‖u‖⁻¹ • u‖ = 1 by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)])
    hφ_lhs hv_lhs
  have hinv_rhs := torusThickMap_wide_inv_ext norm_torusAntiE0 (mem_sphere_zero_iff_norm.mp φ.2)
    (show ‖((r' - (1 - ε)) / (2 * ε)) • torusAntiE0‖ < 2 by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, norm_torusAntiE0, mul_one]; linarith)
  have hM_eq : modelLinkingAnnulus4D α ρ (extAffMerid (handleToEuc4 p)) =
      torusThickMap (‖u‖⁻¹ • u) (rotAngle2D ((1 / 8 : ℝ) * s * Real.sin α) torusAntiE0)
        ((1 - (1 / 4 : ℝ) * (1 - s ^ 2)) • rotAngle2D (Real.pi * (1 - s)) torusBaseE0) := by
    unfold modelLinkingAnnulus4D; rw [hAff_u, hAff_v]
    simp only [PiLp.zero_apply, mul_zero, add_zero, sub_zero, mul_one]; rfl
  rw [hM_eq] at h2
  have hθ_eq : ‖u‖⁻¹ • u = torusAntiE0 := by
    have := congrArg torusThickInvTheta h2; rwa [hinv_lhs.2.1, hinv_rhs.2.1] at this
  have hφ_eq : rotAngle2D ((1 / 8 : ℝ) * s * Real.sin α) torusAntiE0 = φ.1 := by
    have := congrArg torusThickInvPhi h2; rwa [hinv_lhs.2.2.1, hinv_rhs.2.2.1] at this
  have hv_eq : (1 - (1 / 4 : ℝ) * (1 - s ^ 2)) • rotAngle2D (Real.pi * (1 - s)) torusBaseE0 =
      ((r' - (1 - ε)) / (2 * ε)) • torusAntiE0 := by
    have := congrArg torusThickInvV h2; rwa [hinv_lhs.2.2.2, hinv_rhs.2.2.2] at this
  have hrad_eq : 1 - (1 / 4 : ℝ) * (1 - s ^ 2) = (r' - (1 - ε)) / (2 * ε) := by
    have := congrArg (fun w : Euc2 => ‖w‖) hv_eq
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hrad_pos, abs_of_pos hr_pos,
      norm_rotAngle2D, norm_torusBaseE0, norm_torusAntiE0, mul_one, mul_one] at this; exact this
  have hdir_eq : rotAngle2D (Real.pi * (1 - s)) torusBaseE0 = torusAntiE0 := by
    rw [hrad_eq] at hv_eq; exact smul_right_injective Euc2 hr_pos.ne' hv_eq
  have hcos_s : Real.cos (Real.pi * s) = 1 := by
    have h0 := congrArg (fun w : Euc2 => w 0) hdir_eq
    rw [rotAngle2D_torusBaseE0] at h0
    simp only [torusAntiE0, Matrix.cons_val_zero] at h0
    rw [show Real.pi * (1 - s) = Real.pi - Real.pi * s by ring, Real.cos_pi_sub] at h0; linarith
  have hs0 : s = 0 := by
    by_contra hne
    have hpos : 0 < |Real.pi * s| := abs_pos.mpr (mul_ne_zero Real.pi_pos.ne' hne)
    have hle_pi : |Real.pi * s| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith only [Real.pi_pos, hs_bd]
    have hcos_abs : Real.cos |Real.pi * s| = 1 := by
      rcases le_or_gt 0 (Real.pi * s) with h | h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.cos_neg]; exact hcos_s
    have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hle_pi⟩ hpos
    rw [Real.cos_zero, hcos_abs] at hlt; exact lt_irrefl 1 hlt
  have hu1 : ‖u‖ = 1 := by dsimp only [s] at hs0; linarith
  have hu_eq : u = torusAntiE0 := by rwa [hu1, inv_one, one_smul] at hθ_eq
  have hx0 : x = ⟨0, mem_closedBall_self zero_le_one⟩ := by
    apply Subtype.ext
    have h1' : (1 / 4 : ℝ) • flipV2 x.1 = 0 := by
      have : torusAntiE0 + (1 / 4 : ℝ) • flipV2 x.1 = torusAntiE0 + 0 := by simpa only [add_zero] using hu_eq
      exact add_left_cancel this
    have h2' : flipV2 x.1 = 0 := (smul_eq_zero.mp h1').resolve_left (by norm_num)
    have h3' := congrArg flipV2 h2'
    rw [flipV2_invol] at h3'; exact h3'.trans flipV2CLM.map_zero
  have hφ0 : φ.1 = torusAntiE0 := by rw [← hφ_eq, hs0]; simp [rotAngle2D_zero]
  have hr'0 : r' = 1 + ε / 2 := by
    rw [hs0] at hrad_eq
    have : (r' - (1 - ε)) / (2 * ε) = 3 / 4 := by linarith
    rw [div_eq_iff (by positivity)] at this; linarith
  exact ⟨hx0, hφ0, hr'0⟩

private def extSatM (δ_m : ℝ) (u : Euc2) : Euc2 :=
  (1 - Real.smoothTransition ((‖u‖ ^ 2 - (1 + δ_m / 2) ^ 2) / δ_m)) • u

private def extSatM4 (δ_m : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (extSatM δ_m (euc4ToEuc2Prod z).1, extSatM δ_m (euc4ToEuc2Prod z).2)

private lemma extMerid_bij_fderiv
    {K : Set M} {b_S : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus)
    {W_ext : Set Euc4} (hWext_dom : W_ext ⊆ S.torusOpenDom j)
    {ε α ρ δ_m : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hα0 : 0 < α) (hα : α ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 4)
    (hδm_pos : 0 < δ_m)
    (haff_cd : ContDiff ℝ ∞ extAffMerid)
    (haff_bij : ∀ z, Function.Bijective (fderiv ℝ extAffMerid z))
    {U_1 : Set Euc4} (hU1_open : IsOpen U_1)
    (hGext_cd : ContDiffOn ℝ ∞ (extLinkingAnnulus4D ε α ρ ∘ extAffMerid) U_1)
    (hsatM_id : ∀ u : Euc2, ‖u‖ ≤ 1 + δ_m / 2 → extSatM δ_m u = u)
    (z : Euc4) (hz1 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1) (hz2 : ‖(euc4ToEuc2Prod z).2‖ ≤ 1)
    (hz_U1 : z ∈ U_1)
    (hz_W : extLinkingAnnulus4D ε α ρ (extAffMerid z) ∈ W_ext)
    (hz_bd : 1 / 2 ≤ ‖(euc4ToEuc2Prod (extAffMerid z)).1‖ ∧
      ‖(euc4ToEuc2Prod (extAffMerid z)).1‖ ≤ 3 / 2 ∧
      ‖(euc4ToEuc2Prod (extAffMerid z)).2‖ ≤ 1) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (S.torusMap j ((extLinkingAnnulus4D ε α ρ ∘ extAffMerid) (extSatM4 δ_m z))) ∘
        (fun w => S.torusMap j ((extLinkingAnnulus4D ε α ρ ∘ extAffMerid) (extSatM4 δ_m w)))) z) := by
  have hαabs : |α| ≤ 1 / 16 := by rwa [abs_of_pos hα0]
  have hρ32 : ρ ≤ 1 / 32 := by have := Real.sin_le hα0.le; linarith only [this, hα, hρ]
  let G_ext := extLinkingAnnulus4D ε α ρ ∘ extAffMerid
  let extM : Euc4 → M := fun w => S.torusMap j (G_ext (extSatM4 δ_m w))
  have hz_open : z ∈ {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 + δ_m / 2 ∧ ‖(euc4ToEuc2Prod w).2‖ < 1 + δ_m / 2} :=
    ⟨by linarith only [hz1, hδm_pos], by linarith only [hz2, hδm_pos]⟩
  have hopen_loc : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1 + δ_m / 2 ∧ ‖(euc4ToEuc2Prod w).2‖ < 1 + δ_m / 2} :=
    ((isOpen_lt continuous_norm continuous_const).preimage euc4FstCLM.continuous).inter
      ((isOpen_lt continuous_norm continuous_const).preimage euc4SndCLM.continuous)
  have hev : (chartAt Euc4 (extM z) ∘ extM) =ᶠ[𝓝 z]
      (chartAt Euc4 (S.torusMap j (G_ext z)) ∘ S.torusMap j) ∘ G_ext := by
    have hz_sat : extSatM4 δ_m z = z := by
      dsimp only [extSatM4]; rw [hsatM_id _ hz_open.1.le, hsatM_id _ hz_open.2.le, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hEq0 : extM z = S.torusMap j (G_ext z) := by change S.torusMap j (G_ext (extSatM4 δ_m z)) = _; rw [hz_sat]
    refine Filter.eventually_of_mem (hopen_loc.mem_nhds hz_open) fun w hw => ?_
    have hws : extSatM4 δ_m w = w := by
      dsimp only [extSatM4]; rw [hsatM_id _ hw.1.le, hsatM_id _ hw.2.le, euc2ProdToEuc4_euc4ToEuc2Prod]
    change chartAt Euc4 (extM z) (S.torusMap j (G_ext (extSatM4 δ_m w))) = _
    rw [hEq0, hws]; rfl
  change Function.Bijective (fderiv ℝ (chartAt Euc4 (extM z) ∘ extM) z)
  rw [hev.fderiv_eq]
  have hT_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (S.torusMap j (G_ext z)) ∘ S.torusMap j) (G_ext z) :=
    ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := S.torusMap j (G_ext z))).contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (G_ext z)
      ((S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds (hWext_dom hz_W)))
  have hT_diff : DifferentiableAt ℝ (chartAt Euc4 (S.torusMap j (G_ext z)) ∘ S.torusMap j) (G_ext z) :=
    (contMDiffAt_iff_contDiffAt.mp hT_cd).differentiableAt (by simp)
  have hG_diff : DifferentiableAt ℝ G_ext z :=
    (hGext_cd.contDiffAt (hU1_open.mem_nhds hz_U1)).differentiableAt (by simp)
  have hAnn_diff : DifferentiableAt ℝ (extLinkingAnnulus4D ε α ρ) (extAffMerid z) := by
    have hm := (modelLinkingAnnulus4D_mem_extRadShiftDom hαabs hρ0 hρ32 hz_bd.1 hz_bd.2.1 hz_bd.2.2).1
    change DifferentiableAt ℝ (extRadShift4D ε ∘ modelLinkingAnnulus4D α ρ) (extAffMerid z)
    exact (((contDiffOn_extRadShift4D ε).contDiffAt (isOpen_extRadShiftDom.mem_nhds hm)).differentiableAt (by simp)).comp
      (extAffMerid z) (((modelLinkingAnnulus4D_contDiffOn α ρ).contDiffAt
        (((isOpen_lt continuous_const continuous_norm).preimage euc4FstCLM.continuous).mem_nhds
          (by change (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod (extAffMerid z)).1‖; linarith only [hz_bd.1]))).differentiableAt (by simp))
  have hAff_diff : DifferentiableAt ℝ extAffMerid z := (haff_cd.differentiable (by simp)) z
  rw [fderiv_comp z hT_diff hG_diff, show fderiv ℝ G_ext z =
      (fderiv ℝ (extLinkingAnnulus4D ε α ρ) (extAffMerid z)).comp (fderiv ℝ extAffMerid z) from
      fderiv_comp z hAnn_diff hAff_diff]
  exact (S.bij_fderiv_torusMap j (G_ext z) (hWext_dom hz_W)).comp
    ((extLinkingAnnulus4D_bijective_fderiv hε0 hε8 hα0 hα hρ0 hρ hz_bd.1 hz_bd.2.1 hz_bd.2.2).comp (haff_bij z))

/-- Embedded exterior meridian cap `exists_extLinkAnnMeridCap` spanning `extLinkAnnMeridBdry`,
strictly inside `S.torusMap j '' W_ext`, with core center
`S.torusMap j (torusThickMap torusAntiE0 torusAntiE0 ((1 + ε / 2) • torusAntiE0))`
and unique intersection with `torusThickMap torusAntiE0 φ (r' • torusAntiE0)` (`r' ∈ [1, 1 + ε]`)! -/
theorem exists_extLinkAnnMeridCap
    {K : Set M} {b_S : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b_S) (j : Fin S.toThickened.genus)
    {W_ext : Set Euc4} (hWext_open : IsOpen W_ext)
    (hWext_dom : W_ext ⊆ S.torusOpenDom j) (hWext_inj : Set.InjOn (S.torusMap j) W_ext)
    (hWext_K : Disjoint (S.torusMap j '' W_ext) K)
    {ε α ρ : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hα0 : 0 < α) (hα : α ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 4)
    (hAnn_W : ∀ z : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → extLinkingAnnulus4D ε α ρ z ∈ W_ext) :
    ∃ D : SmoothCap4D (extLinkAnnMeridBdry S j hWext_dom hWext_inj hWext_K hε0 hε8 hα0 hα hρ0 hρ hAnn_W),
      Set.InjOn D.disc.framing Set.univ ∧
      Set.range D.disc.framing =
        S.torusMap j '' (extLinkingAnnulus4D ε α ρ ''
          {z : Euc4 | ‖(euc4ToEuc2Prod z).1 - torusAntiE0‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ∧
      Set.range D.disc.framing ⊆ S.torusMap j '' W_ext ∧
      D.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
        S.torusMap j (torusThickMap torusAntiE0 torusAntiE0 ((1 + ε / 2) • torusAntiE0)) ∧
      (∀ p : StandardHandle,
        D.disc.framing p = S.torusMap j (extLinkingAnnulus4D ε α ρ (extAffMerid (handleToEuc4 p)))) ∧
      (∀ (x : ClosedD2) (φ : BoundaryS1) (r' : ℝ), 1 ≤ r' → r' ≤ 1 + ε →
        D.disc.core x = S.torusMap j (torusThickMap torusAntiE0 φ.1 (r' • torusAntiE0)) →
        torusThickMap torusAntiE0 φ.1 (r' • torusAntiE0) ∈ W_ext →
        x = ⟨0, mem_closedBall_self zero_le_one⟩ ∧ φ.1 = torusAntiE0 ∧ r' = 1 + ε / 2) := by
  classical
  have hαabs : |α| ≤ 1 / 16 := by rwa [abs_of_pos hα0]
  have hρ32 : ρ ≤ 1 / 32 := by have := Real.sin_le hα0.le; linarith
  have haff_cd : ContDiff ℝ ∞ extAffMerid :=
    euc2ProdToEuc4CLM.contDiff.comp
      ((contDiff_const.add ((contDiff_flipV2.comp euc4FstCLM.contDiff).const_smul (1 / 4 : ℝ))).prodMk
        euc4SndCLM.contDiff)
  have haffInv_cd : ContDiff ℝ ∞ extAffMeridInv :=
    euc2ProdToEuc4CLM.contDiff.comp
      (((contDiff_flipV2.comp (euc4FstCLM.contDiff.sub contDiff_const)).const_smul (4 : ℝ)).prodMk
        euc4SndCLM.contDiff)
  have haff_left : ∀ z, extAffMeridInv (extAffMerid z) = z := fun z => by
    dsimp only [extAffMeridInv, extAffMerid]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left]
    have hsm : flipV2 ((1 / 4 : ℝ) • flipV2 (euc4ToEuc2Prod z).1) = (1 / 4 : ℝ) • (euc4ToEuc2Prod z).1 := by
      change flipV2CLM ((1 / 4 : ℝ) • flipV2 (euc4ToEuc2Prod z).1) = _
      rw [map_smul]; change (1 / 4 : ℝ) • flipV2 (flipV2 (euc4ToEuc2Prod z).1) = _; rw [flipV2_invol]
    rw [hsm, smul_smul, show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
  have haff_bij : ∀ z, Function.Bijective (fderiv ℝ extAffMerid z) := fun z => by
    have h1 := (haff_cd.differentiable (by simp)) z
    have h2 := (haffInv_cd.differentiable (by simp)) (extAffMerid z)
    have hcomp : fderiv ℝ extAffMeridInv (extAffMerid z) ∘L fderiv ℝ extAffMerid z = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z h2 h1, show extAffMeridInv ∘ extAffMerid = id from funext haff_left, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ extAffMerid z) := fun v₁ v₂ hv => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hv, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let G_inner : Euc4 → Euc4 := modelLinkingAnnulus4D α ρ ∘ extAffMerid
  let G_ext : Euc4 → Euc4 := extLinkingAnnulus4D ε α ρ ∘ extAffMerid
  have hGloc_norm : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 5 / 4 →
      5 / 8 < ‖(euc4ToEuc2Prod (extAffMerid z)).1‖ ∧ ‖(euc4ToEuc2Prod (extAffMerid z)).1‖ < 11 / 8 := fun z hz => by
    simp only [extAffMerid, euc4ToEuc2Prod_euc2ProdToEuc4]
    have h1 : ‖(1 / 4 : ℝ) • flipV2 (euc4ToEuc2Prod z).1‖ < 5 / 16 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_flipV2]; linarith
    refine ⟨?_, ?_⟩
    · have htri := norm_sub_norm_le torusAntiE0 (-((1 / 4 : ℝ) • flipV2 (euc4ToEuc2Prod z).1))
      rw [sub_neg_eq_add, norm_torusAntiE0, norm_neg] at htri; linarith
    · calc ‖torusAntiE0 + (1 / 4 : ℝ) • flipV2 (euc4ToEuc2Prod z).1‖
          ≤ ‖torusAntiE0‖ + ‖(1 / 4 : ℝ) • flipV2 (euc4ToEuc2Prod z).1‖ := norm_add_le _ _
        _ < 11 / 8 := by rw [norm_torusAntiE0]; linarith
  have hGinner_cd : ContDiffOn ℝ ∞ G_inner {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 5 / 4} :=
    (modelLinkingAnnulus4D_contDiffOn α ρ).comp haff_cd.contDiffOn fun z hz => by
      change (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod (extAffMerid z)).1‖; linarith [(hGloc_norm z hz).1]
  let U_1 : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 5 / 4} ∩ G_inner ⁻¹' extRadShiftDom
  have hU1_open : IsOpen U_1 :=
    hGinner_cd.continuousOn.isOpen_inter_preimage
      ((isOpen_lt continuous_norm continuous_const).preimage euc4FstCLM.continuous) isOpen_extRadShiftDom
  have hGext_cd : ContDiffOn ℝ ∞ G_ext U_1 :=
    (contDiffOn_extRadShift4D ε).comp (hGinner_cd.mono inter_subset_left) fun _ hz => hz.2
  let U_m : Set Euc4 := U_1 ∩ G_ext ⁻¹' W_ext
  have hUm_open : IsOpen U_m := hGext_cd.continuousOn.isOpen_inter_preimage hU1_open hWext_open
  have hKdisc_sub_Um : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_m := fun z ⟨h1, h2⟩ => by
    have hn := hGloc_norm z (by linarith)
    have hv2 : ‖(euc4ToEuc2Prod (extAffMerid z)).2‖ ≤ 1 := by simpa [extAffMerid, euc4ToEuc2Prod_euc2ProdToEuc4] using h2
    have hm := modelLinkingAnnulus4D_mem_extRadShiftDom hαabs hρ0 hρ32 (by linarith [hn.1]) (by linarith [hn.2]) hv2
    exact ⟨⟨by change ‖(euc4ToEuc2Prod z).1‖ < 5 / 4; linarith, hm.1⟩,
      hAnn_W _ (by linarith [hn.1]) (by linarith [hn.2]) hv2⟩
  have hKdisc_cpt : IsCompact {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hEq : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} = Set.range handleToEuc4 := by
      ext z; constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h1⟩,
          ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr h2⟩), by simp [handleToEuc4, euc2ProdToEuc4_euc4ToEuc2Prod]⟩
      · rintro ⟨p, rfl⟩; simp [handleToEuc4, mem_closedBall_zero_iff.mp p.1.2, mem_closedBall_zero_iff.mp p.2.2]
    rw [hEq]; exact isCompact_range isEmbedding_handleToEuc4.continuous
  obtain ⟨δ_m, hδm_pos, hδm_le, hδm_sub⟩ : ∃ δ_m > 0, δ_m ≤ 1 / 16 ∧
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + 2 * δ_m ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1 + 2 * δ_m} ⊆ U_m := by
    obtain ⟨r_th, hr_pos, hr_sub⟩ := hKdisc_cpt.exists_thickening_subset_open hUm_open hKdisc_sub_Um
    refine ⟨min (r_th / 8) (1 / 16), lt_min (by positivity) (by norm_num), min_le_right _ _, fun z ⟨h1, h2⟩ => ?_⟩
    let u0 : Euc2 := if ‖(euc4ToEuc2Prod z).1‖ ≤ 1 then (euc4ToEuc2Prod z).1 else ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1
    let v0 : Euc2 := if ‖(euc4ToEuc2Prod z).2‖ ≤ 1 then (euc4ToEuc2Prod z).2 else ‖(euc4ToEuc2Prod z).2‖⁻¹ • (euc4ToEuc2Prod z).2
    let w0 : Euc4 := euc2ProdToEuc4 (u0, v0)
    have hw0_K : w0 ∈ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
      refine ⟨?_, ?_⟩
      · simp only [w0, euc4ToEuc2Prod_euc2ProdToEuc4, u0]; split_ifs with h
        · exact h
        · push Not at h; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]
      · simp only [w0, euc4ToEuc2Prod_euc2ProdToEuc4, v0]; split_ifs with h
        · exact h
        · push Not at h; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]
    have hdu : ‖(euc4ToEuc2Prod z).1 - u0‖ ≤ r_th / 4 := by
      dsimp only [u0]; split_ifs with h
      · rw [sub_self, norm_zero]; positivity
      · push Not at h; have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
        have hsub : (euc4ToEuc2Prod z).1 - ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1 =
            ((‖(euc4ToEuc2Prod z).1‖ - 1) * ‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1 := by
          rw [sub_mul, one_mul, mul_inv_cancel₀ hpos.ne', sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (by linarith), abs_of_pos hpos,
          mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
        linarith [min_le_left (r_th / 8) (1 / 16 : ℝ)]
    have hdv : ‖(euc4ToEuc2Prod z).2 - v0‖ ≤ r_th / 4 := by
      dsimp only [v0]; split_ifs with h
      · rw [sub_self, norm_zero]; positivity
      · push Not at h; have hpos : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith
        have hsub : (euc4ToEuc2Prod z).2 - ‖(euc4ToEuc2Prod z).2‖⁻¹ • (euc4ToEuc2Prod z).2 =
            ((‖(euc4ToEuc2Prod z).2‖ - 1) * ‖(euc4ToEuc2Prod z).2‖⁻¹) • (euc4ToEuc2Prod z).2 := by
          rw [sub_mul, one_mul, mul_inv_cancel₀ hpos.ne', sub_smul, one_smul]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (by linarith), abs_of_pos hpos,
          mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
        linarith [min_le_left (r_th / 8) (1 / 16 : ℝ)]
    have hdist : dist z w0 < r_th := by
      have hsq : dist z w0 ^ 2 = ‖(euc4ToEuc2Prod z).1 - u0‖ ^ 2 + ‖(euc4ToEuc2Prod z).2 - v0‖ ^ 2 := by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand, euc2_norm_sq_expand]
        simp [w0, euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3,
          mkEuc2_apply_0, mkEuc2_apply_1]; ring
      nlinarith only [hsq, hdu, hdv, hr_pos, dist_nonneg (x := z) (y := w0),
        norm_nonneg ((euc4ToEuc2Prod z).1 - u0), norm_nonneg ((euc4ToEuc2Prod z).2 - v0)]
    exact hr_sub (Metric.mem_thickening_iff.mpr ⟨w0, hw0_K, hdist⟩)
  have hsatM_cd : ContDiff ℝ ∞ (extSatM δ_m) := by
    have hsq : ContDiff ℝ ∞ (fun u : Euc2 => ‖u‖ ^ 2) := by
      rw [show (fun u : Euc2 => ‖u‖ ^ 2) = fun u => u 0 ^ 2 + u 1 ^ 2 from funext euc2_norm_sq_expand]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
    exact (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((hsq.sub contDiff_const).div_const δ_m))).smul contDiff_id
  have hsatM_id : ∀ u : Euc2, ‖u‖ ≤ 1 + δ_m / 2 → extSatM δ_m u = u := fun u hu => by
    dsimp only [extSatM]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [hu, norm_nonneg u, hδm_pos]) hδm_pos.le), sub_zero, one_smul]
  have hsatM_bd : ∀ u : Euc2, ‖extSatM δ_m u‖ ≤ 1 + 2 * δ_m := fun u => by
    dsimp only [extSatM]; rw [norm_smul, Real.norm_eq_abs]
    have h0 := Real.smoothTransition.nonneg ((‖u‖ ^ 2 - (1 + δ_m / 2) ^ 2) / δ_m)
    have h1 := Real.smoothTransition.le_one ((‖u‖ ^ 2 - (1 + δ_m / 2) ^ 2) / δ_m)
    rw [abs_of_nonneg (by linarith)]
    by_cases hbig : (1 + 2 * δ_m) ^ 2 ≤ ‖u‖ ^ 2
    · rw [Real.smoothTransition.one_of_one_le ((one_le_div hδm_pos).mpr (by nlinarith only [hbig, hδm_pos, hδm_le]))]; norm_num; linarith only [hδm_pos]
    · push Not at hbig
      have hu_lt : ‖u‖ < 1 + 2 * δ_m := by nlinarith only [hbig, norm_nonneg u, hδm_pos]
      nlinarith only [h0, h1, hu_lt, norm_nonneg u, hδm_pos]
  have hsatM4_cd : ContDiff ℝ ∞ (extSatM4 δ_m) :=
    euc2ProdToEuc4CLM.contDiff.comp ((hsatM_cd.comp euc4FstCLM.contDiff).prodMk (hsatM_cd.comp euc4SndCLM.contDiff))
  have hsatM4_Um : ∀ z : Euc4, extSatM4 δ_m z ∈ U_m := fun z =>
    hδm_sub ⟨by simp [extSatM4, euc4ToEuc2Prod_euc2ProdToEuc4, hsatM_bd],
      by simp [extSatM4, euc4ToEuc2Prod_euc2ProdToEuc4, hsatM_bd]⟩
  let extM : Euc4 → M := fun z => S.torusMap j (G_ext (extSatM4 δ_m z))
  have hextM_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extM := fun z =>
    ((S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds (hWext_dom (hsatM4_Um z).2))).comp z
      (((hGext_cd.contDiffAt (hU1_open.mem_nhds (hsatM4_Um z).1)).contMDiffAt).comp z hsatM4_cd.contMDiff.contMDiffAt)
  have hextM_on_disc : ∀ p : StandardHandle,
      extM (handleToEuc4 p) = S.torusMap j (extLinkingAnnulus4D ε α ρ (extAffMerid (handleToEuc4 p))) := fun p => by
    have hsat : extSatM4 δ_m (handleToEuc4 p) = handleToEuc4 p := by
      dsimp only [extSatM4, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4,
        hsatM_id p.1.1 (by linarith [mem_closedBall_zero_iff.mp p.1.2]),
        hsatM_id p.2.1 (by linarith [mem_closedBall_zero_iff.mp p.2.2])]
    change S.torusMap j (G_ext (extSatM4 δ_m (handleToEuc4 p))) = _; rw [hsat]; rfl
  have hAff_bounds : ∀ p : StandardHandle,
      1 / 2 ≤ ‖(euc4ToEuc2Prod (extAffMerid (handleToEuc4 p))).1‖ ∧
      ‖(euc4ToEuc2Prod (extAffMerid (handleToEuc4 p))).1‖ ≤ 3 / 2 ∧
      ‖(euc4ToEuc2Prod (extAffMerid (handleToEuc4 p))).2‖ ≤ 1 := fun p => by
    have hn := hGloc_norm (handleToEuc4 p) (by
      rw [euc4ToEuc2Prod_handleToEuc4]; linarith [mem_closedBall_zero_iff.mp p.1.2])
    exact ⟨by linarith [hn.1], by linarith [hn.2],
      by simp [extAffMerid, handleToEuc4, mem_closedBall_zero_iff.mp p.2.2]⟩
  have hmem_W : ∀ p : StandardHandle, extLinkingAnnulus4D ε α ρ (extAffMerid (handleToEuc4 p)) ∈ W_ext := fun p =>
    (hKdisc_sub_Um ⟨by simp [handleToEuc4, mem_closedBall_zero_iff.mp p.1.2],
      by simp [handleToEuc4, mem_closedBall_zero_iff.mp p.2.2]⟩).2
  let fr : StandardHandle → M := fun p => extM (handleToEuc4 p)
  have hinj_disc : Set.InjOn fr Set.univ := fun p₁ _ p₂ _ hEq => by
    dsimp only [fr] at hEq; rw [hextM_on_disc p₁, hextM_on_disc p₂] at hEq
    have h1 := hWext_inj (hmem_W p₁) (hmem_W p₂) hEq
    have h2 := extLinkingAnnulus4D_injOn hε0 hε8 hα0 hα hρ0 hρ (hAff_bounds p₁) (hAff_bounds p₂) h1
    have h3 : handleToEuc4 p₁ = handleToEuc4 p₂ := by
      have := congrArg extAffMeridInv h2; rwa [haff_left, haff_left] at this
    exact isEmbedding_handleToEuc4.injective h3
  let b_ext := extLinkAnnMeridBdry S j hWext_dom hWext_inj hWext_K hε0 hε8 hα0 hα hρ0 hρ hAnn_W
  let D_cap : SmoothCap4D b_ext :=
    { disc :=
        { framing := ⟨fr, hextM_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
          agrees_boundary := fun q => by
            change extM (handleToEuc4 q.1) = S.torusMap j (extLinkingAnnulus4D ε α ρ (mobiusPants4D (handleToEuc4 q.1)))
            rw [hextM_on_disc q.1]
            congr 2; simp only [extAffMerid, mobiusPants4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
              mobiusPants2D_on_unit_circle (mem_sphere_zero_iff_norm.mp q.2)]
          disjoint_K := hWext_K.mono_left (by
            rintro _ ⟨p, rfl⟩; change extM (handleToEuc4 p) ∈ _; rw [hextM_on_disc p]; exact ⟨_, hmem_W p, rfl⟩)
          locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, hinj_disc⟩
          extMap := extM
          contMDiff_extMap := hextM_cd
          extMap_eq := fun _ => rfl }
      bij_fderiv := fun p => extMerid_bij_fderiv S j hWext_dom hε0 hε8 hα0 hα hρ0 hρ hδm_pos
        haff_cd haff_bij hU1_open hGext_cd hsatM_id (handleToEuc4 p)
        (by simp [handleToEuc4, mem_closedBall_zero_iff.mp p.1.2])
        (by simp [handleToEuc4, mem_closedBall_zero_iff.mp p.2.2])
        (hKdisc_sub_Um ⟨by simp [handleToEuc4, mem_closedBall_zero_iff.mp p.1.2],
          by simp [handleToEuc4, mem_closedBall_zero_iff.mp p.2.2]⟩).1
        (hmem_W p) (hAff_bounds p)
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hEq⟩
        have hEq' : fr p = fr q.1 := by
          change S.torusMap j (extLinkingAnnulus4D ε α ρ (mobiusPants4D (handleToEuc4 q.1))) = extM (handleToEuc4 p) at hEq
          change extM (handleToEuc4 p) = extM (handleToEuc4 q.1)
          rw [hextM_on_disc q.1]
          have hArg : extAffMerid (handleToEuc4 q.1) = mobiusPants4D (handleToEuc4 q.1) := by
            simp only [extAffMerid, mobiusPants4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
              mobiusPants2D_on_unit_circle (mem_sphere_zero_iff_norm.mp q.2)]
          rw [hArg]; exact hEq.symm
        have hpq := hinj_disc (mem_univ _) (mem_univ _) hEq'
        have hlt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
        have h1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
        rw [hpq] at hlt; linarith }
  have hD_fr : ∀ p : StandardHandle,
      D_cap.disc.framing p = S.torusMap j (extLinkingAnnulus4D ε α ρ (extAffMerid (handleToEuc4 p))) := fun p =>
    hextM_on_disc p
  have hD_core : ∀ x : ClosedD2,
      D_cap.disc.core x = S.torusMap j (extLinkingAnnulus4D ε α ρ (extAffMerid (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)))) := fun x =>
    hextM_on_disc (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  refine ⟨D_cap, ?_, ?_, ?_, ?_, hD_fr, ?_⟩
  · exact hinj_disc
  · ext y; constructor
    · rintro ⟨p, rfl⟩; rw [hD_fr p]
      refine ⟨extLinkingAnnulus4D ε α ρ (extAffMerid (handleToEuc4 p)),
        ⟨extAffMerid (handleToEuc4 p), ⟨?_, ?_⟩, rfl⟩, rfl⟩
      · simp only [extAffMerid, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), norm_flipV2]
        linarith [mem_closedBall_zero_iff.mp p.1.2]
      · simp only [extAffMerid, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2
    · rintro ⟨_, ⟨z, ⟨hz1, hz2⟩, rfl⟩, rfl⟩
      let u : Euc2 := (4 : ℝ) • flipV2 ((euc4ToEuc2Prod z).1 - torusAntiE0)
      have hu1 : ‖u‖ ≤ 1 := by
        dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4), norm_flipV2]; linarith
      let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu1⟩, ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz2⟩)
      refine ⟨p, ?_⟩; rw [hD_fr p]
      have harg : extAffMerid (handleToEuc4 p) = z := by
        dsimp only [extAffMerid, handleToEuc4, p, u]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have hsm : flipV2 ((4 : ℝ) • flipV2 ((euc4ToEuc2Prod z).1 - torusAntiE0)) =
            (4 : ℝ) • ((euc4ToEuc2Prod z).1 - torusAntiE0) := by
          change flipV2CLM ((4 : ℝ) • flipV2 _) = _; rw [map_smul]
          change (4 : ℝ) • flipV2 (flipV2 _) = _; rw [flipV2_invol]
        rw [hsm, smul_smul, show (1 / 4 : ℝ) * 4 = 1 by norm_num, one_smul, add_sub_cancel, euc2ProdToEuc4_euc4ToEuc2Prod]
      rw [harg]
  · rintro _ ⟨p, rfl⟩; rw [hD_fr p]; exact ⟨_, hmem_W p, rfl⟩
  · rw [hD_core]; exact congrArg (S.torusMap j) extAffMerid_center
  · intro x φ r' hr'1 hr'hi hEq hWmem
    rw [hD_core x] at hEq
    have h1 := hWext_inj (hmem_W (x, ⟨0, mem_closedBall_self zero_le_one⟩)) hWmem hEq
    exact extAffMerid_unique_hit hε0 hε8 hαabs hρ0 hρ32 x φ r' hr'1 hr'hi h1

end ExtMeridCap

end Poincare4DModern.Core
