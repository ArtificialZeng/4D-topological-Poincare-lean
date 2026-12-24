import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_GropeStdCollar4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 1c-i): Exterior Radial-Shift & Linking-Annulus Model
(`OAI_SwarmP1BDirect_Step1_ExtRadShift4D`)

Provides the exterior radial-shift diffeomorphism `extRadShift4D ε`, the strictly exterior
linking annulus `extLinkingAnnulus4D ε α ρ := extRadShift4D ε ∘ modelLinkingAnnulus4D α ρ`,
its disjointness from `modelPuncturedTorus4D` and from `extBasisModel4D true` outside the
meridian disc, and the embedded exterior meridian cap `extLinkAnnMeridCap`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

/-! ## Section 1 — Exterior Radial-Shift Diffeomorphism `extRadShift4D` -/

section ExtRadShift

/-- Open regular domain of `extRadShift4D`: `torusThickOpenDom` with `1/4 < ‖v‖ < 3/2`. -/
def extRadShiftDom : Set Euc4 :=
  {w : Euc4 | w ∈ torusThickOpenDom ∧ 1 / 4 < ‖torusThickInvV w‖ ∧ ‖torusThickInvV w‖ < 3 / 2}

/-- Open image domain of `extRadShift4D` (domain of `extRadShiftInv4D`): `1/2 < ‖v‖ < 3/2`. -/
def extRadShiftInvDom : Set Euc4 :=
  {y : Euc4 | y ∈ torusThickOpenDom ∧ 1 / 2 < ‖torusThickInvV y‖ ∧ ‖torusThickInvV y‖ < 3 / 2}

lemma isOpen_extRadShiftDom : IsOpen extRadShiftDom := by
  have hv : ContinuousOn (fun w : Euc4 => ‖torusThickInvV w‖) torusThickOpenDom :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.norm
  have h1 : IsOpen (torusThickOpenDom ∩ (fun w => ‖torusThickInvV w‖) ⁻¹' Ioo (1 / 4 : ℝ) (3 / 2)) :=
    hv.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioo
  convert h1 using 1
  ext w; simp only [extRadShiftDom, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, Set.mem_ofPred_eq]

lemma isOpen_extRadShiftInvDom : IsOpen extRadShiftInvDom := by
  have hv : ContinuousOn (fun w : Euc4 => ‖torusThickInvV w‖) torusThickOpenDom :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.norm
  have h1 : IsOpen (torusThickOpenDom ∩ (fun w => ‖torusThickInvV w‖) ⁻¹' Ioo (1 / 2 : ℝ) (3 / 2)) :=
    hv.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioo
  convert h1 using 1
  ext w; simp only [extRadShiftInvDom, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, Set.mem_ofPred_eq]

lemma step1_contDiff_torusThickMap :
    ContDiff ℝ ∞ (fun p : Euc2 × Euc2 × Euc2 => torusThickMap p.1 p.2.1 p.2.2) := by
  have hv0 : ContDiff ℝ ∞ (fun p : Euc2 × Euc2 × Euc2 => p.2.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hv1 : ContDiff ℝ ∞ (fun p : Euc2 × Euc2 × Euc2 => p.2.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (contDiff_snd.comp contDiff_snd)
  exact euc2ProdToEuc4CLM.contDiff.comp
    (((contDiff_const.add (contDiff_const.mul hv0)).smul contDiff_fst).prodMk
     ((contDiff_const.add (contDiff_const.mul hv1)).smul (contDiff_fst.comp contDiff_snd)))

/-- Smooth radial shift in the normal `v`-fiber of `torusThickOpenDom`:
`r ↦ (1 - ε) + 2 * ε * r`, sending `[5/8, 1] ↦ [1 + ε/4, 1 + ε]` strictly outside `modelPuncturedTorus4D`. -/
def extRadShift4D (ε : ℝ) (w : Euc4) : Euc4 :=
  let v := torusThickInvV w
  let r := ‖v‖
  torusThickMap (torusThickInvTheta w) (torusThickInvPhi w)
    (((1 - ε) + 2 * ε * r) • (r⁻¹ • v))

/-- Explicit smooth inverse of `extRadShift4D ε` on `extRadShiftInvDom`. -/
def extRadShiftInv4D (ε : ℝ) (y : Euc4) : Euc4 :=
  let v := torusThickInvV y
  let r' := ‖v‖
  torusThickMap (torusThickInvTheta y) (torusThickInvPhi y)
    (((r' - (1 - ε)) / (2 * ε)) • (r'⁻¹ • v))

lemma torusThickInv_unit_norms_ext {w : Euc4} (hw : w ∈ torusThickOpenDom) :
    ‖torusThickInvTheta w‖ = 1 ∧ ‖torusThickInvPhi w‖ = 1 := by
  have h1 : 0 < ‖(euc4ToEuc2Prod w).1‖ := by linarith [hw.1]
  have h2 : 0 < ‖(euc4ToEuc2Prod w).2‖ := by linarith [hw.2.2.1]
  refine ⟨?_, ?_⟩
  · unfold torusThickInvTheta
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1, inv_mul_cancel₀ h1.ne']
  · unfold torusThickInvPhi
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h2, inv_mul_cancel₀ h2.ne']

lemma torusThickMap_wide_inv_ext {θ φ v : Euc2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ < 2) :
    torusThickMap θ φ v ∈ torusThickOpenDom ∧
    torusThickInvTheta (torusThickMap θ φ v) = θ ∧
    torusThickInvPhi (torusThickMap θ φ v) = φ ∧
    torusThickInvV (torusThickMap θ φ v) = v := by
  have hv0 : |v 0| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_lt hv
  have hv1 : |v 1| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_lt hv
  have hc0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith [(abs_lt.mp hv0).1]
  have hc1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith [(abs_lt.mp hv1).1]
  have hn1 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc0, hθ, mul_one]
  have hn2 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc1, hφ, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change 1 / 2 < ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ ∧
      ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ < 3 / 2 ∧
      1 / 2 < ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ ∧
      ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ < 3 / 2
    rw [hn1, hn2]
    exact ⟨by linarith [(abs_lt.mp hv0).1], by linarith [(abs_lt.mp hv0).2],
      by linarith [(abs_lt.mp hv1).1], by linarith [(abs_lt.mp hv1).2]⟩
  · unfold torusThickInvTheta; rw [hn1]
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
    rw [inv_mul_cancel₀ hc0.ne', one_smul]
  · unfold torusThickInvPhi; rw [hn2]
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
    rw [inv_mul_cancel₀ hc1.ne', one_smul]
  · unfold torusThickInvV; rw [hn1, hn2]
    ext i; fin_cases i <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]

lemma extRadShift4D_torusInv {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    {w : Euc4} (hw : w ∈ extRadShiftDom) :
    extRadShift4D ε w ∈ extRadShiftInvDom ∧
    torusThickInvTheta (extRadShift4D ε w) = torusThickInvTheta w ∧
    torusThickInvPhi (extRadShift4D ε w) = torusThickInvPhi w ∧
    torusThickInvV (extRadShift4D ε w) =
      ((1 - ε) + 2 * ε * ‖torusThickInvV w‖) • (‖torusThickInvV w‖⁻¹ • torusThickInvV w) ∧
    ‖torusThickInvV (extRadShift4D ε w)‖ = (1 - ε) + 2 * ε * ‖torusThickInvV w‖ := by
  have hr_pos : 0 < ‖torusThickInvV w‖ := by linarith [hw.2.1]
  have hsc_pos : 0 < (1 - ε) + 2 * ε * ‖torusThickInvV w‖ := by nlinarith [hw.2.1]
  have hsc_lo : 1 / 2 < (1 - ε) + 2 * ε * ‖torusThickInvV w‖ := by nlinarith [hw.2.1]
  have hsc_hi : (1 - ε) + 2 * ε * ‖torusThickInvV w‖ < 3 / 2 := by nlinarith [hw.2.2]
  have hnorm_v : ‖((1 - ε) + 2 * ε * ‖torusThickInvV w‖) • (‖torusThickInvV w‖⁻¹ • torusThickInvV w)‖ =
      (1 - ε) + 2 * ε * ‖torusThickInvV w‖ := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hsc_pos,
      abs_inv, abs_of_pos hr_pos, inv_mul_cancel₀ hr_pos.ne', mul_one]
  have hunit := torusThickInv_unit_norms_ext hw.1
  have hinv := torusThickMap_wide_inv_ext hunit.1 hunit.2 (by rw [hnorm_v]; linarith)
  refine ⟨⟨hinv.1, ?_, ?_⟩, hinv.2.1, hinv.2.2.1, hinv.2.2.2, ?_⟩
  · rw [show torusThickInvV (extRadShift4D ε w) = _ from hinv.2.2.2, hnorm_v]; exact hsc_lo
  · rw [show torusThickInvV (extRadShift4D ε w) = _ from hinv.2.2.2, hnorm_v]; exact hsc_hi
  · rw [show torusThickInvV (extRadShift4D ε w) = _ from hinv.2.2.2, hnorm_v]

lemma extRadShift4D_leftInv {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    {w : Euc4} (hw : w ∈ extRadShiftDom) :
    extRadShiftInv4D ε (extRadShift4D ε w) = w := by
  have hinv := extRadShift4D_torusInv hε0 hε8 hw
  have hr_pos : 0 < ‖torusThickInvV w‖ := by linarith [hw.2.1]
  have hsc_pos : 0 < (1 - ε) + 2 * ε * ‖torusThickInvV w‖ := by nlinarith [hw.2.1]
  unfold extRadShiftInv4D; dsimp only
  rw [hinv.2.1, hinv.2.2.1, hinv.2.2.2.2, hinv.2.2.2.1]
  have hcancel : (((1 - ε) + 2 * ε * ‖torusThickInvV w‖) - (1 - ε)) / (2 * ε) = ‖torusThickInvV w‖ := by
    field_simp [hε0.ne']; ring
  rw [hcancel, smul_smul, smul_smul, smul_smul,
    mul_assoc (‖torusThickInvV w‖), inv_mul_cancel₀ hsc_pos.ne', mul_one,
    mul_inv_cancel₀ hr_pos.ne', one_smul, torusThickMap_torusThickInv hw.1]

lemma contDiffOn_extRadShift4D (ε : ℝ) : ContDiffOn ℝ ∞ (extRadShift4D ε) extRadShiftDom := by
  have hinv : ContDiffOn ℝ ∞ (fun w => (torusThickInvTheta w, (torusThickInvPhi w, torusThickInvV w))) extRadShiftDom :=
    contDiffOn_torusThickInv.mono fun _ hw => hw.1
  have hθ : ContDiffOn ℝ ∞ torusThickInvTheta extRadShiftDom := contDiff_fst.comp_contDiffOn hinv
  have hφ : ContDiffOn ℝ ∞ torusThickInvPhi extRadShiftDom := (contDiff_fst.comp contDiff_snd).comp_contDiffOn hinv
  have hv : ContDiffOn ℝ ∞ torusThickInvV extRadShiftDom := (contDiff_snd.comp contDiff_snd).comp_contDiffOn hinv
  have hr : ContDiffOn ℝ ∞ (fun w => ‖torusThickInvV w‖) extRadShiftDom :=
    hv.norm ℝ fun w hw => norm_ne_zero_iff.mp (by linarith [hw.2.1])
  have hrinv : ContDiffOn ℝ ∞ (fun w => ‖torusThickInvV w‖⁻¹) extRadShiftDom :=
    hr.inv fun w hw => by linarith [hw.2.1]
  have hsc : ContDiffOn ℝ ∞ (fun w => (1 - ε) + 2 * ε * ‖torusThickInvV w‖) extRadShiftDom :=
    contDiffOn_const.add (contDiffOn_const.mul hr)
  exact step1_contDiff_torusThickMap.comp_contDiffOn (hθ.prodMk (hφ.prodMk (hsc.smul (hrinv.smul hv))))

lemma contDiffOn_extRadShiftInv4D (ε : ℝ) : ContDiffOn ℝ ∞ (extRadShiftInv4D ε) extRadShiftInvDom := by
  have hinv : ContDiffOn ℝ ∞ (fun w => (torusThickInvTheta w, (torusThickInvPhi w, torusThickInvV w))) extRadShiftInvDom :=
    contDiffOn_torusThickInv.mono fun _ hw => hw.1
  have hθ : ContDiffOn ℝ ∞ torusThickInvTheta extRadShiftInvDom := contDiff_fst.comp_contDiffOn hinv
  have hφ : ContDiffOn ℝ ∞ torusThickInvPhi extRadShiftInvDom := (contDiff_fst.comp contDiff_snd).comp_contDiffOn hinv
  have hv : ContDiffOn ℝ ∞ torusThickInvV extRadShiftInvDom := (contDiff_snd.comp contDiff_snd).comp_contDiffOn hinv
  have hr : ContDiffOn ℝ ∞ (fun w => ‖torusThickInvV w‖) extRadShiftInvDom :=
    hv.norm ℝ fun w hw => norm_ne_zero_iff.mp (by linarith [hw.2.1])
  have hrinv : ContDiffOn ℝ ∞ (fun w => ‖torusThickInvV w‖⁻¹) extRadShiftInvDom :=
    hr.inv fun w hw => by linarith [hw.2.1]
  have hsc : ContDiffOn ℝ ∞ (fun w => (‖torusThickInvV w‖ - (1 - ε)) / (2 * ε)) extRadShiftInvDom :=
    (hr.sub contDiffOn_const).div_const (2 * ε)
  exact step1_contDiff_torusThickMap.comp_contDiffOn (hθ.prodMk (hφ.prodMk (hsc.smul (hrinv.smul hv))))

lemma extRadShift4D_bijective_fderiv {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    {w : Euc4} (hw : w ∈ extRadShiftDom) :
    Function.Bijective (fderiv ℝ (extRadShift4D ε) w) := by
  have hmem := (extRadShift4D_torusInv hε0 hε8 hw).1
  have hf := ((contDiffOn_extRadShift4D ε).contDiffAt (isOpen_extRadShiftDom.mem_nhds hw)).differentiableAt (by simp)
  have hg := ((contDiffOn_extRadShiftInv4D ε).contDiffAt (isOpen_extRadShiftInvDom.mem_nhds hmem)).differentiableAt (by simp)
  have hev : (extRadShiftInv4D ε ∘ extRadShift4D ε) =ᶠ[𝓝 w] id :=
    Filter.eventually_of_mem (isOpen_extRadShiftDom.mem_nhds hw) fun x hx => extRadShift4D_leftInv hε0 hε8 hx
  have hcomp : fderiv ℝ (extRadShiftInv4D ε) (extRadShift4D ε w) ∘L fderiv ℝ (extRadShift4D ε) w =
      ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp w hg hf, hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (extRadShift4D ε) w) := fun v₁ v₂ hv => by
    have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₁) hcomp
    have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v₂) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, hv, h2]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma extRadShift4D_not_mem_torus {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    {w : Euc4} (hw : w ∈ extRadShiftDom) (hr : 1 / 2 < ‖torusThickInvV w‖) :
    extRadShift4D ε w ∉ modelPuncturedTorus4D := by
  rintro ⟨⟨⟨θ, φ⟩, v⟩, _, hEq⟩
  have hinv_s := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
    (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
  have hnorm_le1 : ‖torusThickInvV (extRadShift4D ε w)‖ ≤ 1 := by
    rw [← hEq, hinv_s.2.2]; exact mem_closedBall_zero_iff.mp v.2
  have hnorm_gt1 : 1 < ‖torusThickInvV (extRadShift4D ε w)‖ := by
    rw [(extRadShift4D_torusInv hε0 hε8 hw).2.2.2.2]; nlinarith
  linarith

/-- Radial-unit projection onto `‖v‖ = 1` inside `torusThickOpenDom`. -/
def extRadUnitProj (w : Euc4) : Euc4 :=
  torusThickMap (torusThickInvTheta w) (torusThickInvPhi w)
    (‖torusThickInvV w‖⁻¹ • torusThickInvV w)

lemma continuousOn_extRadUnitProj : ContinuousOn extRadUnitProj extRadShiftDom := by
  have hinv : ContDiffOn ℝ ∞ (fun w => (torusThickInvTheta w, (torusThickInvPhi w, torusThickInvV w))) extRadShiftDom :=
    contDiffOn_torusThickInv.mono fun _ hw => hw.1
  have hθ : ContDiffOn ℝ ∞ torusThickInvTheta extRadShiftDom := contDiff_fst.comp_contDiffOn hinv
  have hφ : ContDiffOn ℝ ∞ torusThickInvPhi extRadShiftDom := (contDiff_fst.comp contDiff_snd).comp_contDiffOn hinv
  have hv : ContDiffOn ℝ ∞ torusThickInvV extRadShiftDom := (contDiff_snd.comp contDiff_snd).comp_contDiffOn hinv
  have hr : ContDiffOn ℝ ∞ (fun w => ‖torusThickInvV w‖) extRadShiftDom :=
    hv.norm ℝ fun w hw => norm_ne_zero_iff.mp (by linarith [hw.2.1])
  have hrinv : ContDiffOn ℝ ∞ (fun w => ‖torusThickInvV w‖⁻¹) extRadShiftDom :=
    hr.inv fun w hw => by linarith [hw.2.1]
  exact (step1_contDiff_torusThickMap.comp_contDiffOn (hθ.prodMk (hφ.prodMk (hrinv.smul hv)))).continuousOn

lemma extRadShift4D_dist_unitProj_le {ε : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    {w : Euc4} (hw : w ∈ extRadShiftDom) (hrlo : 5 / 8 ≤ ‖torusThickInvV w‖) (hrhi : ‖torusThickInvV w‖ ≤ 1) :
    dist (extRadShift4D ε w) (extRadUnitProj w) ≤ ε := by
  have hunit := torusThickInv_unit_norms_ext hw.1
  have hr_pos : 0 < ‖torusThickInvV w‖ := by linarith
  let u : Euc2 := ‖torusThickInvV w‖⁻¹ • torusThickInvV w
  have hu1 : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, inv_mul_cancel₀ hr_pos.ne']
  let lam : ℝ := (1 - ε) + 2 * ε * ‖torusThickInvV w‖
  have hlam_ge : 1 ≤ lam := by dsimp only [lam]; nlinarith
  have hlam_le : lam ≤ 1 + ε := by dsimp only [lam]; nlinarith
  change dist (torusThickMap (torusThickInvTheta w) (torusThickInvPhi w) (lam • u))
    (torusThickMap (torusThickInvTheta w) (torusThickInvPhi w) u) ≤ ε
  rw [dist_eq_norm]
  have hsub : torusThickMap (torusThickInvTheta w) (torusThickInvPhi w) (lam • u) -
      torusThickMap (torusThickInvTheta w) (torusThickInvPhi w) u =
      euc2ProdToEuc4 (((1 / 4 : ℝ) * (lam - 1) * u 0) • torusThickInvTheta w,
                      ((1 / 4 : ℝ) * (lam - 1) * u 1) • torusThickInvPhi w) := by
    unfold torusThickMap
    have hsplit : ∀ a₁ a₂ b₁ b₂ : Euc2,
        euc2ProdToEuc4 (a₁, b₁) - euc2ProdToEuc4 (a₂, b₂) = euc2ProdToEuc4 (a₁ - a₂, b₁ - b₂) := fun _ _ _ _ => by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [hsplit]; congr 1
    refine Prod.ext ?_ ?_
    · dsimp only; rw [← sub_smul]; congr 1; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    · dsimp only; rw [← sub_smul]; congr 1; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  rw [hsub]
  have hsq : ‖euc2ProdToEuc4 (((1 / 4 : ℝ) * (lam - 1) * u 0) • torusThickInvTheta w,
      ((1 / 4 : ℝ) * (lam - 1) * u 1) • torusThickInvPhi w)‖ ^ 2 = ((1 / 4 : ℝ) * (lam - 1)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [euc2ProdToEuc4, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3,
      PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have hθsq : (torusThickInvTheta w) 0 ^ 2 + (torusThickInvTheta w) 1 ^ 2 = 1 := by
      rw [← euc2_norm_sq_expand, hunit.1]; norm_num
    have hφsq : (torusThickInvPhi w) 0 ^ 2 + (torusThickInvPhi w) 1 ^ 2 = 1 := by
      rw [← euc2_norm_sq_expand, hunit.2]; norm_num
    have husq : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hu1]; norm_num
    calc
      ((1 / 4 : ℝ) * (lam - 1) * u 0 * (torusThickInvTheta w) 0) ^ 2 +
          ((1 / 4 : ℝ) * (lam - 1) * u 0 * (torusThickInvTheta w) 1) ^ 2 +
          ((1 / 4 : ℝ) * (lam - 1) * u 1 * (torusThickInvPhi w) 0) ^ 2 +
          ((1 / 4 : ℝ) * (lam - 1) * u 1 * (torusThickInvPhi w) 1) ^ 2
        = ((1 / 4 : ℝ) * (lam - 1)) ^ 2 *
            (u 0 ^ 2 * ((torusThickInvTheta w) 0 ^ 2 + (torusThickInvTheta w) 1 ^ 2) +
             u 1 ^ 2 * ((torusThickInvPhi w) 0 ^ 2 + (torusThickInvPhi w) 1 ^ 2)) := by ring
      _ = ((1 / 4 : ℝ) * (lam - 1)) ^ 2 := by rw [hθsq, hφsq]; nlinarith [husq]
  nlinarith [hsq, norm_nonneg (euc2ProdToEuc4 (((1 / 4 : ℝ) * (lam - 1) * u 0) • torusThickInvTheta w,
    ((1 / 4 : ℝ) * (lam - 1) * u 1) • torusThickInvPhi w))]

/-- Exact boundary matching: `extRadShift4D ε` applied to `torusBasisAMap p` agrees IDENTICALLY
with `extBasisModel4D false ∘ collarLinMap Λ` at radius `1 - ε / Λ`! -/
lemma extRadShift4D_torusBasisA_eq_extBasis {ε Λ : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hΛ0 : 0 < Λ) (hc : ε / Λ < 1 / 2) (p : attachingRegion) :
    extRadShift4D ε (torusBasisAMap p) =
      extBasisModel4D false (collarLinMap Λ (euc2ProdToEuc4 ((1 - ε / Λ) • p.1.1.1, p.1.2.1))) := by
  have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have h1mc_pos : 0 < 1 - ε / Λ := by linarith
  have h1me_pos : 0 < 1 - ε := by linarith
  have hnu : ‖(1 - ε / Λ) • (p.1.1 : Euc2)‖ = 1 - ε / Λ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1mc_pos, hp1, mul_one]
  have hcl : collarLinMap Λ (euc2ProdToEuc4 ((1 - ε / Λ) • p.1.1.1, p.1.2.1)) =
      euc2ProdToEuc4 ((1 - ε) • p.1.1.1, p.1.2.1) := by
    unfold collarLinMap; dsimp only
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, hnu, smul_smul]
    congr 1
    refine Prod.ext ?_ rfl
    have hΛe : Λ - ε ≠ 0 := by
      have : ε < Λ / 2 := (div_lt_iff₀ hΛ0).mp hc |> fun h => by linarith
      linarith
    dsimp only; congr 1; field_simp [hΛ0.ne', h1mc_pos.ne', hΛe]; ring
  rw [hcl]
  have hnu2 : ‖(1 - ε) • (p.1.1 : Euc2)‖ = 1 - ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1me_pos, hp1, mul_one]
  have hdir : (1 - ε)⁻¹ • ((1 - ε) • (p.1.1 : Euc2)) = p.1.1.1 := by
    rw [smul_smul, inv_mul_cancel₀ h1me_pos.ne', one_smul]
  have hφ_norm : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv_norm : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusBaseE0]
  have hinv := torusThickMap_wide_inv_ext hp1 hφ_norm (by rw [hv_norm]; norm_num)
  unfold extRadShift4D torusBasisAMap extBasisModel4D
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hnu2, hdir, Bool.false_eq_true, ↓reduceIte]
  rw [hinv.2.1, hinv.2.2.1, hinv.2.2.2, hv_norm, inv_one, one_smul]
  congr 1
  · congr 1; ring
  · congr 1
    · ring
    · congr 1; ring

end ExtRadShift

/-! ## Section 2 — Exterior Linking Annulus `extLinkingAnnulus4D` & Meridian Cap `extLinkAnnMeridCap` -/

section ExtLinkingAnnulus

/-- Strictly exterior linking annulus `extRadShift4D ε ∘ modelLinkingAnnulus4D α ρ`. -/
def extLinkingAnnulus4D (ε α ρ : ℝ) (z : Euc4) : Euc4 :=
  extRadShift4D ε (modelLinkingAnnulus4D α ρ z)

lemma modelLinkingAnnulus4D_mem_extRadShiftDom {α ρ : ℝ} (hα : |α| ≤ 1 / 16)
    (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) {z : Euc4}
    (hu1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hu2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    modelLinkingAnnulus4D α ρ z ∈ extRadShiftDom ∧
    5 / 8 ≤ ‖torusThickInvV (modelLinkingAnnulus4D α ρ z)‖ ∧
    ‖torusThickInvV (modelLinkingAnnulus4D α ρ z)‖ ≤ 1 ∧
    (1 : ℝ) ≤ ‖torusThickInvPhi (modelLinkingAnnulus4D α ρ z) - torusBaseE0‖ ^ 2 := by
  have hru_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
  let s : ℝ := 2 * (‖(euc4ToEuc2Prod z).1‖ - 1)
  have hs1 : -1 ≤ s ∧ s ≤ 1 := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
  have hv1 : |(euc4ToEuc2Prod z).2 1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (euc4ToEuc2Prod z).2 1).trans hv
  have hrv : |ρ * (euc4ToEuc2Prod z).2 1| ≤ 1 / 32 := by
    rw [abs_mul, abs_of_pos hρ0]; nlinarith [abs_nonneg ((euc4ToEuc2Prod z).2 1)]
  let rad : ℝ := 1 - (1 / 4 : ℝ) * (1 - s ^ 2) * (1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z).2 1)
  have hrad_lo : 5 / 8 ≤ rad := by
    dsimp only [rad]; rcases abs_le.mp hrv with ⟨hlo, hhi⟩
    have hss : 0 ≤ 1 - s ^ 2 ∧ 1 - s ^ 2 ≤ 1 := ⟨by nlinarith [hs1.1, hs1.2], by nlinarith [sq_nonneg s]⟩
    nlinarith
  have hrad_hi : rad ≤ 1 := by
    dsimp only [rad]; rcases abs_le.mp hrv with ⟨hlo, hhi⟩
    have hss : 0 ≤ 1 - s ^ 2 := by nlinarith [hs1.1, hs1.2]
    nlinarith
  have hθ1 : ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hru_pos, inv_mul_cancel₀ hru_pos.ne']
  have hφ_norm : ‖rotAngle2D ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv_norm : ‖rad • rotAngle2D (Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z).2 0) torusBaseE0‖ = rad := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), norm_rotAngle2D, norm_torusBaseE0, mul_one]
  have hinv := torusThickMap_wide_inv_ext hθ1 hφ_norm (by rw [hv_norm]; linarith)
  have hM_eq : modelLinkingAnnulus4D α ρ z =
      torusThickMap (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)
        (rotAngle2D ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)) torusAntiE0)
        (rad • rotAngle2D (Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z).2 0) torusBaseE0) := rfl
  rw [hM_eq]
  have hEqV : torusThickInvV (torusThickMap (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)
      (rotAngle2D ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)) torusAntiE0)
      (rad • rotAngle2D (Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z).2 0) torusBaseE0)) =
      rad • rotAngle2D (Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z).2 0) torusBaseE0 := hinv.2.2.2
  have hφ_abs : |(1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)| ≤ 1 / 8 := by
    have hsin : |Real.sin α| ≤ 1 / 16 := Real.abs_sin_le_abs.trans hα
    have h1 : |Real.sin α + ρ * (euc4ToEuc2Prod z).2 1| ≤ 1 := (abs_add_le _ _).trans (by linarith)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    have hs_a : |s| ≤ 1 := abs_le.mpr hs1
    nlinarith [abs_nonneg s, abs_nonneg (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)]
  have hφ_dist : (1 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)) torusAntiE0 - torusBaseE0‖ ^ 2 := by
    have h0 : (rotAngle2D ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)) torusAntiE0) 0 ≤ -(1 / 2 : ℝ) := by
      rw [rotAngle2D_torusAntiE0]; simp only [Matrix.cons_val_zero]
      have hcos := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1))
      nlinarith [sq_abs ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)),
        (abs_le.mp hφ_abs).1, (abs_le.mp hφ_abs).2]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, torusBaseE0, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
      Real.norm_eq_abs, sq_abs]
    nlinarith
  refine ⟨⟨hinv.1, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hEqV, hv_norm]; linarith
  · rw [hEqV, hv_norm]; linarith
  · rw [hEqV, hv_norm]; exact hrad_lo
  · rw [hEqV, hv_norm]; exact hrad_hi
  · rw [hinv.2.2.1]; exact hφ_dist

lemma extLinkingAnnulus4D_not_mem_torus {ε α ρ : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) {z : Euc4}
    (hu1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hu2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    extLinkingAnnulus4D ε α ρ z ∉ modelPuncturedTorus4D := by
  have hm := modelLinkingAnnulus4D_mem_extRadShiftDom hα hρ0 hρ hu1 hu2 hv
  exact extRadShift4D_not_mem_torus hε0 hε8 hm.1 (by linarith [hm.2.1])

lemma extLinkingAnnulus4D_norm_v_bounds {ε α ρ : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32) {z : Euc4}
    (hu1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hu2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    1 + ε / 4 ≤ ‖torusThickInvV (extLinkingAnnulus4D ε α ρ z)‖ ∧
    ‖torusThickInvV (extLinkingAnnulus4D ε α ρ z)‖ ≤ 1 + ε := by
  have hm := modelLinkingAnnulus4D_mem_extRadShiftDom hα hρ0 hρ hu1 hu2 hv
  rw [extLinkingAnnulus4D, (extRadShift4D_torusInv hε0 hε8 hm.1).2.2.2.2]
  exact ⟨by nlinarith [hm.2.1], by nlinarith [hm.2.2.1]⟩

lemma extLinkingAnnulus4D_injOn {ε α ρ : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hα0 : 0 < α) (hα : α ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 4) :
    Set.InjOn (extLinkingAnnulus4D ε α ρ)
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := fun z₁ hz₁ z₂ hz₂ hEq => by
  have hαabs : |α| ≤ 1 / 16 := by rwa [abs_of_pos hα0]
  have hρ32 : ρ ≤ 1 / 32 := by have := Real.sin_le hα0.le; linarith
  have hm₁ := (modelLinkingAnnulus4D_mem_extRadShiftDom hαabs hρ0 hρ32 hz₁.1 hz₁.2.1 hz₁.2.2).1
  have hm₂ := (modelLinkingAnnulus4D_mem_extRadShiftDom hαabs hρ0 hρ32 hz₂.1 hz₂.2.1 hz₂.2.2).1
  have hEq' : modelLinkingAnnulus4D α ρ z₁ = modelLinkingAnnulus4D α ρ z₂ := by
    have := congrArg (extRadShiftInv4D ε) hEq
    dsimp only [extLinkingAnnulus4D] at this
    rwa [extRadShift4D_leftInv hε0 hε8 hm₁, extRadShift4D_leftInv hε0 hε8 hm₂] at this
  exact modelLinkingAnnulus4D_injOn hα0 hα hρ0 hρ hz₁ hz₂ hEq'

lemma extLinkingAnnulus4D_bijective_fderiv {ε α ρ : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hα0 : 0 < α) (hα : α ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ Real.sin α / 4)
    {z : Euc4} (hu1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hu2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    Function.Bijective (fderiv ℝ (extLinkingAnnulus4D ε α ρ) z) := by
  have hαabs : |α| ≤ 1 / 16 := by rwa [abs_of_pos hα0]
  have hρ32 : ρ ≤ 1 / 32 := by have := Real.sin_le hα0.le; linarith
  have hm := (modelLinkingAnnulus4D_mem_extRadShiftDom hαabs hρ0 hρ32 hu1 hu2 hv).1
  have h1 := ((contDiffOn_extRadShift4D ε).contDiffAt (isOpen_extRadShiftDom.mem_nhds hm)).differentiableAt (by simp)
  have h2 := ((modelLinkingAnnulus4D_contDiffOn α ρ).contDiffAt
    (((isOpen_lt continuous_const continuous_norm).preimage euc4FstCLM.continuous).mem_nhds
      (by change (1 / 4 : ℝ) < ‖(euc4ToEuc2Prod z).1‖; linarith))).differentiableAt (by simp)
  change Function.Bijective (fderiv ℝ (extRadShift4D ε ∘ modelLinkingAnnulus4D α ρ) z)
  rw [fderiv_comp z h1 h2]
  exact (extRadShift4D_bijective_fderiv hε0 hε8 hm).comp
    (modelLinkingAnnulus4D_bijective_fderiv hα0 hα hρ0 hρ hu1 hu2 hv)

/-- **Exterior Body vs `G_B` Collar Disjointness**: Outside the open meridian disc
`‖u - torusAntiE0‖ < 1/4`, `extLinkingAnnulus4D ε α ρ` is 100% DISJOINT from the ENTIRE 4D
thickened exterior collar `extBasisModel4D true` of `basisB`! -/
lemma extLinkingAnnulus4D_disj_extBasisB_outside_merid
    {ε α ρ : ℝ} (hε0 : 0 < ε) (hε8 : ε ≤ 1 / 8)
    (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    {z z_B : Euc4} (hu1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hu2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2)
    (hmerid : 1 / 4 ≤ ‖(euc4ToEuc2Prod z).1 - torusAntiE0‖) (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1)
    (hzB : z_B ∈ extBasisDom) (hwB : ‖(euc4ToEuc2Prod z_B).2‖ ≤ 1) :
    extLinkingAnnulus4D ε α ρ z ≠ extBasisModel4D true z_B := by
  intro hEq
  have hru_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
  have hm := modelLinkingAnnulus4D_mem_extRadShiftDom hα hρ0 hρ hu1 hu2 hv
  have hinvA := extRadShift4D_torusInv hε0 hε8 hm.1
  have hinvB := extBasisModel4D_torusInv true hzB
  let s : ℝ := 2 * (‖(euc4ToEuc2Prod z).1‖ - 1)
  let rad : ℝ := 1 - (1 / 4 : ℝ) * (1 - s ^ 2) * (1 + (1 / 2 : ℝ) * ρ * (euc4ToEuc2Prod z).2 1)
  have hrv : |ρ * (euc4ToEuc2Prod z).2 1| ≤ 1 / 32 := by
    rw [abs_mul, abs_of_pos hρ0]
    have h1' : |(euc4ToEuc2Prod z).2 1| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (euc4ToEuc2Prod z).2 1).trans hv
    nlinarith [abs_nonneg ((euc4ToEuc2Prod z).2 1)]
  have hrad_pos : 0 < rad := by
    dsimp only [rad, s]; rcases abs_le.mp hrv with ⟨hlo, hhi⟩
    have hss : 0 ≤ 1 - (2 * (‖(euc4ToEuc2Prod z).1‖ - 1)) ^ 2 ∧
      1 - (2 * (‖(euc4ToEuc2Prod z).1‖ - 1)) ^ 2 ≤ 1 :=
      ⟨by nlinarith [hu1, hu2], by nlinarith [sq_nonneg (2 * (‖(euc4ToEuc2Prod z).1‖ - 1))]⟩
    nlinarith
  have hrad_le1 : rad ≤ 1 := by
    dsimp only [rad, s]; rcases abs_le.mp hrv with ⟨hlo, hhi⟩
    have hss : 0 ≤ 1 - (2 * (‖(euc4ToEuc2Prod z).1‖ - 1)) ^ 2 := by nlinarith [hu1, hu2]
    nlinarith
  have hφM_norm : ‖rotAngle2D ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hvM_norm : ‖rad • rotAngle2D (Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z).2 0) torusBaseE0‖ = rad := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrad_pos, norm_rotAngle2D, norm_torusBaseE0, mul_one]
  have hinvM := torusThickMap_wide_inv_ext
    (show ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hru_pos, inv_mul_cancel₀ hru_pos.ne'])
    hφM_norm (by rw [hvM_norm]; linarith)
  have hM_eq : modelLinkingAnnulus4D α ρ z =
      torusThickMap (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)
        (rotAngle2D ((1 / 8 : ℝ) * s * (Real.sin α + ρ * (euc4ToEuc2Prod z).2 1)) torusAntiE0)
        (rad • rotAngle2D (Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z).2 0) torusBaseE0) := rfl
  have hθ_eq : ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1 =
      rotAngle2D ((euc4ToEuc2Prod z_B).2 0 / 8) torusAntiE0 := by
    have h1 := congrArg torusThickInvTheta hEq
    rw [extLinkingAnnulus4D, hinvA.2.1, hinvB.2.1, hM_eq, hinvM.2.1] at h1
    simpa only [↓reduceIte] using h1
  have hwB0 : |(euc4ToEuc2Prod z_B).2 0| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (euc4ToEuc2Prod z_B).2 0).trans hwB
  have hwB1 : |(euc4ToEuc2Prod z_B).2 1| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (euc4ToEuc2Prod z_B).2 1).trans hwB
  have hθ_dist : ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1 - torusAntiE0‖ ≤ 1 / 8 := by
    rw [hθ_eq, rotAngle2D_torusAntiE0]
    set tB : ℝ := (euc4ToEuc2Prod z_B).2 0 / 8
    have hsq : ‖(WithLp.toLp 2 ![-Real.cos tB, -Real.sin tB] : Euc2) - torusAntiE0‖ ^ 2 =
        2 * (1 - Real.cos tB) := by
      rw [euc2_norm_sq_expand]
      simp only [PiLp.sub_apply, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
      have hsc := Real.sin_sq_add_cos_sq tB
      calc
        (-Real.cos tB - -1) ^ 2 + (-Real.sin tB) ^ 2
          = (Real.sin tB ^ 2 + Real.cos tB ^ 2) + 1 - 2 * Real.cos tB := by ring
        _ = 2 * (1 - Real.cos tB) := by rw [hsc]; ring
    have hcos := Real.one_sub_sq_div_two_le_cos (x := tB)
    have htB_lo : -(1 / 8 : ℝ) ≤ tB := by
      have := (abs_le.mp hwB0).1; dsimp only [tB]; linarith only [this]
    have htB_hi : tB ≤ 1 / 8 := by
      have := (abs_le.mp hwB0).2; dsimp only [tB]; linarith only [this]
    have hsq_le : tB ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by nlinarith only [htB_lo, htB_hi]
    have hnn := norm_nonneg ((WithLp.toLp 2 ![-Real.cos tB, -Real.sin tB] : Euc2) - torusAntiE0)
    nlinarith only [hsq, hcos, hsq_le, hnn]
  have hv_dir : rotAngle2D (Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z).2 0) torusBaseE0 =
      rotAngle2D ((euc4ToEuc2Prod z_B).2 1 / 8) torusAntiE0 := by
    have hv_eq := congrArg torusThickInvV hEq
    rw [extLinkingAnnulus4D, hinvA.2.2.2.1, hinvB.2.2.2.1] at hv_eq
    simp only [↓reduceIte] at hv_eq
    have hrB_pos : 0 < 2 - ‖(euc4ToEuc2Prod z_B).1‖ := by linarith only [hzB.2.1]
    have hnorm_vB : ‖(2 - ‖(euc4ToEuc2Prod z_B).1‖) • rotAngle2D ((euc4ToEuc2Prod z_B).2 1 / 8) torusAntiE0‖ =
        2 - ‖(euc4ToEuc2Prod z_B).1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrB_pos, norm_rotAngle2D, norm_torusAntiE0, mul_one]
    have hrad_eq : (1 - ε) + 2 * ε * ‖torusThickInvV (modelLinkingAnnulus4D α ρ z)‖ = 2 - ‖(euc4ToEuc2Prod z_B).1‖ := by
      have := congrArg (fun x : Euc2 => ‖x‖) hv_eq
      rw [← hinvA.2.2.2.1, hinvA.2.2.2.2, hnorm_vB] at this; exact this
    have hdir_eq : ‖torusThickInvV (modelLinkingAnnulus4D α ρ z)‖⁻¹ • torusThickInvV (modelLinkingAnnulus4D α ρ z) =
        rotAngle2D ((euc4ToEuc2Prod z_B).2 1 / 8) torusAntiE0 := by
      rw [hrad_eq] at hv_eq; exact smul_right_injective Euc2 hrB_pos.ne' hv_eq
    rw [hM_eq, hinvM.2.2.2, hvM_norm, smul_smul, inv_mul_cancel₀ hrad_pos.ne', one_smul] at hdir_eq
    exact hdir_eq
  let γ : ℝ := Real.pi * s + (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z).2 0 + (euc4ToEuc2Prod z_B).2 1 / 8
  have hcos_γ : Real.cos γ = 1 := by
    have h0 := congrArg (fun x : Euc2 => x 0) hv_dir
    have h1 := congrArg (fun x : Euc2 => x 1) hv_dir
    rw [rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0] at h0 h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hγ_eq : γ = Real.pi - ((Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z).2 0) -
        (euc4ToEuc2Prod z_B).2 1 / 8) := by dsimp only [γ, s]; ring
    rw [hγ_eq, Real.cos_pi_sub, Real.cos_sub, h0, h1]
    have hsc := Real.sin_sq_add_cos_sq ((euc4ToEuc2Prod z_B).2 1 / 8)
    calc
      -(-Real.cos ((euc4ToEuc2Prod z_B).2 1 / 8) * Real.cos ((euc4ToEuc2Prod z_B).2 1 / 8) +
          -Real.sin ((euc4ToEuc2Prod z_B).2 1 / 8) * Real.sin ((euc4ToEuc2Prod z_B).2 1 / 8))
        = Real.sin ((euc4ToEuc2Prod z_B).2 1 / 8) ^ 2 + Real.cos ((euc4ToEuc2Prod z_B).2 1 / 8) ^ 2 := by ring
      _ = 1 := hsc
  have hv0 : |(euc4ToEuc2Prod z).2 0| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (euc4ToEuc2Prod z).2 0).trans hv
  have hδ_le : |(1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z).2 0 + (euc4ToEuc2Prod z_B).2 1 / 8| ≤ 1 / 6 := by
    have h1 : |(1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z).2 0| ≤ 1 / 256 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), abs_of_pos hρ0]
      nlinarith only [hρ, hρ0, hv0, abs_nonneg ((euc4ToEuc2Prod z).2 0)]
    have h2 : |(euc4ToEuc2Prod z_B).2 1 / 8| ≤ 1 / 8 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hwB1]
    exact (abs_add_le _ _).trans (by linarith only [h1, h2])
  have hγ_lt : |γ| < 2 * Real.pi := by
    have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by dsimp [s]; linarith only [hu1], by dsimp [s]; linarith only [hu2]⟩
    have hps : |Real.pi * s| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith only [hs_abs, Real.pi_pos]
    have htri : |γ| ≤ |Real.pi * s| + |(1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z).2 0 + (euc4ToEuc2Prod z_B).2 1 / 8| := by
      simpa only [γ, add_assoc] using abs_add_le (Real.pi * s)
        ((1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z).2 0 + (euc4ToEuc2Prod z_B).2 1 / 8)
    linarith only [htri, hps, hδ_le, Real.two_le_pi]
  have hγ_zero : γ = 0 := by
    by_contra hne
    have hpos : 0 < |γ| := abs_pos.mpr hne
    have hcos_abs : Real.cos |γ| = 1 := by
      rcases le_or_gt 0 γ with hge | hlt
      · rwa [abs_of_nonneg hge]
      · rw [abs_of_neg hlt, Real.cos_neg]; exact hcos_γ
    by_cases hle : |γ| ≤ Real.pi
    · have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hle⟩ hpos
      rw [Real.cos_zero, hcos_abs] at hlt; exact lt_irrefl 1 hlt
    · push Not at hle
      have hpos2 : 0 < 2 * Real.pi - |γ| := by linarith only [hγ_lt]
      have hle2 : 2 * Real.pi - |γ| ≤ Real.pi := by linarith only [hle]
      have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos2.le, hle2⟩ hpos2
      rw [Real.cos_zero, Real.cos_two_pi_sub, hcos_abs] at hlt; exact lt_irrefl 1 hlt
  have hs_small : |s| ≤ 1 / 12 := by
    have heq : Real.pi * s = -((1 / 8 : ℝ) * ρ * (euc4ToEuc2Prod z).2 0 + (euc4ToEuc2Prod z_B).2 1 / 8) := by
      dsimp only [γ] at hγ_zero; linarith only [hγ_zero]
    have habs : Real.pi * |s| ≤ 1 / 6 := by
      rw [← abs_of_pos Real.pi_pos, ← abs_mul, heq, abs_neg]; exact hδ_le
    nlinarith only [habs, Real.two_le_pi, abs_nonneg s]
  have hu_dist : ‖(euc4ToEuc2Prod z).1 - ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1‖ ≤ 1 / 24 := by
    have hsub : (euc4ToEuc2Prod z).1 - ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1 =
        ((‖(euc4ToEuc2Prod z).1‖ - 1) * ‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1 := by
      rw [sub_mul, one_mul, mul_inv_cancel₀ hru_pos.ne', sub_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hru_pos,
      mul_assoc, inv_mul_cancel₀ hru_pos.ne', mul_one]
    rcases abs_le.mp hs_small with ⟨hlo, hhi⟩
    exact abs_le.mpr ⟨by dsimp [s] at hlo; linarith only [hlo], by dsimp [s] at hhi; linarith only [hhi]⟩
  have htri : ‖(euc4ToEuc2Prod z).1 - torusAntiE0‖ ≤
      ‖(euc4ToEuc2Prod z).1 - ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1‖ +
      ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1 - torusAntiE0‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le
      ((euc4ToEuc2Prod z).1 - ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1)
      (‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1 - torusAntiE0)
  linarith only [htri, hu_dist, hθ_dist, hmerid]

lemma extTM_collar_mem_thickening
    {Λ_A r_W0 : ℝ} (hΛA0 : 0 < Λ_A) (hΛA2 : Λ_A ≤ 1 / 2) (_hrW0 : 0 < r_W0)
    (q : StandardHandle) (hq_lo : 1 / 2 ≤ ‖(q.1 : Euc2)‖) (hq_bd : Λ_A * (1 - ‖(q.1 : Euc2)‖) < r_W0) :
    extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 q)) ∈
      Metric.thickening r_W0 modelPuncturedTorus4D := by
  have hq_pos : 0 < ‖(q.1 : Euc2)‖ := by linarith
  let u_dir : Euc2 := ‖(q.1 : Euc2)‖⁻¹ • q.1.1
  have hud1 : ‖u_dir‖ = 1 := by
    dsimp [u_dir]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hq_pos, inv_mul_cancel₀ hq_pos.ne']
  let r_att : attachingRegion := ⟨(⟨u_dir, mem_closedBall_zero_iff.mpr hud1.le⟩, q.2), mem_sphere_zero_iff_norm.mpr hud1⟩
  let lam_A : ℝ := 1 + Λ_A * (1 - ‖(q.1 : Euc2)‖)
  have h1m_pos : 0 < 1 - Λ_A * (1 - ‖(q.1 : Euc2)‖) := by nlinarith [mem_closedBall_zero_iff.mp q.1.2]
  have hwA_eq : extBasisModel4D false (collarLinMap Λ_A (handleToEuc4 q)) =
      torusThickMap u_dir (rotAngle2D ((q.2 : Euc2) 0 / 8) torusAntiE0)
        (lam_A • rotAngle2D ((q.2 : Euc2) 1 / 8) torusBaseE0) := by
    have hcl : collarLinMap Λ_A (handleToEuc4 q) = euc2ProdToEuc4 ((1 - Λ_A * (1 - ‖(q.1 : Euc2)‖)) • u_dir, q.2.1) := by
      unfold collarLinMap handleToEuc4; dsimp only [u_dir]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
    have hnu : ‖(1 - Λ_A * (1 - ‖(q.1 : Euc2)‖)) • u_dir‖ = 1 - Λ_A * (1 - ‖(q.1 : Euc2)‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1m_pos, hud1, mul_one]
    rw [hcl]; unfold extBasisModel4D; dsimp only [lam_A]
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hnu, Bool.false_eq_true, ↓reduceIte]
    rw [smul_smul, inv_mul_cancel₀ h1m_pos.ne', one_smul]; congr 1; congr 1; ring
  have htb_mem : torusBasisAMap r_att ∈ modelPuncturedTorus4D := by
    have hseam : extBasisModel4D false (handleToEuc4 r_att.1) = torusBasisAMap r_att := by
      simpa only [Bool.false_eq_true, ↓reduceIte] using extBasisModel4D_seam false r_att
    rw [← hseam]
    exact extBasisModel4D_mem_torus false (by simp [handleToEuc4, mem_sphere_zero_iff_norm.mp r_att.2])
      (by simp [handleToEuc4, mem_sphere_zero_iff_norm.mp r_att.2]; norm_num)
      (by simp [handleToEuc4, mem_closedBall_zero_iff.mp r_att.1.2.2])
  refine Metric.mem_thickening_iff.mpr ⟨torusBasisAMap r_att, htb_mem, ?_⟩
  rw [hwA_eq]; unfold torusBasisAMap; dsimp only [r_att]; rw [dist_eq_norm]
  let vdir : Euc2 := rotAngle2D ((q.2 : Euc2) 1 / 8) torusBaseE0
  have hvdir1 : ‖vdir‖ = 1 := by dsimp [vdir]; rw [norm_rotAngle2D, norm_torusBaseE0]
  have hsub : torusThickMap u_dir (rotAngle2D ((q.2 : Euc2) 0 / 8) torusAntiE0) (lam_A • vdir) -
      torusThickMap u_dir (rotAngle2D ((q.2 : Euc2) 0 / 8) torusAntiE0) vdir =
      euc2ProdToEuc4 (((1 / 4 : ℝ) * (lam_A - 1) * vdir 0) • u_dir,
        ((1 / 4 : ℝ) * (lam_A - 1) * vdir 1) • rotAngle2D ((q.2 : Euc2) 0 / 8) torusAntiE0) := by
    unfold torusThickMap
    have hsp : ∀ a₁ a₂ b₁ b₂ : Euc2, euc2ProdToEuc4 (a₁, b₁) - euc2ProdToEuc4 (a₂, b₂) =
        euc2ProdToEuc4 (a₁ - a₂, b₁ - b₂) := fun _ _ _ _ => by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [hsp]; congr 1; refine Prod.ext ?_ ?_ <;>
      (dsimp only; rw [← sub_smul]; congr 1; simp only [PiLp.smul_apply, smul_eq_mul]; ring)
  rw [show (1 / 8 : ℝ) * (q.2 : Euc2) 0 = (q.2 : Euc2) 0 / 8 by ring,
    show (1 / 8 : ℝ) * (q.2 : Euc2) 1 = (q.2 : Euc2) 1 / 8 by ring, hsub]
  have hsq : ‖euc2ProdToEuc4 (((1 / 4 : ℝ) * (lam_A - 1) * vdir 0) • u_dir,
      ((1 / 4 : ℝ) * (lam_A - 1) * vdir 1) • rotAngle2D ((q.2 : Euc2) 0 / 8) torusAntiE0)‖ ^ 2 =
      ((1 / 4 : ℝ) * (lam_A - 1)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [euc2ProdToEuc4, mkEuc4_apply_0, mkEuc4_apply_1, mkEuc4_apply_2, mkEuc4_apply_3,
      PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have hu_sq : u_dir 0 ^ 2 + u_dir 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hud1]; norm_num
    have hφ_sq : (rotAngle2D ((q.2 : Euc2) 0 / 8) torusAntiE0) 0 ^ 2 +
        (rotAngle2D ((q.2 : Euc2) 0 / 8) torusAntiE0) 1 ^ 2 = 1 := by
      rw [← euc2_norm_sq_expand, norm_rotAngle2D, norm_torusAntiE0]; norm_num
    have hv_sq : vdir 0 ^ 2 + vdir 1 ^ 2 = 1 := by rw [← euc2_norm_sq_expand, hvdir1]; norm_num
    calc _ = ((1 / 4 : ℝ) * (lam_A - 1)) ^ 2 *
            (vdir 0 ^ 2 * (u_dir 0 ^ 2 + u_dir 1 ^ 2) +
             vdir 1 ^ 2 * ((rotAngle2D ((q.2 : Euc2) 0 / 8) torusAntiE0) 0 ^ 2 +
               (rotAngle2D ((q.2 : Euc2) 0 / 8) torusAntiE0) 1 ^ 2)) := by ring
      _ = ((1 / 4 : ℝ) * (lam_A - 1)) ^ 2 := by rw [hu_sq, hφ_sq]; nlinarith only [hv_sq]
  have hlam_diff : 0 ≤ lam_A - 1 ∧ lam_A - 1 < r_W0 :=
    ⟨by dsimp [lam_A]; nlinarith only [hΛA0, mem_closedBall_zero_iff.mp q.1.2], by dsimp [lam_A]; linarith⟩
  nlinarith only [hsq, hlam_diff.1, hlam_diff.2, _hrW0,
    norm_nonneg (euc2ProdToEuc4 (((1 / 4 : ℝ) * (lam_A - 1) * vdir 0) • u_dir,
      ((1 / 4 : ℝ) * (lam_A - 1) * vdir 1) • rotAngle2D ((q.2 : Euc2) 0 / 8) torusAntiE0))]

end ExtLinkingAnnulus

end Poincare4DModern.Core
