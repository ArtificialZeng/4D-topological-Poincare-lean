import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18TorusBend4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Chapters 17–18 — Smooth Asymmetric Contraction (`BKKPR17_18AsymContract4D`)

Implements genuine 4D smooth asymmetric contraction of positive-genus `SmoothModelSurfaceStage4D`,
`SmoothModelGrope4D`, and `SmoothModelAsymGrope4D` along their `A`-caps (or `B`-caps via
`SmoothModelSurfaceStage4D.swapBasis`), preserving the outer base collar `{1/2 ≤ ‖u‖ ≤ 1} × D²`
identically!

## Construction
1. **`torusPolar4D_diffeo_data_wide`**: Extends `torusPolar4D_diffeo_data` to `{1/4 < ‖z‖ < 7/4, ‖v‖ < 3/2}`
   so open neighborhoods of BOTH pair-of-pants holes `‖z‖ = 1/2` and `‖z‖ = 3/2` are covered.
2. **`torusBendCap4D`**: Glues `S.torusMap j ∘ torusBendNeck4D sgn` (`sgn ∈ {+1, -1}`) smoothly onto
   the `w₀`-shifted parallel sub-cap of `C_A j` along `basisA j` via `glueSmooth4DAlongSeam`,
   producing a `SmoothCap4D` whose open interior lies in `{(torusThickInvPhi w) 0 < 7/8} ∪ C_A.openInt`.
3. **`torusPantsBase4D`**: Glues `F_col` (from `exists_torus_seam_collar_4d S j` on `5/9 ≤ ‖u‖ ≤ 1`)
   and `torusPolar4D (-(mobiusPants2D (conjEps2D ε u)), v)` (on `‖u‖ ≤ 5/9` outside `pantsHoleNeg`
   and `pantsHolePos32`) via the pure-polynomial radial diffeomorphism `u ↦ ((9/5)^7 * ‖u‖^6) • u`
   and `glueSmooth4DAlongSeamWithInner` inside `modelPuncturedTorus4D`, with `(torusThickInvPhi) 0 ≥ 7/8`
   everywhere!
4. **`contractPuncturedTorusA`**: Glues the two `DiscAuto2D`-reparametrized `torusBendCap4D`s into
   `torusPantsBase4D` via `glueCapsIntoPuncturedBase4D` (`m = 2`).
5. **`asymmetricContractSurfaceStageA` / `asymmetricContractSurfaceStageB`**: Glues all `g`
   handle contractions into `S.baseMap` via `glueCapsIntoPuncturedBase4D` (`m = g`), preserving
   `S.baseMap` identically on `{1/2 ≤ ‖u‖ ≤ 1} × D²`.
6. **`asymmetricContractGrope` / `asymmetricContractAsymGropeA` / `asymmetricContractAsymGropeB`**:
   Inductive smooth asymmetric contraction for arbitrary-height `SmoothModelGrope4D` and
   `SmoothModelAsymGrope4D`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer Poincare4DModern.Decomposition
open scoped Topology unitInterval Manifold ContDiff BigOperators

/-! ## Part 1 — Wide `torusPolar4D` Diffeo Data & Radial Reparametrizations -/

section WidePolarAndRadialHelpers

/-- Wide `torusPolar4D` smoothness, left-inverse, and bijective `fderiv` on `{1/4 < ‖z‖ < 7/4, ‖v‖ < 3/2}`. -/
lemma torusPolar4D_diffeo_data_wide :
    let U_pol : Set Euc4 := {z : Euc4 | 1 / 4 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 7 / 4 ∧
      ‖(euc4ToEuc2Prod z).2‖ < 3 / 2}
    let torusPolarInv4D : Euc4 → Euc4 := fun w =>
      euc2ProdToEuc4 ((1 + chordInv (torusThickInvPhi w)) • torusThickInvTheta w, torusThickInvV w)
    IsOpen U_pol ∧
    ContDiffOn ℝ ∞ torusPolar4D U_pol ∧
    (∀ z ∈ U_pol, torusPolarInv4D (torusPolar4D z) = z) ∧
    (∀ z ∈ U_pol, Function.Bijective (fderiv ℝ torusPolar4D z)) := by
  intro U_pol torusPolarInv4D
  have hUpol_open : IsOpen U_pol :=
    (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
      ((isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
        (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
  have hUpol_cd : ContDiffOn ℝ ∞ torusPolar4D U_pol := by
    intro z hz
    have hnz : (euc4ToEuc2Prod z).1 ≠ 0 := norm_ne_zero_iff.mp (by linarith [hz.1])
    have hnorm : ContDiffAt ℝ ∞ (fun w : Euc4 => ‖(euc4ToEuc2Prod w).1‖) z :=
      (contDiffAt_norm (𝕜 := ℝ) hnz).comp z euc4FstCLM.contDiff.contDiffAt
    have hθ : ContDiffAt ℝ ∞ (fun w : Euc4 => (‖(euc4ToEuc2Prod w).1‖⁻¹) • (euc4ToEuc2Prod w).1) z :=
      (hnorm.inv (by linarith [hz.1])).smul euc4FstCLM.contDiff.contDiffAt
    have hφ : ContDiffAt ℝ ∞ (fun w : Euc4 => chordS1 (‖(euc4ToEuc2Prod w).1‖ - 1)) z :=
      (contDiffOn_chordS1.contDiffAt (isOpen_Ioo.mem_nhds
        ⟨by linarith [hz.1], by linarith [hz.2.1]⟩)).comp z
        (hnorm.sub contDiffAt_const)
    have hv0 : ContDiffAt ℝ ∞ (fun w : Euc4 => (euc4ToEuc2Prod w).2 0) z :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffAt
    have hv1 : ContDiffAt ℝ ∞ (fun w : Euc4 => (euc4ToEuc2Prod w).2 1) z :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffAt
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
      (((contDiffAt_const.add (contDiffAt_const.mul hv0)).smul hθ).prodMk
        ((contDiffAt_const.add (contDiffAt_const.mul hv1)).smul hφ))).contDiffWithinAt
  have hpol_inv_parts : ∀ z ∈ U_pol,
      torusThickInvTheta (torusPolar4D z) = (‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1 ∧
      torusThickInvPhi (torusPolar4D z) = chordS1 (‖(euc4ToEuc2Prod z).1‖ - 1) ∧
      torusThickInvV (torusPolar4D z) = (euc4ToEuc2Prod z).2 := fun z hz => by
    have hr0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    have hθ1 : ‖(‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0, inv_mul_cancel₀ hr0.ne']
    have hs_le : |‖(euc4ToEuc2Prod z).1‖ - 1| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hz.1, hz.2.1]
    have hφ1 : ‖chordS1 (‖(euc4ToEuc2Prod z).1‖ - 1)‖ = 1 := norm_chordS1 hs_le
    have hv0 : |(euc4ToEuc2Prod z).2 0| < 3 / 2 :=
      lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 0) hz.2.2
    have hv1 : |(euc4ToEuc2Prod z).2 1| < 3 / 2 :=
      lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 1) hz.2.2
    have hc0 : 0 < 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 0 := by linarith [(abs_lt.mp hv0).1]
    have hc1 : 0 < 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 1 := by linarith [(abs_lt.mp hv1).1]
    have hn1 : ‖(euc4ToEuc2Prod (torusPolar4D z)).1‖ = 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 0 := by
      unfold torusPolar4D torusThickMap
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hθ1, mul_one, abs_of_pos hc0]
    have hn2 : ‖(euc4ToEuc2Prod (torusPolar4D z)).2‖ = 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 1 := by
      unfold torusPolar4D torusThickMap
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hφ1, mul_one, abs_of_pos hc1]
    refine ⟨?_, ?_, ?_⟩
    · unfold torusThickInvTheta; rw [hn1]; unfold torusPolar4D torusThickMap
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
    · unfold torusThickInvPhi; rw [hn2]; unfold torusPolar4D torusThickMap
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ hc1.ne', one_smul]
    · ext i; unfold torusThickInvV; rw [hn1, hn2]; fin_cases i <;> simp
  have hpol_leftInv : ∀ z ∈ U_pol, torusPolarInv4D (torusPolar4D z) = z := fun z hz => by
    have hr0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    have hs_lt : |‖(euc4ToEuc2Prod z).1‖ - 1| < 2 := by rw [abs_lt]; constructor <;> linarith [hz.1, hz.2.1]
    obtain ⟨ht, hp, hv⟩ := hpol_inv_parts z hz
    dsimp only [torusPolarInv4D]
    rw [ht, hp, hv, chordInv_chordS1 hs_lt, add_sub_cancel, smul_smul,
      mul_inv_cancel₀ hr0.ne', one_smul, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hpol_bij : ∀ z ∈ U_pol, Function.Bijective (fderiv ℝ torusPolar4D z) := fun z hz => by
    obtain ⟨_, hp, _⟩ := hpol_inv_parts z hz
    have hdom : torusPolar4D z ∈ torusThickOpenDom := by
      have hr0 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
      have hθ1 : ‖(‖(euc4ToEuc2Prod z).1‖⁻¹) • (euc4ToEuc2Prod z).1‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0, inv_mul_cancel₀ hr0.ne']
      have hφ1 : ‖chordS1 (‖(euc4ToEuc2Prod z).1‖ - 1)‖ = 1 :=
        norm_chordS1 (by rw [abs_le]; constructor <;> linarith [hz.1, hz.2.1])
      have hv0 : |(euc4ToEuc2Prod z).2 0| < 3 / 2 :=
        lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 0) hz.2.2
      have hv1 : |(euc4ToEuc2Prod z).2 1| < 3 / 2 :=
        lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 1) hz.2.2
      unfold torusPolar4D torusThickMap torusThickOpenDom
      simp only [mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, hθ1, hφ1, mul_one]
      have h1 := abs_lt.mp hv0; have h2 := abs_lt.mp hv1
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hphi_gt : -1 < torusThickInvPhi (torusPolar4D z) 0 := by
      rw [hp]; simp only [chordS1, Matrix.cons_val_zero]
      have hsq : (‖(euc4ToEuc2Prod z).1‖ - 1) ^ 2 < 1 := by nlinarith [hz.1, hz.2.1]
      linarith
    have hinv_cd_at : ContDiffAt ℝ ∞ torusPolarInv4D (torusPolar4D z) := by
      have ht : ContDiffAt ℝ ∞ torusThickInvTheta (torusPolar4D z) :=
        (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hdom)
      have hp' : ContDiffAt ℝ ∞ torusThickInvPhi (torusPolar4D z) :=
        ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
          (isOpen_torusThickOpenDom.mem_nhds hdom)
      have hv : ContDiffAt ℝ ∞ torusThickInvV (torusPolar4D z) :=
        ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt
          (isOpen_torusThickOpenDom.mem_nhds hdom)
      have hci : ContDiffAt ℝ ∞ chordInv (torusThickInvPhi (torusPolar4D z)) :=
        contDiffOn_chordInv.contDiffAt
          ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).mem_nhds hphi_gt)
      exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp _
        (((contDiffAt_const.add (hci.comp _ hp')).smul ht).prodMk hv)
    have hcomp_ev : (torusPolarInv4D ∘ torusPolar4D) =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem (hUpol_open.mem_nhds hz) fun w hw => hpol_leftInv w hw
    have hfd : (fderiv ℝ torusPolarInv4D (torusPolar4D z)).comp (fderiv ℝ torusPolar4D z) =
        ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hinv_cd_at.differentiableAt (by simp))
        ((hUpol_cd.contDiffAt (hUpol_open.mem_nhds hz)).differentiableAt (by simp)), hcomp_ev.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ torusPolar4D z) := fun a b hab => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  exact ⟨hUpol_open, hUpol_cd, hpol_leftInv, hpol_bij⟩

/-- Radial shift map `radShiftHalf4D (u, v) = ((1 - 1/(2‖u‖)) • u, v)` mapping `{1 ≤ ‖u‖ ≤ 3/2}`
smoothly and bijectively onto `{1/2 ≤ ‖w‖ ≤ 1}` with explicit `C^∞` inverse `radShiftHalfInv4D`. -/
def radShiftHalf4D (z : Euc4) : Euc4 :=
  let p := euc4ToEuc2Prod z
  euc2ProdToEuc4 ((1 - (2 * ‖p.1‖)⁻¹) • p.1, p.2)

def radShiftHalfInv4D (w : Euc4) : Euc4 :=
  let p := euc4ToEuc2Prod w
  euc2ProdToEuc4 ((1 + (2 * ‖p.1‖)⁻¹) • p.1, p.2)

lemma radShiftHalf4D_norm {z : Euc4} (hz : 1 / 2 < ‖(euc4ToEuc2Prod z).1‖) :
    ‖(euc4ToEuc2Prod (radShiftHalf4D z)).1‖ = ‖(euc4ToEuc2Prod z).1‖ - 1 / 2 := by
  unfold radShiftHalf4D; dsimp only; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs]
  have hpos : 0 < 1 - (2 * ‖(euc4ToEuc2Prod z).1‖)⁻¹ := by
    have : (2 * ‖(euc4ToEuc2Prod z).1‖)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  rw [abs_of_pos hpos]; field_simp [(by linarith : ‖(euc4ToEuc2Prod z).1‖ ≠ 0)]

lemma radShiftHalf4D_leftInv {z : Euc4} (hz : 1 / 2 < ‖(euc4ToEuc2Prod z).1‖) :
    radShiftHalfInv4D (radShiftHalf4D z) = z := by
  have hr : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
  have hn := radShiftHalf4D_norm hz
  have hpos : 0 < ‖(euc4ToEuc2Prod z).1‖ - 1 / 2 := by linarith
  unfold radShiftHalfInv4D; dsimp only
  rw [hn]
  unfold radShiftHalf4D; dsimp only; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
  have hfac : (1 + (2 * (‖(euc4ToEuc2Prod z).1‖ - 1 / 2))⁻¹) * (1 - (2 * ‖(euc4ToEuc2Prod z).1‖)⁻¹) = 1 := by
    have h2pos : 2 * ‖(euc4ToEuc2Prod z).1‖ - 1 ≠ 0 := by linarith
    have h2r : 2 * (‖(euc4ToEuc2Prod z).1‖ - 1 / 2) = 2 * ‖(euc4ToEuc2Prod z).1‖ - 1 := by ring
    rw [h2r]; field_simp [hr.ne', h2pos]; ring
  rw [hfac, one_smul, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]

lemma contDiffOn_radShiftHalf4D :
    ContDiffOn ℝ ∞ radShiftHalf4D {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖} := fun z hz => by
  have hnz : (euc4ToEuc2Prod z).1 ≠ 0 := norm_ne_zero_iff.mp (by linarith [show 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ from hz])
  have hnorm : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖(euc4ToEuc2Prod x).1‖) z :=
    (contDiffAt_norm (𝕜 := ℝ) hnz).comp z euc4FstCLM.contDiff.contDiffAt
  have hsc : ContDiffAt ℝ ∞ (fun x : Euc4 => 1 - (2 * ‖(euc4ToEuc2Prod x).1‖)⁻¹) z :=
    contDiffAt_const.sub ((contDiffAt_const.mul hnorm).inv (by linarith [show 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ from hz]))
  exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
    ((hsc.smul euc4FstCLM.contDiff.contDiffAt).prodMk euc4SndCLM.contDiff.contDiffAt)).contDiffWithinAt

lemma contDiffOn_radShiftHalfInv4D :
    ContDiffOn ℝ ∞ radShiftHalfInv4D {w : Euc4 | 0 < ‖(euc4ToEuc2Prod w).1‖} := fun w hw => by
  have hnz : (euc4ToEuc2Prod w).1 ≠ 0 := norm_ne_zero_iff.mp (by linarith [show 0 < ‖(euc4ToEuc2Prod w).1‖ from hw])
  have hnorm : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖(euc4ToEuc2Prod x).1‖) w :=
    (contDiffAt_norm (𝕜 := ℝ) hnz).comp w euc4FstCLM.contDiff.contDiffAt
  have hsc : ContDiffAt ℝ ∞ (fun x : Euc4 => 1 + (2 * ‖(euc4ToEuc2Prod x).1‖)⁻¹) w :=
    contDiffAt_const.add ((contDiffAt_const.mul hnorm).inv (by linarith [show 0 < ‖(euc4ToEuc2Prod w).1‖ from hw]))
  exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp w
    ((hsc.smul euc4FstCLM.contDiff.contDiffAt).prodMk euc4SndCLM.contDiff.contDiffAt)).contDiffWithinAt

lemma radShiftHalf4D_bijective_fderiv {z : Euc4} (hz : 1 / 2 < ‖(euc4ToEuc2Prod z).1‖) :
    Function.Bijective (fderiv ℝ radShiftHalf4D z) := by
  have hopen1 : IsOpen {x : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod x).1‖} :=
    isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
  have hopen2 : IsOpen {x : Euc4 | 0 < ‖(euc4ToEuc2Prod x).1‖} :=
    isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
  have h1 : DifferentiableAt ℝ radShiftHalf4D z :=
    (contDiffOn_radShiftHalf4D.contDiffAt (hopen1.mem_nhds hz)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ radShiftHalfInv4D (radShiftHalf4D z) :=
    (contDiffOn_radShiftHalfInv4D.contDiffAt (hopen2.mem_nhds
      (show 0 < ‖(euc4ToEuc2Prod (radShiftHalf4D z)).1‖ by rw [radShiftHalf4D_norm hz]; linarith))).differentiableAt (by simp)
  have hev : (radShiftHalfInv4D ∘ radShiftHalf4D) =ᶠ[𝓝 z] id :=
    Filter.eventually_of_mem (hopen1.mem_nhds hz) fun x hx => radShiftHalf4D_leftInv hx
  have hfd : (fderiv ℝ radShiftHalfInv4D (radShiftHalf4D z)).comp (fderiv ℝ radShiftHalf4D z) =
      ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z h2 h1, hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ radShiftHalf4D z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hfd
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [← ha, hab, hb]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Polynomial radial power-7 map `pow7U4D (u, v) = (((9/5)^7 * ‖u‖^6) • u, v)` mapping
`‖u‖ = 5/9 ↦ 1`, `‖u‖ = 1/2 ↦ (9/10)^7 < 1/2`, and `‖u‖ = (5/9)*(3/2)^(1/7) < 3/5 ↦ 3/2`,
with smooth inverse `pow7UInv4D` on `{‖w‖ > 0}`! -/
def pow7U4D (z : Euc4) : Euc4 :=
  let p := euc4ToEuc2Prod z
  euc2ProdToEuc4 ((((9 / 5 : ℝ) ^ 7) * (p.1 0 ^ 2 + p.1 1 ^ 2) ^ 3) • p.1, p.2)

def pow7UInv4D (w : Euc4) : Euc4 :=
  let p := euc4ToEuc2Prod w
  euc2ProdToEuc4 ((((5 / 9 : ℝ) * (‖p.1‖ ^ (1 / 7 : ℝ)) * ‖p.1‖⁻¹) • p.1), p.2)

lemma pow7U4D_norm (z : Euc4) :
    ‖(euc4ToEuc2Prod (pow7U4D z)).1‖ = ((9 / 5 : ℝ) * ‖(euc4ToEuc2Prod z).1‖) ^ 7 := by
  unfold pow7U4D; dsimp only
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, ← euc2_norm_sq_expand]
  rw [abs_of_nonneg (by positivity)]
  ring

lemma pow7UInv4D_norm {w : Euc4} (hw : 0 < ‖(euc4ToEuc2Prod w).1‖) :
    ‖(euc4ToEuc2Prod (pow7UInv4D w)).1‖ = (5 / 9 : ℝ) * ‖(euc4ToEuc2Prod w).1‖ ^ (1 / 7 : ℝ) := by
  unfold pow7UInv4D; dsimp only
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  field_simp [hw.ne']

lemma pow7U4D_leftInv {z : Euc4} (hz : 0 < ‖(euc4ToEuc2Prod z).1‖) :
    pow7UInv4D (pow7U4D z) = z := by
  have hn := pow7U4D_norm z
  have hrpos : 0 < (9 / 5 : ℝ) * ‖(euc4ToEuc2Prod z).1‖ := by positivity
  have hrpow : (((9 / 5 : ℝ) * ‖(euc4ToEuc2Prod z).1‖) ^ (7 : ℕ)) ^ (1 / 7 : ℝ) =
      (9 / 5 : ℝ) * ‖(euc4ToEuc2Prod z).1‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]; norm_num
  unfold pow7UInv4D; dsimp only
  rw [hn, hrpow]
  unfold pow7U4D; dsimp only
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, ← euc2_norm_sq_expand]
  have hfac : (5 / 9 : ℝ) * ((9 / 5 : ℝ) * ‖(euc4ToEuc2Prod z).1‖) *
      (((9 / 5 : ℝ) * ‖(euc4ToEuc2Prod z).1‖) ^ 7)⁻¹ *
      ((9 / 5 : ℝ) ^ 7 * (‖(euc4ToEuc2Prod z).1‖ ^ 2) ^ 3) = 1 := by
    field_simp [hz.ne']
  rw [hfac, one_smul, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]

lemma pow7U4D_rightInv {w : Euc4} (hw : 0 < ‖(euc4ToEuc2Prod w).1‖) :
    pow7U4D (pow7UInv4D w) = w := by
  have hn := pow7UInv4D_norm hw
  have hpow7 : (‖(euc4ToEuc2Prod w).1‖ ^ (1 / 7 : ℝ)) ^ (7 : ℕ) = ‖(euc4ToEuc2Prod w).1‖ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hw.le]; norm_num
  unfold pow7U4D
  have hsq : ((euc4ToEuc2Prod (pow7UInv4D w)).1 0 ^ 2 + (euc4ToEuc2Prod (pow7UInv4D w)).1 1 ^ 2) ^ 3 =
      ((5 / 9 : ℝ) * ‖(euc4ToEuc2Prod w).1‖ ^ (1 / 7 : ℝ)) ^ 6 := by
    rw [← euc2_norm_sq_expand, hn]; ring
  dsimp only
  rw [hsq]
  unfold pow7UInv4D; dsimp only
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
  have hfac : (9 / 5 : ℝ) ^ 7 * ((5 / 9 : ℝ) * ‖(euc4ToEuc2Prod w).1‖ ^ (1 / 7 : ℝ)) ^ 6 *
      ((5 / 9 : ℝ) * ‖(euc4ToEuc2Prod w).1‖ ^ (1 / 7 : ℝ) * ‖(euc4ToEuc2Prod w).1‖⁻¹) = 1 := by
    have h7 : ((‖(euc4ToEuc2Prod w).1‖ ^ (1 / 7 : ℝ)) ^ 6) * (‖(euc4ToEuc2Prod w).1‖ ^ (1 / 7 : ℝ)) =
        ‖(euc4ToEuc2Prod w).1‖ := by rw [← pow_succ, hpow7]
    calc (9 / 5 : ℝ) ^ 7 * ((5 / 9 : ℝ) * ‖(euc4ToEuc2Prod w).1‖ ^ (1 / 7 : ℝ)) ^ 6 *
          ((5 / 9 : ℝ) * ‖(euc4ToEuc2Prod w).1‖ ^ (1 / 7 : ℝ) * ‖(euc4ToEuc2Prod w).1‖⁻¹)
        = ((9 / 5 : ℝ) ^ 7 * (5 / 9 : ℝ) ^ 7) *
          (((‖(euc4ToEuc2Prod w).1‖ ^ (1 / 7 : ℝ)) ^ 6 * ‖(euc4ToEuc2Prod w).1‖ ^ (1 / 7 : ℝ)) *
            ‖(euc4ToEuc2Prod w).1‖⁻¹) := by ring
      _ = 1 * (‖(euc4ToEuc2Prod w).1‖ * ‖(euc4ToEuc2Prod w).1‖⁻¹) := by rw [h7]; norm_num
      _ = 1 := by rw [one_mul, mul_inv_cancel₀ hw.ne']
  rw [hfac, one_smul, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]

lemma contDiff_pow7U4D : ContDiff ℝ ∞ pow7U4D := by
  unfold pow7U4D
  have hp0 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4FstCLM.contDiff
  have hp1 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4FstCLM.contDiff
  exact euc2ProdToEuc4CLM.contDiff.comp
    (((contDiff_const.mul (((hp0.pow 2).add (hp1.pow 2)).pow 3)).smul euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)

lemma contDiffOn_pow7UInv4D :
    ContDiffOn ℝ ∞ pow7UInv4D {w : Euc4 | 0 < ‖(euc4ToEuc2Prod w).1‖} := fun w hw => by
  have hpos : 0 < ‖(euc4ToEuc2Prod w).1‖ := hw
  have hnorm : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖(euc4ToEuc2Prod x).1‖) w :=
    (contDiffAt_norm (𝕜 := ℝ) (norm_ne_zero_iff.mp hpos.ne')).comp w euc4FstCLM.contDiff.contDiffAt
  have hrp : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖(euc4ToEuc2Prod x).1‖ ^ (1 / 7 : ℝ)) w :=
    contDiffAt_infty.mpr fun n =>
      (Real.contDiffAt_rpow_const (n := n) (p := (1 / 7 : ℝ)) (Or.inl hpos.ne')).comp w
        (hnorm.of_le (WithTop.coe_le_coe.mpr le_top))
  have hsc : ContDiffAt ℝ ∞ (fun x : Euc4 => (5 / 9 : ℝ) * (‖(euc4ToEuc2Prod x).1‖ ^ (1 / 7 : ℝ)) * ‖(euc4ToEuc2Prod x).1‖⁻¹) w :=
    (contDiffAt_const.mul hrp).mul (hnorm.inv hpos.ne')
  exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp w
    ((hsc.smul euc4FstCLM.contDiff.contDiffAt).prodMk euc4SndCLM.contDiff.contDiffAt)).contDiffWithinAt

lemma pow7U4D_bijective_fderiv {z : Euc4} (hz : 0 < ‖(euc4ToEuc2Prod z).1‖) :
    Function.Bijective (fderiv ℝ pow7U4D z) := by
  have hopen : IsOpen {x : Euc4 | 0 < ‖(euc4ToEuc2Prod x).1‖} :=
    isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
  have h1 : DifferentiableAt ℝ pow7U4D z := (contDiff_pow7U4D.differentiable (by simp)) z
  have h2 : DifferentiableAt ℝ pow7UInv4D (pow7U4D z) :=
    (contDiffOn_pow7UInv4D.contDiffAt (hopen.mem_nhds
      (show 0 < ‖(euc4ToEuc2Prod (pow7U4D z)).1‖ by rw [pow7U4D_norm]; positivity))).differentiableAt (by simp)
  have hev : (pow7UInv4D ∘ pow7U4D) =ᶠ[𝓝 z] id :=
    Filter.eventually_of_mem (hopen.mem_nhds hz) fun x hx => pow7U4D_leftInv hx
  have hfd : (fderiv ℝ pow7UInv4D (pow7U4D z)).comp (fderiv ℝ pow7U4D z) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z h2 h1, hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ pow7U4D z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hfd
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [← ha, hab, hb]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma pow7UInv4D_bijective_fderiv {w : Euc4} (hw : 0 < ‖(euc4ToEuc2Prod w).1‖) :
    Function.Bijective (fderiv ℝ pow7UInv4D w) := by
  have hopen : IsOpen {x : Euc4 | 0 < ‖(euc4ToEuc2Prod x).1‖} :=
    isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
  have h1 : DifferentiableAt ℝ pow7UInv4D w :=
    (contDiffOn_pow7UInv4D.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ pow7U4D (pow7UInv4D w) :=
    (contDiff_pow7U4D.differentiable (by simp)) _
  have hev : (pow7U4D ∘ pow7UInv4D) =ᶠ[𝓝 w] id :=
    Filter.eventually_of_mem (hopen.mem_nhds hw) fun x hx => pow7U4D_rightInv hx
  have hfd : (fderiv ℝ pow7U4D (pow7UInv4D w)).comp (fderiv ℝ pow7UInv4D w) = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp w h2 h1, hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ pow7UInv4D w) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hfd
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [← ha, hab, hb]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

end WidePolarAndRadialHelpers

/-! ## Part 2 — Smoothly Bent `basisA` Cap (`torusBendCap4D`) & Torus Pair-of-Pants Base (`torusPantsBase4D`) -/

section TorusBendCapAndPantsBase

/-- Any point `w ∈ modelPuncturedTorus4D` strictly away from `torusPuncturedBdry4D`
(`1/16 < ‖θ - e₀‖² + ‖φ - e₀‖²`) maps under `S.torusMap j` outside `S.baseMap '' puncturedDiscBase`. -/
lemma torusMap_not_mem_base_of_punct_gt
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    {w : Euc4} (hw_tor : w ∈ modelPuncturedTorus4D)
    (hw_gt : 1 / 16 < ‖torusThickInvTheta w - torusBaseE0‖ ^ 2 +
      ‖torusThickInvPhi w - torusBaseE0‖ ^ 2) :
    S.torusMap j w ∉ S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) := by
  intro hm
  have hinter : S.torusMap j w ∈ S.baseMap '' (handleToEuc4 '' punctureSeam S.toThickened.genus j) := by
    rw [← S.base_inter_torus j]
    exact ⟨hm, ⟨w, hw_tor, rfl⟩⟩
  rcases hinter with ⟨_, ⟨p, hp_seam, rfl⟩, hEq⟩
  have hrpos : 0 < punctureRadius S.toThickened.genus := punctureRadius_pos S.genus_pos
  have hp_dist : ‖(p.1 : Euc2) - punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus := hp_seam
  let u : Euc2 := (punctureRadius S.toThickened.genus)⁻¹ • ((p.1 : Euc2) - punctureCenter S.toThickened.genus j)
  have hu1 : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrpos, hp_dist, inv_mul_cancel₀ hrpos.ne']
  let q : attachingRegion := ⟨(⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, p.2), mem_sphere_zero_iff_norm.mpr hu1⟩
  have hps_eq : punctureSeamMap S.toThickened.genus S.genus_pos j q = p := by
    apply Prod.ext
    · apply Subtype.ext
      change punctureCenter S.toThickened.genus j + punctureRadius S.toThickened.genus • u = (p.1 : Euc2)
      dsimp only [u]
      rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul, add_sub_cancel]
    · rfl
  let sp := S.seamParam j ⟨u, mem_sphere_zero_iff_norm.mpr hu1⟩
  let ws : Euc4 := torusThickMap sp.1.1.1 sp.1.2.1 p.2.1
  have hws_tor : ws ∈ modelPuncturedTorus4D := by
    refine ⟨((sp.1.1, sp.1.2), p.2), ⟨?_, mem_univ p.2⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖sp.1.1.1 - torusBaseE0‖ ^ 2 + ‖sp.1.2.1 - torusBaseE0‖ ^ 2
    exact le_of_eq sp.2.symm
  have hseam : S.torusMap j ws = S.torusMap j w := by
    have hsg := S.seam_glue j q
    rw [hps_eq] at hsg
    exact hsg.symm.trans hEq
  have hws_eq : ws = w := S.injOn_torus j hws_tor hw_tor hseam
  have hinv := torusThickInv_leftInverse
    (mem_sphere_zero_iff_norm.mp sp.1.1.2)
    (mem_sphere_zero_iff_norm.mp sp.1.2.2)
    (mem_closedBall_zero_iff.mp p.2.2)
  have h16 : ‖sp.1.1.1 - torusBaseE0‖ ^ 2 + ‖sp.1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := sp.2
  rw [← hws_eq] at hw_gt
  change 1 / 16 < ‖torusThickInvTheta (torusThickMap sp.1.1.1 sp.1.2.1 p.2.1) - torusBaseE0‖ ^ 2 +
    ‖torusThickInvPhi (torusThickMap sp.1.1.1 sp.1.2.1 p.2.1) - torusBaseE0‖ ^ 2 at hw_gt
  rw [hinv.1, hinv.2.1, h16] at hw_gt
  exact lt_irrefl _ hw_gt

/-- Every handle thickening `S.torusMap j '' modelPuncturedTorus4D` is disjoint from `Set.range b.map`. -/
lemma torusMap_disjoint_bdy
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) :
    Disjoint (S.torusMap j '' modelPuncturedTorus4D) (Set.range b.map) := by
  rw [Set.disjoint_left]
  rintro y hy ⟨q, rfl⟩
  have hq_base : q.1 ∈ puncturedDiscBase S.toThickened.genus S.genus_pos :=
    outerAnnulus_subset_puncturedDiscBase S.toThickened.genus S.genus_pos
      (show (1 / 4 : ℝ) ≤ ‖(q.1.1 : Euc2)‖ by rw [mem_sphere_zero_iff_norm.mp q.2]; norm_num)
  have hbq : b.map q ∈ S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) :=
    ⟨handleToEuc4 q.1, ⟨q.1, hq_base, rfl⟩, S.agrees_b q⟩
  have hinter : b.map q ∈ S.baseMap '' (handleToEuc4 '' punctureSeam S.toThickened.genus j) := by
    rw [← S.base_inter_torus j]; exact ⟨hbq, hy⟩
  rcases hinter with ⟨_, ⟨p, hp_seam, rfl⟩, hEq⟩
  have hp_base : p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := by
    intro k
    by_cases hkj : k = j
    · subst hkj; exact le_of_eq hp_seam.symm
    · have hsep : 2 * punctureRadius S.toThickened.genus <
          ‖punctureCenter S.toThickened.genus k - punctureCenter S.toThickened.genus j‖ := by
        have hg' : (0 : ℝ) < (S.toThickened.genus : ℝ) := Nat.cast_pos.mpr (by have := S.genus_pos; omega)
        have hne_val : (k.1 : ℕ) ≠ j.1 := fun h => hkj (Fin.ext h)
        have hdiff_ge : (1 : ℝ) ≤ |(k.1 : ℝ) - (j.1 : ℝ)| := by
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · have h1 : (k.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · have h1 : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]; linarith
        have hcoord : |(punctureCenter S.toThickened.genus k - punctureCenter S.toThickened.genus j) 0| ≤
            ‖punctureCenter S.toThickened.genus k - punctureCenter S.toThickened.genus j‖ :=
          Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (0 : Fin 2)
        have hsub0 : (punctureCenter S.toThickened.genus k - punctureCenter S.toThickened.genus j) 0 =
            ((k.1 : ℝ) - (j.1 : ℝ)) / (4 * (S.toThickened.genus : ℝ)) := by
          simp only [PiLp.sub_apply, punctureCenter, Matrix.cons_val_zero]
          field_simp [hg'.ne']; ring
        rw [hsub0, abs_div, abs_of_pos (show (0 : ℝ) < 4 * (S.toThickened.genus : ℝ) by positivity)] at hcoord
        have h1 : 1 / (4 * (S.toThickened.genus : ℝ)) ≤ |(k.1 : ℝ) - (j.1 : ℝ)| / (4 * (S.toThickened.genus : ℝ)) :=
          div_le_div_of_nonneg_right hdiff_ge (by positivity)
        have h2 : 2 * punctureRadius S.toThickened.genus < 1 / (4 * (S.toThickened.genus : ℝ)) := by
          unfold punctureRadius
          rw [show (2 : ℝ) * (1 / (16 * (S.toThickened.genus : ℝ))) = 1 / (8 * (S.toThickened.genus : ℝ)) by
            field_simp [hg'.ne']; ring]
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
        linarith [h1, h2, hcoord]
      have htri : ‖punctureCenter S.toThickened.genus k - punctureCenter S.toThickened.genus j‖ ≤
          ‖(p.1 : Euc2) - punctureCenter S.toThickened.genus k‖ +
          ‖(p.1 : Euc2) - punctureCenter S.toThickened.genus j‖ := by
        rw [show punctureCenter S.toThickened.genus k - punctureCenter S.toThickened.genus j =
            ((p.1 : Euc2) - punctureCenter S.toThickened.genus j) -
            ((p.1 : Euc2) - punctureCenter S.toThickened.genus k) by abel]
        exact (norm_sub_le _ _).trans (by rw [add_comm])
      have hp_dist : ‖(p.1 : Euc2) - punctureCenter S.toThickened.genus j‖ =
          punctureRadius S.toThickened.genus := hp_seam
      linarith
  have hpeq : handleToEuc4 p = handleToEuc4 q.1 :=
    S.injOn_base ⟨p, hp_base, rfl⟩ ⟨q.1, hq_base, rfl⟩ (hEq.trans (S.agrees_b q).symm)
  have hpq : p = q.1 := isEmbedding_handleToEuc4.injective hpeq
  have hlt : ‖(p.1 : Euc2)‖ < 1 / 4 := punctureBall_norm_lt_quarter S.genus_pos j (le_of_eq hp_seam)
  have h1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  rw [hpq] at hlt; linarith

set_option maxHeartbeats 800000 in
/-- **Smoothly Bent `basisA` Cap (`torusBendCap4D`)**:
For `sgn ∈ {+1, -1}`, glues `S.torusMap j ∘ torusBendNeck4D sgn` smoothly to the `w₀`-shifted
parallel sub-cap of `C_A` along `basisA j`, producing a `SmoothCap4D` whose boundary matches
`S.torusMap j (torusThickMap u (chordS1 (sgn * 1/2)) v)` and whose open interior lies strictly inside
`(S.torusMap j '' (W_tor ∩ torusThickOpenDom ∩ {(torusThickInvPhi) 0 < 7/8})) ∪ C_A.openInt`! -/
theorem torusBendCap4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (W_tor : Set Euc4) (hWtor_open : IsOpen W_tor)
    (htor_sub_W : modelPuncturedTorus4D ⊆ W_tor)
    (hW_sub_dom : W_tor ⊆ S.torusOpenDom j)
    (htor_injW : Set.InjOn (S.torusMap j) W_tor)
    (C_A : SmoothCap4D (S.toThickened.basisA j))
    (hCA_disj : Disjoint (C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (b_out : FramedDiskBoundary M K)
    (hb_out : ∀ p : attachingRegion,
      b_out.map p = S.torusMap j (torusThickMap p.1.1.1 (chordS1 (sgn * (1 / 2))) p.1.2.1))
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_basisA : Set.range (S.toThickened.basisA j).map ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K) :
    ∃ D : SmoothCap4D b_out,
      Set.range D.disc.framing ⊆
        (S.torusMap j '' modelPuncturedTorus4D) ∪ Set.range C_A.disc.framing ∪ V_amb ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.torusMap j '' (W_tor ∩ (torusThickOpenDom ∩ {w : Euc4 | (torusThickInvPhi w) 0 < 7 / 8}))) ∪
        (C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.torusMap j '' (modelPuncturedTorus4D ∩ (torusThickOpenDom ∩ {w : Euc4 | (torusThickInvPhi w) 0 < 7 / 8}))) ∪
        V_amb ∪
        (C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
  classical
  -- Step 1: Select the matching `w₀`-shifted (and if `sgn = 1`, `flipV0`) parallel sub-cap `D_in`.
  have hαρ_pos : |-(1 / 2 : ℝ)| + bendRho ≤ 1 := by
    rw [abs_neg, abs_of_pos (by norm_num)]; linarith [bendRho_le_eighth]
  have hαρ_neg : |(1 / 2 : ℝ)| + bendRho ≤ 1 := by
    rw [abs_of_pos (by norm_num)]; linarith [bendRho_le_eighth]
  obtain ⟨b_in, D_in, hDin_range, hDin_open, hbin_sub_bA, hb_in_eq⟩ :
      ∃ (b_in : FramedDiskBoundary M K) (D_in : SmoothCap4D b_in),
        Set.range D_in.disc.framing ⊆ Set.range C_A.disc.framing ∧
        D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
          C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
        Set.range b_in.map ⊆ Set.range (S.toThickened.basisA j).map ∧
        (∀ p : attachingRegion,
          b_in.map p = (S.toThickened.basisA j).map
            (if sgn = 1 then subDiscW0AttachingCoord bendRho_pos hαρ_pos (flipV0Attaching p)
             else subDiscW0AttachingCoord bendRho_pos hαρ_neg p)) := by
    rcases hsgn with rfl | rfl
    · refine ⟨_, (C_A.subCapW0 bendRho_pos hαρ_pos).flipV0,
        (SmoothCap4D.range_flipV0 _).trans_subset (C_A.range_subCapW0_subset _ _),
        (SmoothCap4D.openInt_flipV0 _).trans_subset (C_A.openInt_subCapW0_subset _ _),
        ?_, fun p => by simp [FramedDiskBoundary.flipV0, FramedDiskBoundary.subDiscW0]⟩
      rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩
    · refine ⟨_, C_A.subCapW0 bendRho_pos hαρ_neg,
        C_A.range_subCapW0_subset _ _, C_A.openInt_subCapW0_subset _ _,
        ?_, fun p => by simp only [FramedDiskBoundary.subDiscW0, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; rfl⟩
      rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩
  -- Step 2: Open separating neighborhood `V_sep ⊆ V_amb` around `basisA j` inside `W_tor ∩ {(torusThickInvPhi) 0 < 1/4}`.
  let W_phi_small : Set Euc4 :=
    W_tor ∩ (torusThickOpenDom ∩ {w : Euc4 | (torusThickInvPhi w) 0 < 1 / 4})
  have hWphi_open : IsOpen W_phi_small := by
    have hcont : ContinuousOn (fun w : Euc4 => (torusThickInvPhi w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    exact hWtor_open.inter (hcont.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Iio (a := (1 / 4 : ℝ))))
  let V_sep : Set M := V_amb ∩ (S.torusMap j '' W_phi_small)
  have hVsep_open : IsOpen V_sep :=
    hVamb_open.inter (isOpen_image_of_contMDiffOn_bijective_fderiv (S.isOpen_torusOpenDom j)
      (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) hWphi_open (inter_subset_left.trans hW_sub_dom))
  have hbasisA_in_Wphi : ∀ p : attachingRegion, torusBasisAMap p ∈ W_phi_small := fun p => by
    have hmem_tor : torusBasisAMap p ∈ modelPuncturedTorus4D := by
      have hθ : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0‖ = 1 := by
        rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
        nlinarith [norm_nonneg torusAntiE0]
      have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0‖ ≤ 1 := by
        rw [norm_rotAngle2D, norm_torusBaseE0]
      have hφ_dist : (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
        rw [euc2_norm_sq_expand]
        simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero, add_zero]
        have hcs := Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0)
        have ha : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 0| ≤ 1 / 8 := by
          rw [abs_mul, abs_of_pos (by norm_num)]
          have h0 : |(p.1.2 : Euc2) 0| ≤ 1 :=
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
          linarith
        have hcos : 1 / 2 ≤ Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) := by
          have hb := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc2) 0)
          have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
            rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
          linarith
        nlinarith only [hcs, hcos]
      exact ⟨((⟨p.1.1.1, p.2⟩, ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0, mem_sphere_zero_iff_norm.mpr hφ⟩),
        ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0, mem_closedBall_zero_iff.mpr hv⟩),
        ⟨by change (1 / 16 : ℝ) ≤ _ + _; linarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖], trivial⟩, rfl⟩
    refine ⟨htor_sub_W hmem_tor, modelPuncturedTorus4D_subset_openDom hmem_tor, ?_⟩
    have hθ : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith [norm_nonneg torusAntiE0]
    have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0‖ ≤ 1 := by
      rw [norm_rotAngle2D, norm_torusBaseE0]
    have hinv := (torusThickInv_leftInverse hθ hφ hv).2.1
    change (torusThickInvPhi (torusThickMap p.1.1.1 _ _)) 0 < 1 / 4
    rw [hinv]
    simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero]
    have ha : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 0| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num)]
      have h0 : |(p.1.2 : Euc2) 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      linarith
    have hcos : 1 / 2 ≤ Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) := by
      have hb := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc2) 0)
      have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
      linarith
    linarith
  -- Step 3: Outer collar `F_out := S.torusMap j ∘ torusBendNeck4D sgn ∘ radShiftHalf4D` on `{1 ≤ ‖u‖ ≤ 3/2, ‖v‖ ≤ 1}`.
  let F_out : Euc4 → M := fun z => S.torusMap j (torusBendNeck4D sgn (radShiftHalf4D z))
  let U_out : Set Euc4 :=
    {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖} ∩
      radShiftHalf4D ⁻¹' (torusBendImmDom ∩ torusBendNeck4D sgn ⁻¹' (S.torusOpenDom j))
  have hUout_open : IsOpen U_out := by
    have h1 : IsOpen {z : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod z).1‖} :=
      isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
    have h2 : IsOpen (torusBendImmDom ∩ torusBendNeck4D sgn ⁻¹' (S.torusOpenDom j)) :=
      ((contDiffOn_torusBendNeck4D sgn).continuousOn.mono inter_subset_left).isOpen_inter_preimage
        isOpen_torusBendImmDom (S.isOpen_torusOpenDom j)
    exact contDiffOn_radShiftHalf4D.continuousOn.isOpen_inter_preimage h1 h2
  have hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_out := fun z hz => by
    have hgt : 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    have hn := radShiftHalf4D_norm hgt
    have hv : (euc4ToEuc2Prod (radShiftHalf4D z)).2 = (euc4ToEuc2Prod z).2 := by
      unfold radShiftHalf4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hann : radShiftHalf4D z ∈ {w : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
        ‖(euc4ToEuc2Prod w).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} :=
      ⟨by linarith [hz.1], by linarith [hz.2.1], by rw [hv]; exact hz.2.2⟩
    exact ⟨hgt, torusBendAnnulus_subset_immDom hann,
      S.torus_subset_dom j (torusBendNeck4D_mem_torus hsgn hann.1 hann.2.1 hann.2.2)⟩
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out := by
    have h1 : ContDiffOn ℝ ∞ (torusBendNeck4D sgn ∘ radShiftHalf4D) U_out :=
      ((contDiffOn_torusBendNeck4D sgn).mono inter_subset_left).comp
        (contDiffOn_radShiftHalf4D.mono inter_subset_left) fun z hz => hz.2.1
    exact (S.contMDiffOn_torusMap j).comp h1.contMDiffOn fun z hz => hz.2.2
  have hFout_bij : ∀ z ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := fun z hz => by
    have hopen1 : IsOpen {x : Euc4 | 1 / 2 < ‖(euc4ToEuc2Prod x).1‖} :=
      isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
    have hd1 : DifferentiableAt ℝ radShiftHalf4D z :=
      (contDiffOn_radShiftHalf4D.contDiffAt (hopen1.mem_nhds hz.1)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (torusBendNeck4D sgn) (radShiftHalf4D z) :=
      (((contDiffOn_torusBendNeck4D sgn).mono inter_subset_left).contDiffAt
        (isOpen_torusBendImmDom.mem_nhds hz.2.1)).differentiableAt (by simp)
    have hd3 : DifferentiableAt ℝ (chartAt Euc4 (F_out z) ∘ S.torusMap j) (torusBendNeck4D sgn (radShiftHalf4D z)) := by
      have hcd := (S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hz.2.2)
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_out z)) (F_out z) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp (torusBendNeck4D sgn (radShiftHalf4D z)) hcd)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ (((chartAt Euc4 (F_out z) ∘ S.torusMap j) ∘ torusBendNeck4D sgn) ∘ radShiftHalf4D) z)
    rw [fderiv_comp z (hd3.comp _ hd2) hd1, fderiv_comp (radShiftHalf4D z) hd3 hd2]
    exact ((S.bij_fderiv_torusMap j _ hz.2.2).comp
      (torusBendNeck4D_bijective_fderiv hsgn hz.2.1.1 hz.2.1.2.1 hz.2.1.2.2)).comp
      (radShiftHalf4D_bijective_fderiv hz.1)
  have hFout_inj : Set.InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 : 1 / 2 < ‖(euc4ToEuc2Prod z₁).1‖ := by linarith [hz₁.1]
    have h2 : 1 / 2 < ‖(euc4ToEuc2Prod z₂).1‖ := by linarith [hz₂.1]
    have hv1 : (euc4ToEuc2Prod (radShiftHalf4D z₁)).2 = (euc4ToEuc2Prod z₁).2 := by
      unfold radShiftHalf4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hv2 : (euc4ToEuc2Prod (radShiftHalf4D z₂)).2 = (euc4ToEuc2Prod z₂).2 := by
      unfold radShiftHalf4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hann1 : radShiftHalf4D z₁ ∈ {w : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
        ‖(euc4ToEuc2Prod w).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} :=
      ⟨by rw [radShiftHalf4D_norm h1]; linarith [hz₁.1], by rw [radShiftHalf4D_norm h1]; linarith [hz₁.2.1],
        by rw [hv1]; exact hz₁.2.2⟩
    have hann2 : radShiftHalf4D z₂ ∈ {w : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
        ‖(euc4ToEuc2Prod w).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} :=
      ⟨by rw [radShiftHalf4D_norm h2]; linarith [hz₂.1], by rw [radShiftHalf4D_norm h2]; linarith [hz₂.2.1],
        by rw [hv2]; exact hz₂.2.2⟩
    have htor := S.injOn_torus j
      (torusBendNeck4D_mem_torus hsgn hann1.1 hann1.2.1 hann1.2.2)
      (torusBendNeck4D_mem_torus hsgn hann2.1 hann2.2.1 hann2.2.2) hEq
    have hrad := torusBendNeck4D_injOn hsgn hann1 hann2 htor
    have := congrArg radShiftHalfInv4D hrad
    rwa [radShiftHalf4D_leftInv h1, radShiftHalf4D_leftInv h2] at this
  -- Step 4: Agree along `‖u‖ = 1` with `D_in.disc.extMap`!
  have hAgree : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      D_in.disc.extMap z = F_out z := fun z hu hv => by
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv⟩), mem_sphere_zero_iff_norm.mpr hu⟩
    have hpz : handleToEuc4 p.1 = z := by
      dsimp only [p, handleToEuc4]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
    have hrad : radShiftHalf4D z = euc2ProdToEuc4 ((1 / 2 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) := by
      unfold radShiftHalf4D; dsimp only; rw [hu]; congr 1; ext <;> [norm_num; rfl]
    have hrad_norm : ‖(euc4ToEuc2Prod (radShiftHalf4D z)).1‖ = 1 / 2 := by
      rw [radShiftHalf4D_norm (by linarith), hu]; norm_num
    have hrad_v : ‖(euc4ToEuc2Prod (radShiftHalf4D z)).2‖ ≤ 1 := by
      rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv
    have h2u : (2 : ℝ) • (euc4ToEuc2Prod (radShiftHalf4D z)).1 = (euc4ToEuc2Prod z).1 := by
      rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]; norm_num
    have hv_eq : (euc4ToEuc2Prod (radShiftHalf4D z)).2 = (euc4ToEuc2Prod z).2 := by
      rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [← hpz, D_in.disc.extMap_eq, D_in.disc.agrees_boundary p, hb_in_eq p]
    rcases hsgn with rfl | rfl
    · simp only [↓reduceIte, S.basisA_eq j]
      dsimp only [F_out]; rw [hpz]; congr 1
      have hseam := torusBendNeck4D_inner_seam_pos hrad_norm hrad_v
      dsimp only at hseam
      rw [hseam]
      congr 1; apply Subtype.ext; apply Prod.ext
      · exact Subtype.ext h2u.symm
      · apply Subtype.ext; ext i; fin_cases i <;> simp [subDiscW0AttachingCoord, flipV0Attaching, flipV0_2D, hv_eq, p]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [hne, ↓reduceIte, S.basisA_eq j]
      dsimp only [F_out]; rw [hpz]; congr 1
      have hseam := torusBendNeck4D_inner_seam_neg hrad_norm hrad_v
      dsimp only at hseam
      rw [hseam]
      congr 1; apply Subtype.ext; apply Prod.ext
      · exact Subtype.ext h2u.symm
      · apply Subtype.ext; ext i; fin_cases i <;> simp [subDiscW0AttachingCoord, hv_eq, p]
  -- Step 5: Open interior of `D_in` is disjoint from `F_out '' {1 ≤ ‖u‖ ≤ 3/2, ‖v‖ ≤ 1} ⊆ S.thickening`!
  obtain ⟨U_in, hUin_open, hUin_sub, hUin_bij⟩ := D_in.exists_open_bij_fderiv
  have hDisj : Disjoint
      (D_in.disc.extMap '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    refine hCA_disj.mono ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1.le⟩,
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2⟩)
      have hpz : handleToEuc4 p = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      rw [← hpz, D_in.disc.extMap_eq]
      exact hDin_open ⟨p, mem_ball_zero_iff.mpr hz.1, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hgt : 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
      have hv : (euc4ToEuc2Prod (radShiftHalf4D z)).2 = (euc4ToEuc2Prod z).2 := by
        unfold radShiftHalf4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have htor := torusBendNeck4D_mem_torus hsgn (by rw [radShiftHalf4D_norm hgt]; linarith [hz.1])
        (by rw [radShiftHalf4D_norm hgt]; linarith [hz.2.1]) (by rw [hv]; exact hz.2.2)
      rw [S.thickening_eq]
      exact Or.inr (mem_iUnion.mpr ⟨j, _, htor, rfl⟩)
  have hSeam_in_V : F_out '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V_sep := by
    rintro _ ⟨z, hz, rfl⟩
    rw [← hAgree z hz.1 hz.2]
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2⟩), mem_sphere_zero_iff_norm.mpr hz.1⟩
    have hpz : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [← hpz, D_in.disc.extMap_eq, D_in.disc.agrees_boundary p]
    have hmem_bA : b_in.map p ∈ Set.range (S.toThickened.basisA j).map := hbin_sub_bA ⟨p, rfl⟩
    obtain ⟨q, hq⟩ := hmem_bA
    rw [← hq]
    exact ⟨hVamb_basisA ⟨q, rfl⟩, torusBasisAMap q, hbasisA_in_Wphi q, (S.basisA_eq j q).symm⟩
  -- Step 6: Apply `glueSmooth4DAlongSeam` with `ε₀ = 1/2, ρ = 1` and rescale `u ↦ (3/2) • u`!
  obtain ⟨δ, W, F_glue, hδ0, hδ8, hW_open, hW_sub, hF_cd, hF_bij, hF_in, hF_out, hF_V, hF_outer_img, hF_inj⟩ :=
    glueSmooth4DAlongSeam (ε₀ := 1 / 2) (ρ := 1) (by norm_num) le_rfl zero_lt_one le_rfl
      hUout_open hUin_open hVsep_open
      (by convert hOut_sub using 1; ext z; norm_num) hUin_sub
      hFout_cd hFout_bij (by convert hFout_inj using 1; ext z; norm_num)
      D_in.disc.contMDiff_extMap.contMDiffOn hUin_bij hAgree
      (by convert hDisj using 1; ext z; norm_num) hSeam_in_V
  let scale32 : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((3 / 2 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let scale23 : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((2 / 3 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hsc32_cd : ContDiff ℝ ∞ scale32 :=
    euc2ProdToEuc4CLM.contDiff.comp ((euc4FstCLM.contDiff.const_smul (3 / 2 : ℝ)).prodMk euc4SndCLM.contDiff)
  have hsc23_cd : ContDiff ℝ ∞ scale23 :=
    euc2ProdToEuc4CLM.contDiff.comp ((euc4FstCLM.contDiff.const_smul (2 / 3 : ℝ)).prodMk euc4SndCLM.contDiff)
  have hsc_inv : ∀ z : Euc4, scale23 (scale32 z) = z := fun z => by
    unfold scale23 scale32; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hsc32_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ scale32 z) := fun z => by
    have hfd : (fderiv ℝ scale23 (scale32 z)).comp (fderiv ℝ scale32 z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hsc23_cd.differentiable (by simp) _) (hsc32_cd.differentiable (by simp) _),
        show scale23 ∘ scale32 = id from funext hsc_inv, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ scale32 z) := fun a b hab => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let F_cap : Euc4 → M := F_glue ∘ scale32
  let U_cap : Set Euc4 := scale32 ⁻¹' W
  have hUcap_open : IsOpen U_cap := hW_open.preimage hsc32_cd.continuous
  have hUcap_sub : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_cap := fun z hz =>
    hW_sub ⟨by
      dsimp only [scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith [hz.1],
      by dsimp only [scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hz.2⟩
  have hFcap_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_cap U_cap :=
    hF_cd.comp hsc32_cd.contMDiff.contMDiffOn (fun _ hz => hz)
  have hFcap_bij : ∀ z ∈ U_cap, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_cap z) ∘ F_cap) z) := fun z hz => by
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (F_glue (scale32 z)) ∘ F_glue) (scale32 z) := by
      have hcd := hF_cd.contMDiffAt (hW_open.mem_nhds hz)
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_glue (scale32 z))) (F_glue (scale32 z)) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp _ hcd)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ scale32 z := (hsc32_cd.differentiable (by simp)) z
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_glue (scale32 z)) ∘ F_glue) ∘ scale32) z)
    rw [fderiv_comp z h1 h2]
    exact (hF_bij (scale32 z) hz).comp (hsc32_bij z)
  -- Helper: classify every point of `F_cap '' {‖u‖ < 1, ‖v‖ ≤ 1}` in BOTH forms!
  have hFcap_open_mem : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_cap z ∈ (S.torusMap j '' (W_tor ∩ (torusThickOpenDom ∩ {w : Euc4 | (torusThickInvPhi w) 0 < 7 / 8}))) ∪
        (C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      F_cap z ∈ (S.torusMap j '' (modelPuncturedTorus4D ∩ (torusThickOpenDom ∩ {w : Euc4 | (torusThickInvPhi w) 0 < 7 / 8}))) ∪
        V_amb ∪ (C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := fun z hu hv => by
    let w := scale32 z
    have hwn : ‖(euc4ToEuc2Prod w).1‖ = (3 / 2 : ℝ) * ‖(euc4ToEuc2Prod z).1‖ := by
      dsimp only [w, scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hwv : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by
      dsimp only [w, scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv
    have hw_W : w ∈ W := hUcap_sub ⟨hu.le, hv⟩
    by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ
    · have hmemCA : F_cap z ∈ C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
        rw [show F_cap z = F_glue w from rfl, hF_in w hw_W h1]
        let p : StandardHandle := (⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
          ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hwv⟩)
        have hpw : handleToEuc4 p = w := euc2ProdToEuc4_euc4ToEuc2Prod w
        rw [← hpw, D_in.disc.extMap_eq]
        exact hDin_open ⟨p, mem_ball_zero_iff.mpr (by linarith), rfl⟩
      exact ⟨Or.inr hmemCA, Or.inr hmemCA⟩
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
      · have hV := hF_V w h1.le h2 hwv
        rcases hV.2 with ⟨y, hyW, hEq⟩
        exact ⟨Or.inl ⟨y, ⟨hyW.1, hyW.2.1, show (torusThickInvPhi y) 0 < 7 / 8 by
          linarith [show (torusThickInvPhi y) 0 < 1 / 4 from hyW.2.2]⟩, hEq⟩, Or.inl (Or.inr hV.1)⟩
      · push Not at h2
        have hlt32 : ‖(euc4ToEuc2Prod w).1‖ < 3 / 2 := by linarith
        have houter := hF_outer_img w h2.le (by linarith) hwv
        rcases houter with ⟨w', hw', hEq⟩
        have hw'_lt : ‖(euc4ToEuc2Prod w').1‖ < 3 / 2 := by
          by_contra hge; push Not at hge
          have hw'32 : ‖(euc4ToEuc2Prod w').1‖ = 3 / 2 := le_antisymm (by linarith [hw'.2.1]) hge
          have hw'_W : w' ∈ W := hW_sub ⟨hw'.2.1, hw'.2.2⟩
          have hFw' : F_glue w' = F_out w' := hF_out w' hw'_W (by linarith)
          have hwEq : w' = w := hF_inj ⟨by linarith [hw'.1], hw'.2.1, hw'.2.2⟩
            ⟨by linarith, by linarith, hwv⟩ (hFw'.trans hEq)
          rw [hwEq] at hw'32; linarith
        have hgt' : 1 / 2 < ‖(euc4ToEuc2Prod w').1‖ := by linarith [hw'.1]
        have hrv' : (euc4ToEuc2Prod (radShiftHalf4D w')).2 = (euc4ToEuc2Prod w').2 := by
          unfold radShiftHalf4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        obtain ⟨φ, hφ_gt, hφ_le, hφ_eq⟩ := torusBendNeck4D_phi_strict hsgn
          (by rw [radShiftHalf4D_norm hgt']; linarith [hw'.1])
          (by rw [radShiftHalf4D_norm hgt']; linarith [hw'_lt])
          (by rw [hrv']; exact hw'.2.2)
        have hmem_tor := torusBendNeck4D_mem_torus hsgn
          (by rw [radShiftHalf4D_norm hgt']; linarith [hw'.1])
          (by rw [radShiftHalf4D_norm hgt']; linarith [hw'.2.1])
          (by rw [hrv']; exact hw'.2.2)
        have hphi_lt : (torusThickInvPhi (torusBendNeck4D sgn (radShiftHalf4D w'))) 0 < 7 / 8 := by
          rw [hφ_eq]
          simp only [rotAngle2D, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero]
          have hcos_eq : Real.cos (sgn * φ) = Real.cos φ := by rcases hsgn with rfl | rfl <;> simp
          rw [hcos_eq, ← cos_bendPhi0]
          exact Real.strictAntiOn_cos ⟨bendPhi0_pos.le, by linarith [bendPhi0_lt_pi_div_three, Real.pi_pos]⟩
            ⟨by linarith [bendPhi0_pos], by linarith⟩ hφ_gt
        exact ⟨Or.inl ⟨torusBendNeck4D sgn (radShiftHalf4D w'),
          ⟨htor_sub_W hmem_tor, modelPuncturedTorus4D_subset_openDom hmem_tor, hphi_lt⟩, hEq⟩,
          Or.inl (Or.inl ⟨torusBendNeck4D sgn (radShiftHalf4D w'),
            ⟨hmem_tor, modelPuncturedTorus4D_subset_openDom hmem_tor, hphi_lt⟩, hEq⟩)⟩
  -- Range classification on `{‖u‖ ≤ 1, ‖v‖ ≤ 1}`:
  have hFcap_img : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_cap z ∈ (S.torusMap j '' modelPuncturedTorus4D) ∪ Set.range C_A.disc.framing ∪ V_amb := fun z hu hv => by
    let w := scale32 z
    have hwn : ‖(euc4ToEuc2Prod w).1‖ = (3 / 2 : ℝ) * ‖(euc4ToEuc2Prod z).1‖ := by
      dsimp only [w, scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hwv : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by
      dsimp only [w, scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv
    have hw_W : w ∈ W := hUcap_sub ⟨hu, hv⟩
    by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ
    · rw [show F_cap z = F_glue w from rfl, hF_in w hw_W h1]
      left; right
      let p : StandardHandle := (⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
        ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hwv⟩)
      have hpw : handleToEuc4 p = w := euc2ProdToEuc4_euc4ToEuc2Prod w
      rw [← hpw, D_in.disc.extMap_eq]
      exact hDin_range ⟨p, rfl⟩
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
      · exact Or.inr (hF_V w h1.le h2 hwv).1
      · push Not at h2
        left; left
        rcases hF_outer_img w h2.le (by linarith) hwv with ⟨w', hw', hEq⟩
        have hgt' : 1 / 2 < ‖(euc4ToEuc2Prod w').1‖ := by linarith [hw'.1]
        have hrv' : (euc4ToEuc2Prod (radShiftHalf4D w')).2 = (euc4ToEuc2Prod w').2 := by
          unfold radShiftHalf4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        exact ⟨torusBendNeck4D sgn (radShiftHalf4D w'),
          torusBendNeck4D_mem_torus hsgn
            (by rw [radShiftHalf4D_norm hgt']; linarith [hw'.1])
            (by rw [radShiftHalf4D_norm hgt']; linarith [hw'.2.1])
            (by rw [hrv']; exact hw'.2.2), hEq⟩
  -- Boundary match on `attachingRegion`:
  have hFcap_bdy : ∀ p : attachingRegion, F_cap (handleToEuc4 p.1) = b_out.map p := fun p => by
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hp2 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have hw_W : scale32 (handleToEuc4 p.1) ∈ W := hUcap_sub
      ⟨by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp1.le,
       by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp2⟩
    have hw_norm : ‖(euc4ToEuc2Prod (scale32 (handleToEuc4 p.1))).1‖ = 3 / 2 := by
      simp only [scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), hp1, mul_one]
    have hrad_id : radShiftHalf4D (scale32 (handleToEuc4 p.1)) = handleToEuc4 p.1 := by
      unfold radShiftHalf4D; dsimp only
      rw [hw_norm]
      simp only [scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul]
      congr 1; apply Prod.ext
      · rw [show (1 - (2 * (3 / 2 : ℝ))⁻¹) * (3 / 2) = 1 by norm_num, one_smul]
      · rfl
    change F_glue (scale32 (handleToEuc4 p.1)) = b_out.map p
    rw [hF_out _ hw_W (by linarith [hw_norm])]
    dsimp only [F_out]
    rw [hrad_id, hb_out p]
    congr 1
    exact torusBendNeck4D_outer_seam hsgn
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp1)
  -- Step 7: Extend `F_cap` to global `E_glob : Euc4 → M` and assemble `SmoothCap4D b_out`!
  have hUcap_handle : handleToEuc4 '' (Set.univ : Set StandardHandle) ⊆ U_cap := by
    rintro _ ⟨p, -, rfl⟩
    exact hUcap_sub ⟨by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2,
      by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2⟩
  obtain ⟨E_glob, hE_cd, hE_ev, hE_eq⟩ := extend_contMDiffOn_standardHandle_to_euc4 hUcap_open hUcap_handle hFcap_cd
  have hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) (handleToEuc4 p)) := fun p => by
    have hev : (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (F_cap (handleToEuc4 p)) ∘ F_cap) := by
      rw [hE_eq p]
      exact (hE_ev (handleToEuc4 p) ⟨p, mem_univ p, rfl⟩).mono fun y hy => congrArg _ hy
    rw [hev.fderiv_eq]
    exact hFcap_bij (handleToEuc4 p) (hUcap_handle ⟨p, mem_univ p, rfl⟩)
  have hE_loc_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, Set.InjOn (fun q : StandardHandle => E_glob (handleToEuc4 q)) U := by
    intro p
    let z₀ := handleToEuc4 p
    let e := chartAt Euc4 (E_glob z₀)
    have hcd : ContDiffAt ℝ ∞ (e ∘ E_glob) z₀ :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ hE_cd.contMDiffAt)
    let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ E_glob) z₀)
      (LinearMap.ker_eq_bot.mpr (hE_bij p).1) (LinearMap.range_eq_top.mpr (hE_bij p).2)
    have hstrict : HasStrictFDerivAt (e ∘ E_glob) (L : Euc4 →L[ℝ] Euc4) z₀ :=
      hcd.hasStrictFDerivAt_fderiv (by simp)
    let ph := hstrict.toOpenPartialHomeomorph (e ∘ E_glob)
    refine ⟨handleToEuc4 ⁻¹' ph.source, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds
      (ph.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source), fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    exact isEmbedding_handleToEuc4.injective (ph.injOn hq₁ hq₂ (congrArg e hEq))
  let discOut : CInfFramedDisc b_out :=
    { framing := ⟨fun p => E_glob (handleToEuc4 p), hE_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      locally_injective := hE_loc_inj
      extMap := E_glob
      contMDiff_extMap := hE_cd
      extMap_eq := fun _ => rfl
      agrees_boundary := fun p => (hE_eq p.1).trans (hFcap_bdy p)
      disjoint_K := by
        rw [Set.disjoint_left]
        rintro _ ⟨p, rfl⟩ hyK
        change E_glob (handleToEuc4 p) ∈ K at hyK
        rw [hE_eq p] at hyK
        have himg := hFcap_img (handleToEuc4 p)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
        rcases himg with (hT | hC) | hV
        · exact Set.disjoint_left.mp S.toThickened.disjoint_K
            (by rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hT⟩)) hyK
        · exact Set.disjoint_left.mp C_A.disc.disjoint_K hC hyK
        · exact Set.disjoint_left.mp hVamb_K hV hyK }
  have hopen_disj : Disjoint (discOut.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (Set.range b_out.map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp_open, rfl⟩ ⟨q, hqb⟩
    change b_out.map q = E_glob (handleToEuc4 p) at hqb
    rw [hE_eq p, hb_out q] at hqb
    have hopen := (hFcap_open_mem (handleToEuc4 p)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_ball_zero_iff.mp hp_open)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2)).1
    have hq_abs : |sgn * (1 / 2 : ℝ)| ≤ 2 := by
      rcases hsgn with rfl | rfl <;> norm_num
    have hq_tor : torusThickMap q.1.1.1 (chordS1 (sgn * (1 / 2))) q.1.2.1 ∈ modelPuncturedTorus4D := by
      refine ⟨((⟨q.1.1.1, q.2⟩, ⟨chordS1 (sgn * (1 / 2)), mem_sphere_zero_iff_norm.mpr (norm_chordS1 hq_abs)⟩),
        q.1.2), ⟨?_, mem_univ _⟩, rfl⟩
      change (1 / 16 : ℝ) ≤ ‖q.1.1.1 - torusBaseE0‖ ^ 2 + ‖chordS1 (sgn * (1 / 2)) - torusBaseE0‖ ^ 2
      rw [norm_sq_chordS1_sub_e0 hq_abs]
      have hsq : (sgn * (1 / 2 : ℝ)) ^ 2 = 1 / 4 := by rcases hsgn with rfl | rfl <;> norm_num
      linarith [sq_nonneg ‖q.1.1.1 - torusBaseE0‖]
    rcases hopen with ⟨w, hw, hwEq⟩ | hCA
    · have hw_eq : w = torusThickMap q.1.1.1 (chordS1 (sgn * (1 / 2))) q.1.2.1 :=
        htor_injW hw.1 (htor_sub_W hq_tor) (hwEq.trans hqb.symm)
      have hphi_lt : (torusThickInvPhi w) 0 < 7 / 8 := hw.2.2
      rw [hw_eq, (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp q.2)
        (norm_chordS1 hq_abs) (mem_closedBall_zero_iff.mp q.1.2.2)).2.1] at hphi_lt
      have h78 : (chordS1 (sgn * (1 / 2))) 0 = 7 / 8 := by
        rcases hsgn with rfl | rfl <;> simp [chordS1] <;> norm_num
      linarith
    · exact Set.disjoint_left.mp hCA_disj hCA
        (by rw [← hqb, S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, hq_tor, rfl⟩))
  refine ⟨⟨discOut, hE_bij, hopen_disj⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    change E_glob (handleToEuc4 p) ∈ _
    rw [hE_eq p]
    exact hFcap_img (handleToEuc4 p)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2)
  · rintro _ ⟨p, hp, rfl⟩
    change E_glob (handleToEuc4 p) ∈ _
    rw [hE_eq p]
    exact (hFcap_open_mem (handleToEuc4 p)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_ball_zero_iff.mp hp)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2)).1
  · rintro _ ⟨p, hp, rfl⟩
    change E_glob (handleToEuc4 p) ∈ _
    rw [hE_eq p]
    exact (hFcap_open_mem (handleToEuc4 p)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_ball_zero_iff.mp hp)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2)).2

private lemma conjEps2D_norm_eq {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (u : Euc2) :
    ‖conjEps2D ε u‖ = ‖u‖ := by
  have hsq : ‖conjEps2D ε u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [euc2_norm_sq_expand, euc2_norm_sq_expand]
    simp only [conjEps2D, Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases hε with rfl | rfl <;> ring
  nlinarith [norm_nonneg (conjEps2D ε u), norm_nonneg u]

private lemma conjEps2D_invol {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (u : Euc2) :
    conjEps2D ε (conjEps2D ε u) = u := by
  ext i; fin_cases i
  · simp [conjEps2D]
  · rcases hε with rfl | rfl <;> simp [conjEps2D]

private lemma conjEps2D_sub_xAxis {ε : ℝ} (u c : Euc2) (hc1 : c 1 = 0) :
    conjEps2D ε u - c = conjEps2D ε (u - c) := by
  ext i; fin_cases i
  · simp [conjEps2D]
  · simp [conjEps2D, hc1]

private lemma contDiff_conjEps2D (ε : ℝ) : ContDiff ℝ ∞ (conjEps2D ε) := by
  unfold conjEps2D
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff

private lemma conjEps2D_bijective_fderiv {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (u : Euc2) :
    Function.Bijective (fderiv ℝ (conjEps2D ε) u) := by
  have hfd : (fderiv ℝ (conjEps2D ε) (conjEps2D ε u)).comp (fderiv ℝ (conjEps2D ε) u) =
      ContinuousLinearMap.id ℝ Euc2 := by
    rw [← fderiv_comp u ((contDiff_conjEps2D ε).differentiable (by simp) _)
      ((contDiff_conjEps2D ε).differentiable (by simp) _),
      show conjEps2D ε ∘ conjEps2D ε = id from funext (conjEps2D_invol hε), fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (conjEps2D ε) u) := fun a b hab => by
    have ha := congrArg (fun L : Euc2 →L[ℝ] Euc2 => L a) hfd
    have hb := congrArg (fun L : Euc2 →L[ℝ] Euc2 => L b) hfd
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [← ha, hab, hb]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

set_option maxHeartbeats 1200000 in
/-- **Smooth Torus Pair-of-Pants Base (`torusPantsBase4D`)**:
Glues `F_col` (from `exists_torus_seam_collar_4d S j` on `{5/9 ≤ ‖u‖ ≤ 1}`) smoothly along
`‖u‖ = 5/9` to `F_pants z = torusPolar4D (-(mobiusPants2D (conjEps2D ε u)), v)` (on the 2-punctured
disc `P_pants`), keeping `(torusThickInvPhi) 0 ≥ 7/8` everywhere on the base and matching the two
bent-cap boundary circles `chordS1 (-1/2)` and `chordS1 (+1/2)` at the two punctures! -/
theorem torusPantsBase4D
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (W_tor : Set Euc4) (hWtor_open : IsOpen W_tor)
    (htor_sub_W : modelPuncturedTorus4D ⊆ W_tor)
    (hW_sub_dom : W_tor ⊆ S.torusOpenDom j)
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : S.torusMap j '' (modelPuncturedTorus4D ∩
      (torusThickOpenDom ∩ {w : Euc4 | 0 < (torusThickInvTheta w) 0 ∧ 7 / 8 < (torusThickInvPhi w) 0})) ⊆ V_amb) :
    let P_pants : Set StandardHandle :=
      {p : StandardHandle | (1 / 6 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHoleNeg‖ ∧
        (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖}
    ∃ (ε : ℝ) (U_base : Set Euc4) (F_base : Euc4 → Euc4),
      (ε = 1 ∨ ε = -1) ∧
      IsOpen U_base ∧
      handleToEuc4 '' P_pants ⊆ U_base ∧
      ContDiffOn ℝ ∞ F_base U_base ∧
      (∀ z ∈ U_base, Function.Bijective (fderiv ℝ F_base z)) ∧
      Set.InjOn F_base (handleToEuc4 '' P_pants) ∧
      (∀ z ∈ handleToEuc4 '' P_pants,
        F_base z ∈ W_tor ∧ F_base z ∈ torusThickOpenDom ∧ 7 / 8 ≤ (torusThickInvPhi (F_base z)) 0) ∧
      (∀ z ∈ handleToEuc4 '' P_pants,
        S.torusMap j (F_base z) ∈ (S.torusMap j '' modelPuncturedTorus4D) ∪ V_amb) ∧
      (∀ p ∈ P_pants, ‖(p.1 : Euc2)‖ < 1 →
        S.torusMap j (F_base (handleToEuc4 p)) ∉
          S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∧
      (∀ p : attachingRegion,
        S.torusMap j (F_base (handleToEuc4 p.1)) =
          S.baseMap (affDisc4D (punctureCenter S.toThickened.genus j)
            (punctureRadius S.toThickened.genus) (handleToEuc4 p.1))) ∧
      (∀ p : attachingRegion,
        F_base (affDisc4D pantsHoleNeg (1 / 6) (handleToEuc4 p.1)) =
          torusThickMap (-(mobiusNeg2D (conjEps2D ε p.1.1.1))) (chordS1 ((-1) * (1 / 2))) p.1.2.1) ∧
      (∀ p : attachingRegion,
        F_base (affDisc4D pantsHolePos32 (3 / 10) (handleToEuc4 p.1)) =
          torusThickMap (-(mobiusPos2D (conjEps2D ε p.1.1.1))) (chordS1 (1 * (1 / 2))) p.1.2.1) ∧
      (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 2 →
        (1 / 6 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1 - pantsHoleNeg‖ →
        (3 / 10 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1 - pantsHolePos32‖ →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        F_base z = torusPolar4D (euc2ProdToEuc4
          (-(mobiusPants2D (conjEps2D ε (euc4ToEuc2Prod z).1)), (euc4ToEuc2Prod z).2))) := by
  classical
  intro P_pants
  obtain ⟨ε, U_col, F_col, hε, hUcol_open, hUcol_sub, hFcol_cd, hFcol_bij, hFcol_inj, hFcol_tor,
    hFcol_outer, hFcol_inner, hFcol_punct_gt, _, hFcol_yz⟩ := exists_torus_seam_collar_4d S j
  obtain ⟨hUpol_open, hUpol_cd, hpol_leftInv, hpol_bij⟩ := torusPolar4D_diffeo_data_wide
  let U_pol : Set Euc4 := {z : Euc4 | 1 / 4 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 7 / 4 ∧
    ‖(euc4ToEuc2Prod z).2‖ < 3 / 2}
  let torusPolarInv4D : Euc4 → Euc4 := fun w =>
    euc2ProdToEuc4 ((1 + chordInv (torusThickInvPhi w)) • torusThickInvTheta w, torusThickInvV w)
  -- Step 1: Smooth pair-of-pants map `F_pants` on open `U_pants` containing `K_pants`.
  let pants2D : Euc2 → Euc2 := fun u => -(mobiusPants2D (conjEps2D ε u))
  let pants4D : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (pants2D (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let F_pants : Euc4 → Euc4 := torusPolar4D ∘ pants4D
  let U_pants : Set Euc4 :=
    {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} ∩ pants4D ⁻¹' U_pol
  have hpants2D_cd : ContDiffOn ℝ ∞ pants2D {u : Euc2 | u ≠ 0} :=
    (contDiffOn_mobiusPants2D.comp (contDiff_conjEps2D ε).contDiffOn fun u hu => by
      change conjEps2D ε u ≠ 0
      rwa [← norm_pos_iff, conjEps2D_norm_eq hε, norm_pos_iff]).neg
  have hpants2D_bij : ∀ u : Euc2, u ≠ 0 → Function.Bijective (fderiv ℝ pants2D u) := fun u hu => by
    have hcu : conjEps2D ε u ≠ 0 := by rwa [← norm_pos_iff, conjEps2D_norm_eq hε, norm_pos_iff]
    have h1 : DifferentiableAt ℝ (fun y : Euc2 => -y) (mobiusPants2D (conjEps2D ε u)) :=
      (differentiableAt_id).neg
    have h2 : DifferentiableAt ℝ mobiusPants2D (conjEps2D ε u) :=
      (contDiffOn_mobiusPants2D.contDiffAt (isOpen_ne.mem_nhds hcu)).differentiableAt (by simp)
    have h3 : DifferentiableAt ℝ (conjEps2D ε) u := (contDiff_conjEps2D ε).differentiable (by simp) u
    change Function.Bijective (fderiv ℝ (((fun y : Euc2 => -y) ∘ mobiusPants2D) ∘ conjEps2D ε) u)
    rw [fderiv_comp u (h1.comp _ h2) h3, fderiv_comp (conjEps2D ε u) h1 h2]
    have hneg_bij : Function.Bijective (fderiv ℝ (fun y : Euc2 => -y) (mobiusPants2D (conjEps2D ε u))) := by
      have hfd : fderiv ℝ (fun y : Euc2 => -y) (mobiusPants2D (conjEps2D ε u)) = -ContinuousLinearMap.id ℝ Euc2 :=
        (hasFDerivAt_id _).neg.fderiv
      rw [hfd]
      exact ⟨fun a b hab => neg_injective hab, fun y => ⟨-y, neg_neg y⟩⟩
    exact (hneg_bij.comp (mobiusPants2D_bijective_fderiv hcu)).comp (conjEps2D_bijective_fderiv hε u)
  have hpants4D_cd : ContDiffOn ℝ ∞ pants4D {z : Euc4 | (euc4ToEuc2Prod z).1 ≠ 0} :=
    euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      ((hpants2D_cd.comp euc4FstCLM.contDiff.contDiffOn fun _ hz => hz).prodMk euc4SndCLM.contDiff.contDiffOn)
  have hUpants_open : IsOpen U_pants :=
    hpants4D_cd.continuousOn.isOpen_inter_preimage
      (isOpen_ne.preimage euc4FstCLM.continuous) hUpol_open
  have hpants4D_bij : ∀ z ∈ U_pants, Function.Bijective (fderiv ℝ pants4D z) := fun z hz => by
    have hcd2 : ContDiffAt ℝ ∞ pants2D (euc4ToEuc2Prod z).1 :=
      hpants2D_cd.contDiffAt (isOpen_ne.mem_nhds hz.1)
    have hfd : HasFDerivAt pants4D
        (euc2ProdToEuc4CLM.comp (((fderiv ℝ pants2D (euc4ToEuc2Prod z).1).comp euc4FstCLM).prod euc4SndCLM)) z := by
      have hfst : HasFDerivAt (fun x : Euc4 => pants2D (euc4FstCLM x))
          ((fderiv ℝ pants2D (euc4ToEuc2Prod z).1).comp euc4FstCLM) z :=
        HasFDerivAt.comp (g := pants2D) (f := euc4FstCLM) z
          ((hcd2.differentiableAt (by simp)).hasFDerivAt) euc4FstCLM.hasFDerivAt
      exact euc2ProdToEuc4CLM.hasFDerivAt.comp z (hfst.prodMk euc4SndCLM.hasFDerivAt)
    rw [hfd.fderiv]
    have hinj : Function.Injective (euc2ProdToEuc4CLM.comp
        (((fderiv ℝ pants2D (euc4ToEuc2Prod z).1).comp euc4FstCLM).prod euc4SndCLM)) := fun a b hab => by
      have h1 := congrArg euc4ToEuc2Prod hab
      change euc4ToEuc2Prod (euc2ProdToEuc4 ((fderiv ℝ pants2D (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod a).1,
          (euc4ToEuc2Prod a).2)) =
        euc4ToEuc2Prod (euc2ProdToEuc4 ((fderiv ℝ pants2D (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod b).1,
          (euc4ToEuc2Prod b).2)) at h1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1
      have hfst : (euc4ToEuc2Prod a).1 = (euc4ToEuc2Prod b).1 := (hpants2D_bij _ hz.1).1 (Prod.mk.inj h1).1
      have hsnd : (euc4ToEuc2Prod a).2 = (euc4ToEuc2Prod b).2 := (Prod.mk.inj h1).2
      have h2 := congrArg euc2ProdToEuc4 (Prod.ext hfst hsnd)
      rwa [euc2ProdToEuc4_euc4ToEuc2Prod, euc2ProdToEuc4_euc4ToEuc2Prod] at h2
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hFpants_cd : ContDiffOn ℝ ∞ F_pants U_pants :=
    hUpol_cd.comp (hpants4D_cd.mono inter_subset_left) fun _ hz => hz.2
  have hFpants_bij : ∀ z ∈ U_pants, Function.Bijective (fderiv ℝ F_pants z) := fun z hz => by
    change Function.Bijective (fderiv ℝ (torusPolar4D ∘ pants4D) z)
    rw [fderiv_comp z
      ((hUpol_cd.contDiffAt (hUpol_open.mem_nhds hz.2)).differentiableAt (by simp))
      (((hpants4D_cd.mono inter_subset_left).contDiffAt (hUpants_open.mem_nhds hz)).differentiableAt (by simp))]
    exact (hpol_bij (pants4D z) hz.2).comp (hpants4D_bij z hz)
  have hFpants_inj : Set.InjOn F_pants U_pants := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 : pants4D z₁ = pants4D z₂ := by
      rw [← hpol_leftInv _ hz₁.2, ← hpol_leftInv _ hz₂.2]
      exact congrArg torusPolarInv4D hEq
    have hpr := congrArg euc4ToEuc2Prod h1
    simp only [pants4D, euc4ToEuc2Prod_euc2ProdToEuc4] at hpr
    have hmp : mobiusPants2D (conjEps2D ε (euc4ToEuc2Prod z₁).1) =
        mobiusPants2D (conjEps2D ε (euc4ToEuc2Prod z₂).1) := neg_injective (Prod.mk.inj hpr).1
    have hc1 : conjEps2D ε (euc4ToEuc2Prod z₁).1 ≠ 0 := by
      rw [← norm_pos_iff, conjEps2D_norm_eq hε, norm_pos_iff]; exact hz₁.1
    have hc2 : conjEps2D ε (euc4ToEuc2Prod z₂).1 ≠ 0 := by
      rw [← norm_pos_iff, conjEps2D_norm_eq hε, norm_pos_iff]; exact hz₂.1
    have hce : conjEps2D ε (euc4ToEuc2Prod z₁).1 = conjEps2D ε (euc4ToEuc2Prod z₂).1 := by
      rw [← mobiusPants2D_leftInv hc1, ← mobiusPants2D_leftInv hc2, hmp]
    have huEq : (euc4ToEuc2Prod z₁).1 = (euc4ToEuc2Prod z₂).1 := by
      have := congrArg (conjEps2D ε) hce
      rwa [conjEps2D_invol hε, conjEps2D_invol hε] at this
    have h2 := congrArg euc2ProdToEuc4 (Prod.ext huEq (Prod.mk.inj hpr).2)
    rwa [euc2ProdToEuc4_euc4ToEuc2Prod, euc2ProdToEuc4_euc4ToEuc2Prod] at h2
  -- Compact inner pants domain `K_pants`.
  let K_pants : Set Euc4 :=
    {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 9 ∧
      (1 / 6 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1 - pantsHoleNeg‖ ∧
      (3 / 10 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1 - pantsHolePos32‖ ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKpants_props : ∀ z ∈ K_pants,
      (euc4ToEuc2Prod z).1 ≠ 0 ∧
      1 / 2 ≤ ‖pants2D (euc4ToEuc2Prod z).1‖ ∧
      ‖pants2D (euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
      9 / 20 ≤ ‖pants2D (euc4ToEuc2Prod z).1 - torusBaseE0‖ ∧
      (‖(euc4ToEuc2Prod z).1‖ < 5 / 9 → 9 / 20 < ‖pants2D (euc4ToEuc2Prod z).1 - torusBaseE0‖) ∧
      z ∈ U_pants ∧
      F_pants z ∈ modelPuncturedTorus4D ∧
      F_pants z ∈ torusThickOpenDom ∧
      7 / 8 ≤ (torusThickInvPhi (F_pants z)) 0 ∧
      1 / 16 < ‖torusThickInvTheta (F_pants z) - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi (F_pants z) - torusBaseE0‖ ^ 2 := fun z hz => by
    let u := (euc4ToEuc2Prod z).1
    have hu_nz : u ≠ 0 := mobiusPants2D_ne_zero_of_outside_pos32 (by linarith [hz.2.2.1])
    have hcu_nz : conjEps2D ε u ≠ 0 := by rwa [← norm_pos_iff, conjEps2D_norm_eq hε, norm_pos_iff]
    have hd_neg : 1 / 6 ≤ ‖conjEps2D ε u - pantsHoleNeg‖ := by
      rw [conjEps2D_sub_xAxis u pantsHoleNeg (by simp [pantsHoleNeg]), conjEps2D_norm_eq hε]; exact hz.2.1
    have hd_pos : 3 / 10 ≤ ‖conjEps2D ε u - pantsHolePos32‖ := by
      rw [conjEps2D_sub_xAxis u pantsHolePos32 (by simp [pantsHolePos32]), conjEps2D_norm_eq hε]; exact hz.2.2.1
    have hylo : 1 / 2 ≤ ‖pants2D u‖ := by
      dsimp only [pants2D]; rw [norm_neg]; exact (mobiusPants2D_norm_ge_half_iff hcu_nz).mpr hd_neg
    have hyhi : ‖pants2D u‖ ≤ 3 / 2 := by
      dsimp only [pants2D]; rw [norm_neg]; exact (mobiusPants2D_norm_le_three_halves_iff hcu_nz).mpr hd_pos
    have hydist : ‖pants2D u - torusBaseE0‖ = 1 / (4 * ‖u‖) := by
      have hneg : pants2D u - torusBaseE0 = -(mobiusPants2D (conjEps2D ε u) - torusAntiE0) := by
        ext i; fin_cases i
        · simp [pants2D, torusBaseE0, torusAntiE0]; ring
        · simp [pants2D, torusBaseE0, torusAntiE0]
      rw [hneg, norm_neg, mobiusPants2D_dist_anti hcu_nz, conjEps2D_norm_eq hε]
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_nz
    have h920 : 9 / 20 ≤ ‖pants2D u - torusBaseE0‖ := by
      rw [hydist, show (9 / 20 : ℝ) = 1 / (4 * (5 / 9)) by norm_num]
      exact one_div_le_one_div_of_le (by positivity) (by linarith [hz.1])
    have h920_lt : ‖u‖ < 5 / 9 → 9 / 20 < ‖pants2D u - torusBaseE0‖ := fun hlt => by
      rw [hydist, show (9 / 20 : ℝ) = 1 / (4 * (5 / 9)) by norm_num]
      exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hz_Up : z ∈ U_pants := ⟨hu_nz, by
      change 1 / 4 < ‖(euc4ToEuc2Prod (pants4D z)).1‖ ∧ ‖(euc4ToEuc2Prod (pants4D z)).1‖ < 7 / 4 ∧
        ‖(euc4ToEuc2Prod (pants4D z)).2‖ < 3 / 2
      simp only [pants4D, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact ⟨by linarith, by linarith, by linarith [hz.2.2.2]⟩⟩
    let y := pants2D u
    have hy_pos : 0 < ‖y‖ := by linarith
    have hθ1 : ‖‖y‖⁻¹ • y‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']
    have hs_le : |‖y‖ - 1| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    have hφ1 : ‖chordS1 (‖y‖ - 1)‖ = 1 := norm_chordS1 hs_le
    have hFp_val : F_pants z = torusThickMap (‖y‖⁻¹ • y) (chordS1 (‖y‖ - 1)) (euc4ToEuc2Prod z).2 := by
      dsimp only [F_pants, Function.comp_apply, torusPolar4D, pants4D, y]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hθ_sq : ‖‖y‖⁻¹ • y - torusBaseE0‖ ^ 2 = 2 - 2 * y 0 / ‖y‖ := by
      rw [euc2_norm_sq_expand]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, torusBaseE0, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_zero]
      have hs := euc2_norm_sq_expand y
      field_simp [hy_pos.ne']; nlinarith only [hs]
    have hsum_id : (‖y‖ - 1) ^ 2 + ‖y‖ * ‖‖y‖⁻¹ • y - torusBaseE0‖ ^ 2 = ‖y - torusBaseE0‖ ^ 2 := by
      rw [hθ_sq, euc2_norm_sq_expand]
      simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
      have hs := euc2_norm_sq_expand y
      field_simp [hy_pos.ne']; nlinarith only [hs]
    have hsum_gt : 1 / 16 < ‖‖y‖⁻¹ • y - torusBaseE0‖ ^ 2 + ‖chordS1 (‖y‖ - 1) - torusBaseE0‖ ^ 2 := by
      rw [norm_sq_chordS1_sub_e0 hs_le]
      have hbd : ‖y - torusBaseE0‖ ^ 2 ≤ (3 / 2 : ℝ) * ((‖y‖ - 1) ^ 2 + ‖‖y‖⁻¹ • y - torusBaseE0‖ ^ 2) := by
        rw [← hsum_id]; nlinarith [sq_nonneg (‖y‖ - 1), sq_nonneg ‖‖y‖⁻¹ • y - torusBaseE0‖]
      nlinarith [h920, hbd]
    have hFp_tor : F_pants z ∈ modelPuncturedTorus4D := by
      refine ⟨((⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.mpr hθ1⟩,
        ⟨chordS1 (‖y‖ - 1), mem_sphere_zero_iff_norm.mpr hφ1⟩),
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.2.2⟩), ⟨hsum_gt.le, mem_univ _⟩, hFp_val.symm⟩
    have hFp_dom : F_pants z ∈ torusThickOpenDom := modelPuncturedTorus4D_subset_openDom hFp_tor
    have hinv := torusThickInv_leftInverse hθ1 hφ1 hz.2.2.2
    have hphi78 : 7 / 8 ≤ (torusThickInvPhi (F_pants z)) 0 := by
      rw [hFp_val, hinv.2.1]; simp only [chordS1, Matrix.cons_val_zero]
      have hsq : (‖y‖ - 1) ^ 2 ≤ 1 / 4 := by nlinarith
      linarith
    have hgt16 : 1 / 16 < ‖torusThickInvTheta (F_pants z) - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi (F_pants z) - torusBaseE0‖ ^ 2 := by
      rw [hFp_val, hinv.1, hinv.2.1]; exact hsum_gt
    exact ⟨hu_nz, hylo, hyhi, h920, h920_lt, hz_Up, hFp_tor, hFp_dom, hphi78, hgt16⟩
  -- Step 2: Seam-glue `F_pants ∘ pow7UInv4D` and `F_col ∘ pow7UInv4D` along `‖w.1‖ = 1` in `Euc4`!
  have hKpants_cpt : IsCompact K_pants := by
    have hcl : IsClosed K_pants :=
      (isClosed_le (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
        ((isClosed_le continuous_const ((euc4FstCLM.continuous.sub continuous_const).norm)).inter
          ((isClosed_le continuous_const ((euc4FstCLM.continuous.sub continuous_const).norm)).inter
            (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const)))
    have hbd : Bornology.IsBounded K_pants :=
      (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 2)).subset fun z hz => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
            EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [euc4ToEuc2Prod]; ring
        nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2, hz.1, hz.2.2.2]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  let K_in : Set Euc4 := pow7U4D '' K_pants
  let U_in : Set Euc4 := {w : Euc4 | 0 < ‖(euc4ToEuc2Prod w).1‖} ∩ pow7UInv4D ⁻¹' U_pants
  let U_out : Set Euc4 := {w : Euc4 | 0 < ‖(euc4ToEuc2Prod w).1‖} ∩ pow7UInv4D ⁻¹' U_col
  let F_in : Euc4 → Euc4 := F_pants ∘ pow7UInv4D
  let F_out : Euc4 → Euc4 := F_col ∘ pow7UInv4D
  have hpos_open : IsOpen {w : Euc4 | 0 < ‖(euc4ToEuc2Prod w).1‖} :=
    isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
  have hUin_open : IsOpen U_in := contDiffOn_pow7UInv4D.continuousOn.isOpen_inter_preimage hpos_open hUpants_open
  have hUout_open : IsOpen U_out := contDiffOn_pow7UInv4D.continuousOn.isOpen_inter_preimage hpos_open hUcol_open
  have hKin_cpt : IsCompact K_in := hKpants_cpt.image contDiff_pow7U4D.continuous
  have hKin_sub : K_in ⊆ U_in := by
    rintro _ ⟨z, hz, rfl⟩
    have hp := hKpants_props z hz
    have hzn : 0 < ‖(euc4ToEuc2Prod z).1‖ := norm_pos_iff.mpr hp.1
    exact ⟨by change 0 < ‖(euc4ToEuc2Prod (pow7U4D z)).1‖; rw [pow7U4D_norm]; positivity,
      by change pow7UInv4D (pow7U4D z) ∈ U_pants; rw [pow7U4D_leftInv hzn]; exact hp.2.2.2.2.2.1⟩
  have hKin_le1 : ∀ w ∈ K_in, ‖(euc4ToEuc2Prod w).1‖ ≤ 1 := by
    rintro _ ⟨z, hz, rfl⟩
    rw [pow7U4D_norm]
    have h1 : (9 / 5 : ℝ) * ‖(euc4ToEuc2Prod z).1‖ ≤ 1 := by linarith [hz.1]
    exact pow_le_one₀ (by positivity) h1
  have hKin_v : ∀ w ∈ K_in, ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by
    rintro _ ⟨z, hz, rfl⟩
    unfold pow7U4D; dsimp only; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hz.2.2.2
  have hKin_collar : {w : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod w).2‖ ≤ 1} ⊆ K_in := fun w hw => by
    have hwpos : 0 < ‖(euc4ToEuc2Prod w).1‖ := by linarith [hw.1]
    let z := pow7UInv4D w
    have hzn := pow7UInv4D_norm hwpos
    have hzv : (euc4ToEuc2Prod z).2 = (euc4ToEuc2Prod w).2 := by
      dsimp only [z, pow7UInv4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hrp_le1 : ‖(euc4ToEuc2Prod w).1‖ ^ (1 / 7 : ℝ) ≤ 1 :=
      Real.rpow_le_one hwpos.le hw.2.1 (by norm_num)
    have hrp_gt : 9 / 10 < ‖(euc4ToEuc2Prod w).1‖ ^ (1 / 7 : ℝ) := by
      have h7 : ((9 / 10 : ℝ) ^ (7 : ℕ)) < ‖(euc4ToEuc2Prod w).1‖ := by
        have : (9 / 10 : ℝ) ^ (7 : ℕ) < 1 / 2 := by norm_num
        linarith [hw.1]
      have hlt := Real.rpow_lt_rpow (by positivity) h7 (by norm_num : (0 : ℝ) < 1 / 7)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((7 : ℕ) : ℝ) * (1 / 7) = 1 by norm_num,
        Real.rpow_one] at hlt
    have hzn_gt : 1 / 2 < ‖(euc4ToEuc2Prod z).1‖ := by rw [hzn]; linarith
    have hzn_le : ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 9 := by rw [hzn]; linarith
    have hn_neg : ‖pantsHoleNeg‖ = 1 / 3 := by
      have hsq : ‖pantsHoleNeg‖ ^ 2 = (1 / 3 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsHoleNeg]
      nlinarith [norm_nonneg pantsHoleNeg]
    have hn_pos : ‖pantsHolePos32‖ = 1 / 5 := by
      have hsq : ‖pantsHolePos32‖ ^ 2 = (1 / 5 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsHolePos32]
      nlinarith [norm_nonneg pantsHolePos32]
    have hz_in : z ∈ K_pants :=
      ⟨hzn_le,
       by linarith [norm_sub_norm_le (euc4ToEuc2Prod z).1 pantsHoleNeg, hn_neg],
       by linarith [norm_sub_norm_le (euc4ToEuc2Prod z).1 pantsHolePos32, hn_pos],
       by rw [hzv]; exact hw.2.2⟩
    exact ⟨z, hz_in, pow7U4D_rightInv hwpos⟩
  have hOut_col_mem : ∀ w : Euc4, 1 ≤ ‖(euc4ToEuc2Prod w).1‖ → ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 2 →
      ‖(euc4ToEuc2Prod w).2‖ ≤ 1 →
      5 / 9 ≤ ‖(euc4ToEuc2Prod (pow7UInv4D w)).1‖ ∧ ‖(euc4ToEuc2Prod (pow7UInv4D w)).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod (pow7UInv4D w)).2‖ ≤ 1 := fun w hw1 hw2 hwv => by
    have hwpos : 0 < ‖(euc4ToEuc2Prod w).1‖ := by linarith
    have hzn := pow7UInv4D_norm hwpos
    have hzv : (euc4ToEuc2Prod (pow7UInv4D w)).2 = (euc4ToEuc2Prod w).2 := by
      unfold pow7UInv4D; dsimp only; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hge1 : 1 ≤ ‖(euc4ToEuc2Prod w).1‖ ^ (1 / 7 : ℝ) := Real.one_le_rpow hw1 (by norm_num)
    have hle32 : ‖(euc4ToEuc2Prod w).1‖ ^ (1 / 7 : ℝ) ≤ ‖(euc4ToEuc2Prod w).1‖ := by
      simpa using Real.rpow_le_rpow_of_exponent_le hw1 (by norm_num : (1 / 7 : ℝ) ≤ 1)
    exact ⟨by rw [hzn]; linarith, by rw [hzn]; linarith, by rw [hzv]; exact hwv⟩
  have hOut_sub : {w : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + 1 / 2 ∧
      ‖(euc4ToEuc2Prod w).2‖ ≤ 1} ⊆ U_out := fun w hw =>
    ⟨show 0 < ‖(euc4ToEuc2Prod w).1‖ by linarith [hw.1],
      hUcol_sub (hOut_col_mem w hw.1 (by linarith [hw.2.1]) hw.2.2)⟩
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out :=
    (hFcol_cd.comp (contDiffOn_pow7UInv4D.mono inter_subset_left) fun _ hw => hw.2).contMDiffOn
  have hFin_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_in U_in :=
    (hFpants_cd.comp (contDiffOn_pow7UInv4D.mono inter_subset_left) fun _ hw => hw.2).contMDiffOn
  have hFout_bij : ∀ w ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out w) ∘ F_out) w) := fun w hw => by
    change Function.Bijective (fderiv ℝ (F_col ∘ pow7UInv4D) w)
    rw [fderiv_comp w
      ((hFcol_cd.contDiffAt (hUcol_open.mem_nhds hw.2)).differentiableAt (by simp))
      ((contDiffOn_pow7UInv4D.contDiffAt (hpos_open.mem_nhds hw.1)).differentiableAt (by simp))]
    exact (hFcol_bij _ hw.2).comp (pow7UInv4D_bijective_fderiv hw.1)
  have hFin_bij : ∀ w ∈ U_in, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_in w) ∘ F_in) w) := fun w hw => by
    change Function.Bijective (fderiv ℝ (F_pants ∘ pow7UInv4D) w)
    rw [fderiv_comp w
      ((hFpants_cd.contDiffAt (hUpants_open.mem_nhds hw.2)).differentiableAt (by simp))
      ((contDiffOn_pow7UInv4D.contDiffAt (hpos_open.mem_nhds hw.1)).differentiableAt (by simp))]
    exact (hFpants_bij _ hw.2).comp (pow7UInv4D_bijective_fderiv hw.1)
  have hFout_inj : Set.InjOn F_out {w : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
      ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + 1 / 2 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} := fun w₁ hw₁ w₂ hw₂ hEq => by
    have h1 := hFcol_inj (hOut_col_mem w₁ hw₁.1 (by linarith [hw₁.2.1]) hw₁.2.2)
      (hOut_col_mem w₂ hw₂.1 (by linarith [hw₂.2.1]) hw₂.2.2) hEq
    have h2 := congrArg pow7U4D h1
    rwa [pow7U4D_rightInv (by linarith [hw₁.1]), pow7U4D_rightInv (by linarith [hw₂.1])] at h2
  have hFin_inj : Set.InjOn F_in K_in := fun w₁ hw₁ w₂ hw₂ hEq => by
    have h1 := hFpants_inj (hKin_sub hw₁).2 (hKin_sub hw₂).2 hEq
    have h2 := congrArg pow7U4D h1
    rwa [pow7U4D_rightInv (hKin_sub hw₁).1, pow7U4D_rightInv (hKin_sub hw₂).1] at h2
  have hAgree : ∀ w : Euc4, ‖(euc4ToEuc2Prod w).1‖ = 1 → ‖(euc4ToEuc2Prod w).2‖ ≤ 1 →
      F_in w = F_out w := fun w hw1 hwv => by
    have hzn : ‖(euc4ToEuc2Prod (pow7UInv4D w)).1‖ = 5 / 9 := by
      rw [pow7UInv4D_norm (by linarith), hw1, Real.one_rpow, mul_one]
    have hzv : ‖(euc4ToEuc2Prod (pow7UInv4D w)).2‖ ≤ 1 := by
      unfold pow7UInv4D; dsimp only; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hwv
    exact (hFcol_inner (pow7UInv4D w) hzn hzv).symm
  have hDisj : Disjoint (F_in '' (K_in ∩ {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < 1}))
      (F_out '' {w : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + 1 / 2 ∧
        ‖(euc4ToEuc2Prod w).2‖ ≤ 1}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w₁, ⟨⟨z₁, hz₁, rfl⟩, hlt1⟩, rfl⟩ ⟨w₂, hw₂, hEq⟩
    have hp1 := hKpants_props z₁ hz₁
    have hz1_pos : 0 < ‖(euc4ToEuc2Prod z₁).1‖ := norm_pos_iff.mpr hp1.1
    have hz1_lt : ‖(euc4ToEuc2Prod z₁).1‖ < 5 / 9 := by
      change ‖(euc4ToEuc2Prod (pow7U4D z₁)).1‖ < 1 at hlt1
      rw [pow7U4D_norm] at hlt1
      by_contra hge; push Not at hge
      have h1 : 1 ≤ ((9 / 5 : ℝ) * ‖(euc4ToEuc2Prod z₁).1‖) ^ (7 : ℕ) :=
        one_le_pow₀ (by linarith)
      linarith
    have hFin_eq : F_in (pow7U4D z₁) = F_pants z₁ := by
      dsimp only [F_in]; rw [Function.comp_apply, pow7U4D_leftInv hz1_pos]
    let z₂ := pow7UInv4D w₂
    have hz2_m := hOut_col_mem w₂ hw₂.1 (by linarith [hw₂.2.1]) hw₂.2.2
    obtain ⟨y₂, hy₂_le, -, hy₂_eq⟩ := hFcol_yz z₂ hz2_m.1 hz2_m.2.1 hz2_m.2.2
    have hy₂_pol : euc2ProdToEuc4 (y₂, (euc4ToEuc2Prod z₂).2) ∈ U_pol := by
      change 1 / 4 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (y₂, (euc4ToEuc2Prod z₂).2))).1‖ ∧
        ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (y₂, (euc4ToEuc2Prod z₂).2))).1‖ < 7 / 4 ∧
        ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (y₂, (euc4ToEuc2Prod z₂).2))).2‖ < 3 / 2
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      have h1 : 1 - ‖y₂‖ ≤ 9 / 20 := by
        have := norm_sub_norm_le torusBaseE0 y₂
        rw [norm_torusBaseE0, norm_sub_rev] at this; linarith
      have h2 : ‖y₂‖ - 1 ≤ 9 / 20 := by
        have := norm_sub_norm_le y₂ torusBaseE0
        rw [norm_torusBaseE0] at this; linarith
      exact ⟨by linarith, by linarith, by linarith [hz2_m.2.2]⟩
    have hEq' : torusPolar4D (euc2ProdToEuc4 (y₂, (euc4ToEuc2Prod z₂).2)) = torusPolar4D (pants4D z₁) := by
      rw [← hy₂_eq]; exact hEq.trans hFin_eq
    have hinv_eq : euc2ProdToEuc4 (y₂, (euc4ToEuc2Prod z₂).2) = pants4D z₁ := by
      rw [← hpol_leftInv _ hy₂_pol, ← hpol_leftInv _ hp1.2.2.2.2.2.1.2, hEq']
    have hy_eq : y₂ = pants2D (euc4ToEuc2Prod z₁).1 := by
      have hpr := congrArg (fun x => (euc4ToEuc2Prod x).1) hinv_eq
      simpa only [pants4D, euc4ToEuc2Prod_euc2ProdToEuc4] using hpr
    have hlt := hp1.2.2.2.2.1 hz1_lt
    rw [← hy_eq] at hlt; linarith
  -- Open separating neighborhood `V_59 ⊆ Euc4` around the seam `F_col '' {‖u‖ = 5/9, ‖v‖ ≤ 1}`!
  let K_base_M : Set M := S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)
  have hKbase_closed : IsClosed K_base_M := by
    have hP_cpt : IsCompact (puncturedDiscBase S.toThickened.genus S.genus_pos) :=
      (isClosed_puncturedDiscBase S.toThickened.genus S.genus_pos).isCompact
    have hE_cpt : IsCompact (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) :=
      hP_cpt.image isEmbedding_handleToEuc4.continuous
    exact (hE_cpt.image_of_continuousOn
      ((S.contMDiffOn_baseMap).continuousOn.mono S.base_subset_dom)).isClosed
  let K_outer_col : Set Euc4 := F_col '' {z : Euc4 | 29 / 50 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
    ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKouter_closed : IsClosed K_outer_col := by
    let A : Set Euc4 := {z : Euc4 | 29 / 50 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
    have hA_cpt : IsCompact A := by
      have hcl : IsClosed A :=
        (isClosed_le continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
          ((isClosed_le (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
            (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
      have hbd : Bornology.IsBounded A :=
        (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 2)).subset fun z hz => by
          rw [mem_closedBall_zero_iff]
          have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
              EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp [euc4ToEuc2Prod]; ring
          nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2, hz.2.1, hz.2.2]
      exact Metric.isCompact_of_isClosed_isBounded hcl hbd
    exact (hA_cpt.image_of_continuousOn
      (hFcol_cd.continuousOn.mono (by exact fun z hz => hUcol_sub ⟨by linarith [hz.1], hz.2.1, hz.2.2⟩))).isClosed
  let V_59 : Set Euc4 :=
    (W_tor ∩ (S.torusMap j ⁻¹' (V_amb ∩ K_base_Mᶜ))) ∩
      (torusThickOpenDom ∩ {w : Euc4 | 7 / 8 < (torusThickInvPhi w) 0}) ∩ K_outer_colᶜ
  have hV59_open : IsOpen V_59 := by
    have h1 : IsOpen (W_tor ∩ (S.torusMap j ⁻¹' (V_amb ∩ K_base_Mᶜ))) :=
      ((S.contMDiffOn_torusMap j).continuousOn.mono hW_sub_dom).isOpen_inter_preimage
        hWtor_open (hVamb_open.inter hKbase_closed.isOpen_compl)
    have hcont : ContinuousOn (fun w : Euc4 => (torusThickInvPhi w) 0) torusThickOpenDom :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn
        ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
    have h2 : IsOpen (torusThickOpenDom ∩ {w : Euc4 | 7 / 8 < (torusThickInvPhi w) 0}) :=
      hcont.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Ioi (a := (7 / 8 : ℝ)))
    exact (h1.inter h2).inter hKouter_closed.isOpen_compl
  have hSeam_in_V : F_out '' {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ = 1 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} ⊆ V_59 := by
    rintro _ ⟨w, hw, rfl⟩
    let z := pow7UInv4D w
    have hzn : ‖(euc4ToEuc2Prod z).1‖ = 5 / 9 := by
      dsimp only [z]; rw [pow7UInv4D_norm (by linarith [hw.1]), hw.1, Real.one_rpow, mul_one]
    have hzv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := by
      dsimp only [z, pow7UInv4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hw.2
    have htor := hFcol_tor z hzn.ge (by linarith) hzv
    have hpunct := hFcol_punct_gt z hzn.ge (by linarith) hzv
    obtain ⟨y_z, hyz_le, -, hyz_eq⟩ := hFcol_yz z hzn.ge (by linarith) hzv
    have hphi_gt : 7 / 8 < (torusThickInvPhi (F_col z)) 0 := by
      have h1 : 1 - ‖y_z‖ ≤ 9 / 20 := by
        have := norm_sub_norm_le torusBaseE0 y_z
        rw [norm_torusBaseE0, norm_sub_rev] at this; linarith
      have h2 : ‖y_z‖ - 1 ≤ 9 / 20 := by
        have := norm_sub_norm_le y_z torusBaseE0
        rw [norm_torusBaseE0] at this; linarith
      have hy_pos : 0 < ‖y_z‖ := by linarith
      have hθ1 : ‖‖y_z‖⁻¹ • y_z‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']
      have hφ1 : ‖chordS1 (‖y_z‖ - 1)‖ = 1 := norm_chordS1 (abs_le.mpr ⟨by linarith, by linarith⟩)
      have hval : F_col z = torusThickMap (‖y_z‖⁻¹ • y_z) (chordS1 (‖y_z‖ - 1)) (euc4ToEuc2Prod z).2 := by
        rw [hyz_eq]; unfold torusPolar4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hval, (torusThickInv_leftInverse hθ1 hφ1 hzv).2.1]
      simp only [chordS1, Matrix.cons_val_zero]
      have habs : |‖y_z‖ - 1| ≤ 9 / 20 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hsq : (‖y_z‖ - 1) ^ 2 ≤ (9 / 20 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [habs, abs_nonneg (‖y_z‖ - 1)]
      linarith
    have htheta_pos : 0 < (torusThickInvTheta (F_col z)) 0 := by
      have h1 : 1 - ‖y_z‖ ≤ 9 / 20 := by
        have := norm_sub_norm_le torusBaseE0 y_z
        rw [norm_torusBaseE0, norm_sub_rev] at this; linarith
      have hy_pos : 0 < ‖y_z‖ := by linarith
      have hθ1 : ‖‖y_z‖⁻¹ • y_z‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']
      have h2 : ‖y_z‖ - 1 ≤ 9 / 20 := by
        have := norm_sub_norm_le y_z torusBaseE0
        rw [norm_torusBaseE0] at this; linarith
      have hφ1 : ‖chordS1 (‖y_z‖ - 1)‖ = 1 := norm_chordS1 (abs_le.mpr ⟨by linarith, by linarith⟩)
      have hval : F_col z = torusThickMap (‖y_z‖⁻¹ • y_z) (chordS1 (‖y_z‖ - 1)) (euc4ToEuc2Prod z).2 := by
        rw [hyz_eq]; unfold torusPolar4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hval, (torusThickInv_leftInverse hθ1 hφ1 hzv).1, PiLp.smul_apply, smul_eq_mul]
      have hy0_pos : 0 < y_z 0 := by
        have hcoord := PiLp.norm_apply_le (y_z - torusBaseE0) (0 : Fin 2)
        rw [Real.norm_eq_abs, PiLp.sub_apply] at hcoord
        simp only [torusBaseE0, Matrix.cons_val_zero] at hcoord
        linarith [(abs_le.mp (hcoord.trans hyz_le)).1]
      exact mul_pos (inv_pos.mpr hy_pos) hy0_pos
    have hnot_outer : F_col z ∉ K_outer_col := by
      rintro ⟨z', hz', hEq⟩
      have hzeq := hFcol_inj ⟨by linarith [hz'.1], hz'.2.1, hz'.2.2⟩ ⟨hzn.ge, by linarith, hzv⟩ hEq
      rw [hzeq] at hz'; linarith [hz'.1]
    exact ⟨⟨⟨htor_sub_W htor, hVamb_tor ⟨F_col z, ⟨htor, hpunct.1, htheta_pos, hphi_gt⟩, rfl⟩,
      torusMap_not_mem_base_of_punct_gt S j htor hpunct.2⟩,
      hpunct.1, hphi_gt⟩, hnot_outer⟩
  obtain ⟨δ, W, F_glue, hδ0, hδ8, hW_open, _, hW_sub, hF_cd, hF_bij, hF_in, hF_out, hF_V, hF_outer_img, hF_inj⟩ :=
    glueSmooth4DAlongSeamWithInner_injOn (r_in := 1 / 2) (ε₀ := 1 / 2) (ρ := 1)
      le_rfl (by norm_num) le_rfl zero_lt_one le_rfl
      hUout_open hUin_open hV59_open hKin_cpt hKin_sub hKin_le1 hKin_v hKin_collar
      hOut_sub hFout_cd hFout_bij hFout_inj hFin_cd hFin_bij hFin_inj hAgree hDisj hSeam_in_V
  -- Step 3: Patch `F_base z := if ‖z.1‖ < 29/50 then F_glue (pow7U4D z) else F_col z`!
  let F_base : Euc4 → Euc4 := fun z =>
    if ‖(euc4ToEuc2Prod z).1‖ < 29 / 50 then F_glue (pow7U4D z) else F_col z
  let U1 : Set Euc4 := ({z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖} ∩
    {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 29 / 50}) ∩ pow7U4D ⁻¹' W
  let U2 : Set Euc4 := ({z : Euc4 | 23 / 40 < ‖(euc4ToEuc2Prod z).1‖} ∩ pow7U4D ⁻¹' W) ∩ U_col
  let U3 : Set Euc4 := {z : Euc4 | 29 / 50 < ‖(euc4ToEuc2Prod z).1‖} ∩ U_col
  let U_base : Set Euc4 := (U1 ∪ U2) ∪ U3
  have h2340_pow : (5 / 4 : ℝ) < ((9 / 5 : ℝ) * (23 / 40)) ^ (7 : ℕ) := by norm_num
  have h2950_pow : ((9 / 5 : ℝ) * (29 / 50)) ^ (7 : ℕ) < 3 / 2 := by norm_num
  have hU1_open : IsOpen U1 :=
    (hpos_open.inter (isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const)).inter
      (hW_open.preimage contDiff_pow7U4D.continuous)
  have hU2_open : IsOpen U2 :=
    ((isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
      (hW_open.preimage contDiff_pow7U4D.continuous)).inter hUcol_open
  have hU3_open : IsOpen U3 :=
    (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter hUcol_open
  have hUbase_open : IsOpen U_base := (hU1_open.union hU2_open).union hU3_open
  have hFbase_U1 : ∀ z ∈ U1, F_base z = F_glue (pow7U4D z) := fun z hz => by
    dsimp only [F_base]; simp only [show ‖(euc4ToEuc2Prod z).1‖ < 29 / 50 from hz.1.2, ↓reduceIte]
  have hFbase_U2 : ∀ z ∈ U2, F_base z = F_col z := fun z hz => by
    dsimp only [F_base]
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < 29 / 50
    · simp only [hlt, ↓reduceIte]
      have hge54 : 1 + 1 / 2 / 2 ≤ ‖(euc4ToEuc2Prod (pow7U4D z)).1‖ := by
        rw [pow7U4D_norm]
        have h1 : ((9 / 5 : ℝ) * (23 / 40)) ^ (7 : ℕ) ≤ ((9 / 5 : ℝ) * ‖(euc4ToEuc2Prod z).1‖) ^ (7 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) (by linarith [show 23 / 40 < ‖(euc4ToEuc2Prod z).1‖ from hz.1.1]) 7
        linarith [h2340_pow]
      rw [hF_out (pow7U4D z) hz.1.2 hge54]
      dsimp only [F_out]; rw [Function.comp_apply, pow7U4D_leftInv (by linarith [show 23 / 40 < ‖(euc4ToEuc2Prod z).1‖ from hz.1.1])]
    · simp only [hlt, ↓reduceIte]
  have hFbase_U3 : ∀ z ∈ U3, F_base z = F_col z := fun z hz => by
    dsimp only [F_base]
    have hnot : ¬‖(euc4ToEuc2Prod z).1‖ < 29 / 50 := by linarith [show 29 / 50 < ‖(euc4ToEuc2Prod z).1‖ from hz.1]
    simp only [hnot, ↓reduceIte]
  have hPpants_nz : ∀ z ∈ handleToEuc4 '' P_pants, 0 < ‖(euc4ToEuc2Prod z).1‖ := by
    rintro _ ⟨p, hp, rfl⟩
    have hnz : (p.1 : Euc2) ≠ 0 := mobiusPants2D_ne_zero_of_outside_pos32 (by linarith [hp.2])
    simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using norm_pos_iff.mpr hnz
  have hPpants_pow_mem : ∀ z ∈ handleToEuc4 '' P_pants, ‖(euc4ToEuc2Prod z).1‖ ≤ 29 / 50 →
      pow7U4D z ∈ K_in ∪ {w : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + 1 / 2 ∧
        ‖(euc4ToEuc2Prod w).2‖ ≤ 1} := by
    rintro _ ⟨p, hp, rfl⟩ hle
    have hpv : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
      simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    by_cases h59 : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ 5 / 9
    · left
      exact ⟨handleToEuc4 p, ⟨h59,
        by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp.1,
        by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp.2, hpv⟩, rfl⟩
    · push Not at h59
      right
      refine ⟨?_, ?_, ?_⟩
      · rw [pow7U4D_norm]; exact one_le_pow₀ (by linarith)
      · rw [pow7U4D_norm]
        have h1 : ((9 / 5 : ℝ) * ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖) ^ (7 : ℕ) ≤
            ((9 / 5 : ℝ) * (29 / 50)) ^ (7 : ℕ) := pow_le_pow_left₀ (by positivity) (by linarith) 7
        linarith [h2950_pow]
      · unfold pow7U4D; dsimp only; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hpv
  have hPpants_sub : handleToEuc4 '' P_pants ⊆ U_base := by
    rintro z ⟨p, hp, rfl⟩
    have hpu : ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ 1 := by
      simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hpv : ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1 := by
      simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    rcases lt_trichotomy ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ (29 / 50) with hlt | heq | hgt
    · exact Or.inl (Or.inl ⟨⟨hPpants_nz _ ⟨p, hp, rfl⟩, hlt⟩, hW_sub (hPpants_pow_mem _ ⟨p, hp, rfl⟩ hlt.le)⟩)
    · exact Or.inl (Or.inr ⟨⟨show 23 / 40 < ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ by linarith,
        hW_sub (hPpants_pow_mem _ ⟨p, hp, rfl⟩ heq.le)⟩, hUcol_sub ⟨by linarith, hpu, hpv⟩⟩)
    · exact Or.inr ⟨hgt, hUcol_sub ⟨by linarith, hpu, hpv⟩⟩
  have hFbase_cd : ContDiffOn ℝ ∞ F_base U_base := fun z hz => by
    rcases hz with (hz1 | hz2) | hz3
    · have h1 : ContDiffAt ℝ ∞ (F_glue ∘ pow7U4D) z :=
        (contMDiffAt_iff_contDiffAt.mp (hF_cd.contMDiffAt (hW_open.mem_nhds hz1.2))).comp z
          contDiff_pow7U4D.contDiffAt
      exact (h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hU1_open.mem_nhds hz1) hFbase_U1)).contDiffWithinAt
    · have h1 : ContDiffAt ℝ ∞ F_col z := hFcol_cd.contDiffAt (hUcol_open.mem_nhds hz2.2)
      exact (h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hU2_open.mem_nhds hz2) hFbase_U2)).contDiffWithinAt
    · have h1 : ContDiffAt ℝ ∞ F_col z := hFcol_cd.contDiffAt (hUcol_open.mem_nhds hz3.2)
      exact (h1.congr_of_eventuallyEq (Filter.eventually_of_mem (hU3_open.mem_nhds hz3) hFbase_U3)).contDiffWithinAt
  have hFbase_bij : ∀ z ∈ U_base, Function.Bijective (fderiv ℝ F_base z) := fun z hz => by
    rcases hz with (hz1 | hz2) | hz3
    · have hev : F_base =ᶠ[𝓝 z] (F_glue ∘ pow7U4D) :=
        Filter.eventually_of_mem (hU1_open.mem_nhds hz1) hFbase_U1
      rw [hev.fderiv_eq]
      rw [fderiv_comp z
        ((contMDiffAt_iff_contDiffAt.mp (hF_cd.contMDiffAt (hW_open.mem_nhds hz1.2))).differentiableAt (by simp))
        (contDiff_pow7U4D.differentiable (by simp) z)]
      exact (hF_bij (pow7U4D z) hz1.2).comp (pow7U4D_bijective_fderiv hz1.1.1)
    · have hev : F_base =ᶠ[𝓝 z] F_col := Filter.eventually_of_mem (hU2_open.mem_nhds hz2) hFbase_U2
      rw [hev.fderiv_eq]; exact hFcol_bij z hz2.2
    · have hev : F_base =ᶠ[𝓝 z] F_col := Filter.eventually_of_mem (hU3_open.mem_nhds hz3) hFbase_U3
      rw [hev.fderiv_eq]; exact hFcol_bij z hz3.2
  -- Helper: `F_col z` satisfies `W_tor`, `torusThickOpenDom`, `7/8 ≤ (torusThickInvPhi) 0`!
  have hFcol_phi78 : ∀ z : Euc4, 5 / 9 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_col z ∈ W_tor ∧ F_col z ∈ torusThickOpenDom ∧ 7 / 8 ≤ (torusThickInvPhi (F_col z)) 0 := fun z h1 h2 hv => by
    have htor := hFcol_tor z h1 h2 hv
    obtain ⟨y_z, hyz_le, -, hyz_eq⟩ := hFcol_yz z h1 h2 hv
    have h1' : 1 - ‖y_z‖ ≤ 9 / 20 := by
      have := norm_sub_norm_le torusBaseE0 y_z; rw [norm_torusBaseE0, norm_sub_rev] at this; linarith
    have h2' : ‖y_z‖ - 1 ≤ 9 / 20 := by
      have := norm_sub_norm_le y_z torusBaseE0; rw [norm_torusBaseE0] at this; linarith
    have hy_pos : 0 < ‖y_z‖ := by linarith
    have hθ1 : ‖‖y_z‖⁻¹ • y_z‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']
    have hφ1 : ‖chordS1 (‖y_z‖ - 1)‖ = 1 := norm_chordS1 (abs_le.mpr ⟨by linarith, by linarith⟩)
    have hval : F_col z = torusThickMap (‖y_z‖⁻¹ • y_z) (chordS1 (‖y_z‖ - 1)) (euc4ToEuc2Prod z).2 := by
      rw [hyz_eq]; unfold torusPolar4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨htor_sub_W htor, modelPuncturedTorus4D_subset_openDom htor, ?_⟩
    rw [hval, (torusThickInv_leftInverse hθ1 hφ1 hv).2.1]
    simp only [chordS1, Matrix.cons_val_zero]
    have habs : |‖y_z‖ - 1| ≤ 9 / 20 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : (‖y_z‖ - 1) ^ 2 ≤ (9 / 20 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [habs, abs_nonneg (‖y_z‖ - 1)]
    linarith
  -- Step 4: Global injectivity `Set.InjOn F_base (handleToEuc4 '' P_pants)`!
  have hcross_ne : ∀ z₁ ∈ handleToEuc4 '' P_pants, ∀ z₂ ∈ handleToEuc4 '' P_pants,
      ‖(euc4ToEuc2Prod z₁).1‖ < 29 / 50 → 29 / 50 ≤ ‖(euc4ToEuc2Prod z₂).1‖ →
      F_base z₁ ≠ F_base z₂ := fun z₁ hz₁ z₂ hz₂ h1lt h2ge hEq => by
    rcases hz₁ with ⟨p₁, hp₁, rfl⟩; rcases hz₂ with ⟨p₂, hp₂, rfl⟩
    have hp1v : ‖(euc4ToEuc2Prod (handleToEuc4 p₁)).2‖ ≤ 1 := by
      simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p₁.2.2
    have hp2u : ‖(euc4ToEuc2Prod (handleToEuc4 p₂)).1‖ ≤ 1 := by
      simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p₂.1.2
    have hp2v : ‖(euc4ToEuc2Prod (handleToEuc4 p₂)).2‖ ≤ 1 := by
      simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p₂.2.2
    dsimp only [F_base] at hEq
    simp only [h1lt, not_lt.mpr h2ge, ↓reduceIte] at hEq
    let w₁ := pow7U4D (handleToEuc4 p₁)
    have hw1_mem := hPpants_pow_mem _ ⟨p₁, hp₁, rfl⟩ h1lt.le
    have hw1_W : w₁ ∈ W := hW_sub hw1_mem
    have hw1_v : ‖(euc4ToEuc2Prod w₁).2‖ ≤ 1 := by
      dsimp only [w₁, pow7U4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hp1v
    by_cases hA : ‖(euc4ToEuc2Prod w₁).1‖ ≤ 1 - δ
    · rw [hF_in w₁ hw1_W hA] at hEq
      have hz1_pos : 0 < ‖(euc4ToEuc2Prod (handleToEuc4 p₁)).1‖ := hPpants_nz _ ⟨p₁, hp₁, rfl⟩
      have h59 : ‖(euc4ToEuc2Prod (handleToEuc4 p₁)).1‖ < 5 / 9 := by
        by_contra hge; push Not at hge
        have h1 : 1 ≤ ‖(euc4ToEuc2Prod w₁).1‖ := by dsimp only [w₁]; rw [pow7U4D_norm]; exact one_le_pow₀ (by linarith)
        linarith
      have hz1_K : handleToEuc4 p₁ ∈ K_pants := ⟨h59.le,
        by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp₁.1,
        by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp₁.2, hp1v⟩
      have hp1_props := hKpants_props _ hz1_K
      have hFin_eq : F_in w₁ = F_pants (handleToEuc4 p₁) := by
        dsimp only [F_in, w₁]; rw [Function.comp_apply, pow7U4D_leftInv hz1_pos]
      rw [hFin_eq] at hEq
      obtain ⟨y₂, hy₂_le, -, hy₂_eq⟩ := hFcol_yz (handleToEuc4 p₂) (by linarith) hp2u hp2v
      have hy₂_pol : euc2ProdToEuc4 (y₂, (euc4ToEuc2Prod (handleToEuc4 p₂)).2) ∈ U_pol := by
        change 1 / 4 < ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (y₂, _))).1‖ ∧
          ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (y₂, _))).1‖ < 7 / 4 ∧
          ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (y₂, _))).2‖ < 3 / 2
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        have h1' : 1 - ‖y₂‖ ≤ 9 / 20 := by
          have := norm_sub_norm_le torusBaseE0 y₂; rw [norm_torusBaseE0, norm_sub_rev] at this; linarith
        have h2' : ‖y₂‖ - 1 ≤ 9 / 20 := by
          have := norm_sub_norm_le y₂ torusBaseE0; rw [norm_torusBaseE0] at this; linarith
        exact ⟨by linarith, by linarith, by linarith⟩
      have hinv_eq : pants4D (handleToEuc4 p₁) = euc2ProdToEuc4 (y₂, (euc4ToEuc2Prod (handleToEuc4 p₂)).2) := by
        rw [← hpol_leftInv _ hp1_props.2.2.2.2.2.1.2, ← hpol_leftInv _ hy₂_pol]
        exact congrArg torusPolarInv4D (hEq.trans hy₂_eq)
      have hy_eq : pants2D (euc4ToEuc2Prod (handleToEuc4 p₁)).1 = y₂ := by
        have hpr := congrArg (fun x => (euc4ToEuc2Prod x).1) hinv_eq
        simpa only [pants4D, euc4ToEuc2Prod_euc2ProdToEuc4] using hpr
      have hlt := hp1_props.2.2.2.2.1 h59
      rw [hy_eq] at hlt; linarith
    · push Not at hA
      by_cases hB : ‖(euc4ToEuc2Prod w₁).1‖ ≤ 1
      · have hV := hF_V w₁ hA.le hB hw1_v
        exact hV.2 (hEq ▸ ⟨handleToEuc4 p₂, ⟨h2ge, hp2u, hp2v⟩, rfl⟩)
      · push Not at hB
        have hw1_le32 : ‖(euc4ToEuc2Prod w₁).1‖ ≤ 1 + 1 / 2 := by
          dsimp only [w₁]; rw [pow7U4D_norm]
          have h1 : ((9 / 5 : ℝ) * ‖(euc4ToEuc2Prod (handleToEuc4 p₁)).1‖) ^ (7 : ℕ) ≤
              ((9 / 5 : ℝ) * (29 / 50)) ^ (7 : ℕ) := pow_le_pow_left₀ (by positivity) (by linarith) 7
          linarith [h2950_pow]
        rcases hF_outer_img w₁ hB.le hw1_le32 hw1_v with ⟨w', hw', hOutEq⟩
        have hz'_m := hOut_col_mem w' hw'.1 (by linarith [hw'.2.1]) hw'.2.2
        have hzeq := hFcol_inj hz'_m ⟨by linarith, hp2u, hp2v⟩ (hOutEq.trans hEq)
        have hlt_z' : ‖(euc4ToEuc2Prod (pow7UInv4D w')).1‖ < 29 / 50 := by
          by_contra hge; push Not at hge
          have hw'_gt54 : 1 + 1 / 2 / 2 ≤ ‖(euc4ToEuc2Prod w').1‖ := by
            have hpw : w' = pow7U4D (pow7UInv4D w') := (pow7U4D_rightInv (by linarith [hw'.1])).symm
            rw [hpw, pow7U4D_norm]
            have h1 : ((9 / 5 : ℝ) * (23 / 40)) ^ (7 : ℕ) ≤
                ((9 / 5 : ℝ) * ‖(euc4ToEuc2Prod (pow7UInv4D w')).1‖) ^ (7 : ℕ) :=
              pow_le_pow_left₀ (by norm_num) (by linarith) 7
            linarith [h2340_pow]
          have hw'_W : w' ∈ W := hW_sub (Or.inr hw')
          have hFw' : F_glue w' = F_out w' := hF_out w' hw'_W hw'_gt54
          have hwEq : w' = w₁ := hF_inj (Or.inr hw') hw1_mem (hFw'.trans hOutEq)
          have h54_lt : ‖(euc4ToEuc2Prod (pow7UInv4D w₁)).1‖ = ‖(euc4ToEuc2Prod (handleToEuc4 p₁)).1‖ := by
            dsimp only [w₁]; rw [pow7U4D_leftInv (hPpants_nz _ ⟨p₁, hp₁, rfl⟩)]
          rw [hwEq, h54_lt] at hge; linarith
        rw [hzeq] at hlt_z'; linarith
  have hFbase_inj : Set.InjOn F_base (handleToEuc4 '' P_pants) := fun z₁ hz₁ z₂ hz₂ hEq => by
    by_cases h1 : ‖(euc4ToEuc2Prod z₁).1‖ < 29 / 50
    · by_cases h2 : ‖(euc4ToEuc2Prod z₂).1‖ < 29 / 50
      · dsimp only [F_base] at hEq
        simp only [h1, h2, ↓reduceIte] at hEq
        have hpw := hF_inj (hPpants_pow_mem z₁ hz₁ h1.le) (hPpants_pow_mem z₂ hz₂ h2.le) hEq
        have hinv := congrArg pow7UInv4D hpw
        rwa [pow7U4D_leftInv (hPpants_nz z₁ hz₁), pow7U4D_leftInv (hPpants_nz z₂ hz₂)] at hinv
      · exact absurd hEq (hcross_ne z₁ hz₁ z₂ hz₂ h1 (le_of_not_gt h2))
    · by_cases h2 : ‖(euc4ToEuc2Prod z₂).1‖ < 29 / 50
      · exact absurd hEq.symm (hcross_ne z₂ hz₂ z₁ hz₁ h2 (le_of_not_gt h1))
      · dsimp only [F_base] at hEq
        simp only [h1, h2, ↓reduceIte] at hEq
        rcases hz₁ with ⟨p₁, _, rfl⟩; rcases hz₂ with ⟨p₂, _, rfl⟩
        exact hFcol_inj
          ⟨by linarith [not_lt.mp h1],
           by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p₁.1.2,
           by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p₁.2.2⟩
          ⟨by linarith [not_lt.mp h2],
           by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p₂.1.2,
           by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p₂.2.2⟩ hEq
  -- Step 5: Unified point classification on `handleToEuc4 '' P_pants`!
  have hFbase_classify : ∀ p ∈ P_pants,
      (F_base (handleToEuc4 p) ∈ W_tor ∧ F_base (handleToEuc4 p) ∈ torusThickOpenDom ∧
        7 / 8 ≤ (torusThickInvPhi (F_base (handleToEuc4 p))) 0) ∧
      S.torusMap j (F_base (handleToEuc4 p)) ∈ (S.torusMap j '' modelPuncturedTorus4D) ∪ V_amb ∧
      (‖(p.1 : Euc2)‖ < 1 → S.torusMap j (F_base (handleToEuc4 p)) ∉ K_base_M) := fun p hp => by
    let z := handleToEuc4 p
    have hzu : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 := by
      simpa [z, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2
    have hzv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := by
      simpa [z, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < 29 / 50
    · have hFb : F_base z = F_glue (pow7U4D z) := by dsimp only [F_base]; simp only [hlt, ↓reduceIte]
      let w := pow7U4D z
      have hw_W : w ∈ W := hW_sub (hPpants_pow_mem z ⟨p, hp, rfl⟩ hlt.le)
      have hwv : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by dsimp only [w, pow7U4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hzv
      rw [hFb]
      by_cases hA : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ
      · rw [hF_in w hw_W hA]
        have hz_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := hPpants_nz z ⟨p, hp, rfl⟩
        have h59 : ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 9 := by
          by_contra hgt; push Not at hgt
          have h1 : 1 ≤ ‖(euc4ToEuc2Prod w).1‖ := by dsimp only [w]; rw [pow7U4D_norm]; exact one_le_pow₀ (by linarith)
          linarith
        have hz_K : z ∈ K_pants := ⟨h59,
          by simpa [z, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp.1,
          by simpa [z, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp.2, hzv⟩
        have hkp := hKpants_props z hz_K
        have hFin_eq : F_in w = F_pants z := by dsimp only [F_in, w]; rw [Function.comp_apply, pow7U4D_leftInv hz_pos]
        rw [hFin_eq]
        exact ⟨⟨htor_sub_W hkp.2.2.2.2.2.2.1, hkp.2.2.2.2.2.2.2.1, hkp.2.2.2.2.2.2.2.2.1⟩,
          Or.inl ⟨F_pants z, hkp.2.2.2.2.2.2.1, rfl⟩,
          fun _ => torusMap_not_mem_base_of_punct_gt S j hkp.2.2.2.2.2.2.1 hkp.2.2.2.2.2.2.2.2.2⟩
      · push Not at hA
        by_cases hB : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
        · have hV := hF_V w hA.le hB hwv
          exact ⟨⟨hV.1.1.1, hV.1.2.1, le_of_lt hV.1.2.2⟩, Or.inr hV.1.1.2.1, fun _ => hV.1.1.2.2⟩
        · push Not at hB
          have hw_le32 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 + 1 / 2 := by
            dsimp only [w]; rw [pow7U4D_norm]
            have h1 : ((9 / 5 : ℝ) * ‖(euc4ToEuc2Prod z).1‖) ^ (7 : ℕ) ≤
                ((9 / 5 : ℝ) * (29 / 50)) ^ (7 : ℕ) :=
              pow_le_pow_left₀ (by positivity) (by linarith) 7
            linarith [h2950_pow]
          rcases hF_outer_img w hB.le hw_le32 hwv with ⟨w', hw', hOutEq⟩
          rw [← hOutEq]; dsimp only [F_out]; rw [Function.comp_apply]
          have hz'_m := hOut_col_mem w' hw'.1 (by linarith [hw'.2.1]) hw'.2.2
          have hz'_lt1 : ‖(euc4ToEuc2Prod (pow7UInv4D w')).1‖ < 1 := by
            rw [pow7UInv4D_norm (by linarith [hw'.1])]
            have hle : ‖(euc4ToEuc2Prod w').1‖ ^ (1 / 7 : ℝ) ≤ ‖(euc4ToEuc2Prod w').1‖ := by
              simpa using Real.rpow_le_rpow_of_exponent_le hw'.1 (by norm_num : (1 / 7 : ℝ) ≤ 1)
            linarith [hw'.2.1]
          exact ⟨hFcol_phi78 _ hz'_m.1 hz'_m.2.1 hz'_m.2.2,
            Or.inl ⟨_, hFcol_tor _ hz'_m.1 hz'_m.2.1 hz'_m.2.2, rfl⟩,
            fun _ => torusMap_not_mem_base_of_punct_gt S j (hFcol_tor _ hz'_m.1 hz'_m.2.1 hz'_m.2.2)
              (hFcol_punct_gt _ hz'_m.1 hz'_lt1 hz'_m.2.2).2⟩
    · have hge : 29 / 50 ≤ ‖(euc4ToEuc2Prod z).1‖ := not_lt.mp hlt
      have hFb : F_base z = F_col z := by dsimp only [F_base]; simp only [hlt, ↓reduceIte]
      rw [hFb]
      exact ⟨hFcol_phi78 z (by linarith) hzu hzv,
        Or.inl ⟨F_col z, hFcol_tor z (by linarith) hzu hzv, rfl⟩,
        fun hp_lt => torusMap_not_mem_base_of_punct_gt S j (hFcol_tor z (by linarith) hzu hzv)
          (hFcol_punct_gt z (by linarith)
            (by simpa [z, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp_lt) hzv).2⟩
  -- Step 6: Helper showing `F_base z = F_pants z` whenever `‖z.1‖ ≤ 1/2, ‖z.2‖ ≤ 1` and `z ∈ K_pants`!
  have hFbase_eq_pants_half : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 2 →
      (1 / 6 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1 - pantsHoleNeg‖ →
      (3 / 10 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1 - pantsHolePos32‖ →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_base z = F_pants z := fun z hle hneg hpos hv => by
    have hlt29 : ‖(euc4ToEuc2Prod z).1‖ < 29 / 50 := by linarith
    have hzK : z ∈ K_pants := ⟨by linarith, hneg, hpos, hv⟩
    have hkp := hKpants_props z hzK
    have hw_W : pow7U4D z ∈ W := hW_sub (Or.inl ⟨z, hzK, rfl⟩)
    have hw_le : ‖(euc4ToEuc2Prod (pow7U4D z)).1‖ ≤ 1 - δ := by
      rw [pow7U4D_norm]
      have h1 : ((9 / 5 : ℝ) * ‖(euc4ToEuc2Prod z).1‖) ^ (7 : ℕ) ≤ (9 / 10 : ℝ) ^ (7 : ℕ) :=
        pow_le_pow_left₀ (by positivity) (by linarith) 7
      have h2 : (9 / 10 : ℝ) ^ (7 : ℕ) < 1 / 2 := by norm_num
      linarith [hδ8]
    dsimp only [F_base]
    simp only [hlt29, ↓reduceIte]
    rw [hF_in _ hw_W hw_le]
    dsimp only [F_in]; rw [Function.comp_apply, pow7U4D_leftInv (norm_pos_iff.mpr hkp.1)]
  refine ⟨ε, U_base, F_base, hε, hUbase_open, hPpants_sub, hFbase_cd, hFbase_bij, hFbase_inj,
    fun z hz => by rcases hz with ⟨p, hp, rfl⟩; exact (hFbase_classify p hp).1,
    fun z hz => by rcases hz with ⟨p, hp, rfl⟩; exact (hFbase_classify p hp).2.1,
    fun p hp hlt => (hFbase_classify p hp).2.2 hlt,
    fun p => by
      have hp1 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ = 1 := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_sphere_zero_iff_norm.mp p.2
      have hp2 : ‖(euc4ToEuc2Prod (handleToEuc4 p.1)).2‖ ≤ 1 := by
        simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2.2
      have hFb : F_base (handleToEuc4 p.1) = F_col (handleToEuc4 p.1) := by
        dsimp only [F_base]; simp only [show ¬‖(euc4ToEuc2Prod (handleToEuc4 p.1)).1‖ < 29 / 50 by linarith, ↓reduceIte]
      rw [hFb]; exact hFcol_outer (handleToEuc4 p.1) hp1 hp2,
    fun p => by
      let z := affDisc4D pantsHoleNeg (1 / 6) (handleToEuc4 p.1)
      have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      have hp2 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
      have hzu : (euc4ToEuc2Prod z).1 = pantsHoleNeg + (1 / 6 : ℝ) • p.1.1.1 := by
        simp [z, affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hzv : (euc4ToEuc2Prod z).2 = p.1.2.1 := by
        simp [z, affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hn_neg : ‖pantsHoleNeg‖ = 1 / 3 := by
        have hsq : ‖pantsHoleNeg‖ ^ 2 = (1 / 3 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsHoleNeg]
        nlinarith [norm_nonneg pantsHoleNeg]
      have hn_sep : ‖pantsHoleNeg - pantsHolePos32‖ = 8 / 15 := by
        have hsq : ‖pantsHoleNeg - pantsHolePos32‖ ^ 2 = (8 / 15 : ℝ) ^ 2 := by
          rw [euc2_norm_sq_expand]; simp [pantsHoleNeg, pantsHolePos32]; norm_num
        nlinarith [norm_nonneg (pantsHoleNeg - pantsHolePos32)]
      have hz_le : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 2 := by
        rw [hzu]; calc ‖pantsHoleNeg + (1 / 6 : ℝ) • p.1.1.1‖
            ≤ ‖pantsHoleNeg‖ + ‖(1 / 6 : ℝ) • p.1.1.1‖ := norm_add_le _ _
          _ = 1 / 3 + 1 / 6 := by rw [hn_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]
          _ = 1 / 2 := by norm_num
      have hz_neg : 1 / 6 ≤ ‖(euc4ToEuc2Prod z).1 - pantsHoleNeg‖ := by
        rw [hzu, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]
      have hz_pos : 3 / 10 ≤ ‖(euc4ToEuc2Prod z).1 - pantsHolePos32‖ := by
        have htri : ‖pantsHoleNeg - pantsHolePos32‖ ≤ ‖(euc4ToEuc2Prod z).1 - pantsHolePos32‖ +
            ‖(euc4ToEuc2Prod z).1 - pantsHoleNeg‖ := by
          rw [show pantsHoleNeg - pantsHolePos32 = ((euc4ToEuc2Prod z).1 - pantsHolePos32) -
              ((euc4ToEuc2Prod z).1 - pantsHoleNeg) by abel]
          exact norm_sub_le _ _
        have heq : ‖(euc4ToEuc2Prod z).1 - pantsHoleNeg‖ = 1 / 6 := by
          rw [hzu, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]
        linarith
      rw [hFbase_eq_pants_half z hz_le hz_neg hz_pos (by rw [hzv]; exact hp2)]
      have hce : conjEps2D ε (euc4ToEuc2Prod z).1 = pantsHoleNeg + (1 / 6 : ℝ) • conjEps2D ε p.1.1.1 := by
        rw [hzu]; ext i; fin_cases i
        · simp [conjEps2D, pantsHoleNeg]
        · simp [conjEps2D, pantsHoleNeg]; ring
      have hc1 : ‖conjEps2D ε p.1.1.1‖ = 1 := by rw [conjEps2D_norm_eq hε, hp1]
      have hmp := mobiusNeg2D_pants_match hc1
      have hmn1 : ‖-(mobiusNeg2D (conjEps2D ε p.1.1.1))‖ = 1 := by
        rw [norm_neg]; exact mobiusNeg2D_norm_eq_one_of hc1
      have hy_eq : pants2D (euc4ToEuc2Prod z).1 = (1 / 2 : ℝ) • (-(mobiusNeg2D (conjEps2D ε p.1.1.1))) := by
        dsimp only [pants2D]; rw [hce, hmp, smul_neg]
      have hyn : ‖pants2D (euc4ToEuc2Prod z).1‖ = 1 / 2 := by
        rw [hy_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hmn1, mul_one]
      change torusPolar4D (pants4D z) = _
      unfold torusPolar4D; dsimp only [pants4D]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hyn, hy_eq, hzv, smul_smul]
      norm_num,
    fun p => by
      let z := affDisc4D pantsHolePos32 (3 / 10) (handleToEuc4 p.1)
      have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      have hp2 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
      have hzu : (euc4ToEuc2Prod z).1 = pantsHolePos32 + (3 / 10 : ℝ) • p.1.1.1 := by
        simp [z, affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hzv : (euc4ToEuc2Prod z).2 = p.1.2.1 := by
        simp [z, affDisc4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hn_pos : ‖pantsHolePos32‖ = 1 / 5 := by
        have hsq : ‖pantsHolePos32‖ ^ 2 = (1 / 5 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsHolePos32]
        nlinarith [norm_nonneg pantsHolePos32]
      have hn_sep : ‖pantsHoleNeg - pantsHolePos32‖ = 8 / 15 := by
        have hsq : ‖pantsHoleNeg - pantsHolePos32‖ ^ 2 = (8 / 15 : ℝ) ^ 2 := by
          rw [euc2_norm_sq_expand]; simp [pantsHoleNeg, pantsHolePos32]; norm_num
        nlinarith [norm_nonneg (pantsHoleNeg - pantsHolePos32)]
      have hz_le : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 2 := by
        rw [hzu]; calc ‖pantsHolePos32 + (3 / 10 : ℝ) • p.1.1.1‖
            ≤ ‖pantsHolePos32‖ + ‖(3 / 10 : ℝ) • p.1.1.1‖ := norm_add_le _ _
          _ = 1 / 5 + 3 / 10 := by rw [hn_pos, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]
          _ = 1 / 2 := by norm_num
      have hz_pos : 3 / 10 ≤ ‖(euc4ToEuc2Prod z).1 - pantsHolePos32‖ := by
        rw [hzu, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]
      have hz_neg : 1 / 6 ≤ ‖(euc4ToEuc2Prod z).1 - pantsHoleNeg‖ := by
        have htri : ‖pantsHoleNeg - pantsHolePos32‖ ≤ ‖(euc4ToEuc2Prod z).1 - pantsHoleNeg‖ +
            ‖(euc4ToEuc2Prod z).1 - pantsHolePos32‖ := by
          rw [show pantsHoleNeg - pantsHolePos32 = ((euc4ToEuc2Prod z).1 - pantsHolePos32) -
              ((euc4ToEuc2Prod z).1 - pantsHoleNeg) by abel]
          exact (norm_sub_le _ _).trans (by rw [add_comm])
        have heq : ‖(euc4ToEuc2Prod z).1 - pantsHolePos32‖ = 3 / 10 := by
          rw [hzu, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]
        linarith
      rw [hFbase_eq_pants_half z hz_le hz_neg hz_pos (by rw [hzv]; exact hp2)]
      have hce : conjEps2D ε (euc4ToEuc2Prod z).1 = pantsHolePos32 + (3 / 10 : ℝ) • conjEps2D ε p.1.1.1 := by
        rw [hzu]; ext i; fin_cases i
        · simp [conjEps2D, pantsHolePos32]
        · simp [conjEps2D, pantsHolePos32]; ring
      have hc1 : ‖conjEps2D ε p.1.1.1‖ = 1 := by rw [conjEps2D_norm_eq hε, hp1]
      have hmp := mobiusPos2D_pants_match hc1
      have hmp1 : ‖-(mobiusPos2D (conjEps2D ε p.1.1.1))‖ = 1 := by
        rw [norm_neg]; exact mobiusPos2D_norm_eq_one_of hc1
      have hy_eq : pants2D (euc4ToEuc2Prod z).1 = (3 / 2 : ℝ) • (-(mobiusPos2D (conjEps2D ε p.1.1.1))) := by
        dsimp only [pants2D]; rw [hce, hmp, smul_neg]
      have hyn : ‖pants2D (euc4ToEuc2Prod z).1‖ = 3 / 2 := by
        rw [hy_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hmp1, mul_one]
      change torusPolar4D (pants4D z) = _
      unfold torusPolar4D; dsimp only [pants4D]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hyn, hy_eq, hzv, smul_smul]
      norm_num,
    hFbase_eq_pants_half⟩

set_option maxHeartbeats 800000 in
/-- **Single Punctured-Torus Handle Contraction (`contractPuncturedTorusA`)**:
Glues two smoothly bent `basisA` caps (`torusBendCap4D` for `sgn = -1` and `sgn = +1`,
reparametrized by `DiscAuto2D.neg`, `mobiusNeg`/`mobiusPos`, and `conjEps`) into `torusPantsBase4D`
via `glueCapsIntoPuncturedBase4D` (`m = 2`), producing a genuine `SmoothCap4D b_seam` whose
boundary matches `S.baseMap ∘ affDisc4D (punctureCenter g j) (punctureRadius g)` and whose open
interior is strictly disjoint from `S.baseMap '' puncturedDiscBase`! -/
theorem contractPuncturedTorusA
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus)
    (C_A : SmoothCap4D (S.toThickened.basisA j))
    (hCA_disj : Disjoint (C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (b_seam : FramedDiskBoundary M K)
    (hb_seam : ∀ p : attachingRegion,
      b_seam.map p = S.baseMap (affDisc4D (punctureCenter S.toThickened.genus j)
        (punctureRadius S.toThickened.genus) (handleToEuc4 p.1)))
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K) :
    ∃ D : SmoothCap4D b_seam,
      Set.range D.disc.framing ⊆
        (S.torusMap j '' modelPuncturedTorus4D) ∪ Set.range C_A.disc.framing ∪ V_amb ∧
      Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) := by
  classical
  -- Step 1: Compactness of `modelPuncturedTorus4D` and open injective neighborhood `W_tor`.
  have htor_cpt : IsCompact modelPuncturedTorus4D := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    have hcl : IsClosed torusPunctured2D := isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2 |>.add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
    refine (hcl.isCompact.prod isCompact_univ).image ?_
    unfold torusThickMap
    have h1 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => p.1.1.1) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    have h2 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => p.1.2.1) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have h3 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.2 : Euc2)) :=
      continuous_subtype_val.comp continuous_snd
    exact euc2ProdToEuc4CLM.continuous.comp
      (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp h3))).smul h1).prodMk
        ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp h3))).smul h2))
  obtain ⟨W_tor, _, hWtor_open, htor_sub_W, hW_sub_dom, htor_injW, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn (S.isOpen_torusOpenDom j) htor_cpt (S.torus_subset_dom j)
      (S.contMDiffOn_torusMap j) (S.bij_fderiv_torusMap j) (S.injOn_torus j)
  -- Step 2: Closed base set `K_base_M` and ambient open `V_int := V_amb ∩ K_base_Mᶜ`.
  let K_base_M : Set M := S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)
  have hKbase_closed : IsClosed K_base_M :=
    (((isClosed_puncturedDiscBase S.toThickened.genus S.genus_pos).isCompact.image
      isEmbedding_handleToEuc4.continuous).image_of_continuousOn
      ((S.contMDiffOn_baseMap).continuousOn.mono S.base_subset_dom)).isClosed
  let V_int : Set M := V_amb ∩ K_base_Mᶜ
  have hVint_open : IsOpen V_int := hVamb_open.inter hKbase_closed.isOpen_compl
  have hVint_K : Disjoint V_int K := hVamb_K.mono_left inter_subset_left
  -- Step 3: Build `torusPantsBase4D` (with `V_pants := V_amb ∩ (Set.range C_A.disc.framing)ᶜ`) and the two bent caps!
  have hCA_closed : IsClosed (Set.range C_A.disc.framing) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact (isCompact_range C_A.disc.framing.continuous).isClosed
  let V_pants : Set M := V_amb ∩ (Set.range C_A.disc.framing)ᶜ
  have hVpants_open : IsOpen V_pants := hVamb_open.inter hCA_closed.isOpen_compl
  have hbasisA_props : ∀ p : attachingRegion,
      torusBasisAMap p ∈ modelPuncturedTorus4D ∧
      torusBasisAMap p ∈ torusThickOpenDom ∧
      (torusThickInvPhi (torusBasisAMap p)) 0 < 1 / 4 ∧
      1 / 16 < ‖torusThickInvTheta (torusBasisAMap p) - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi (torusBasisAMap p) - torusBaseE0‖ ^ 2 := fun p => by
    have hθ : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D]; have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [torusAntiE0]
      nlinarith [norm_nonneg torusAntiE0]
    have hv : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0‖ ≤ 1 := by
      rw [norm_rotAngle2D, norm_torusBaseE0]
    have hcos : 1 / 2 ≤ Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) := by
      have h0 : |(p.1.2 : Euc2) 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      have ha : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 0| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
      have hsq : ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
        rw [← sq_abs]; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
      linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
    have hφ_gt : (1 / 16 : ℝ) < ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
      rw [euc2_norm_sq_expand]
      simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero, add_zero]
      nlinarith [Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
    have htor : torusBasisAMap p ∈ modelPuncturedTorus4D :=
      ⟨((⟨p.1.1.1, p.2⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφ⟩), ⟨_, mem_closedBall_zero_iff.mpr hv⟩),
        ⟨by change (1 / 16 : ℝ) ≤ _ + _; linarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖], trivial⟩, rfl⟩
    have hinv := torusThickInv_leftInverse hθ hφ hv
    refine ⟨htor, modelPuncturedTorus4D_subset_openDom htor, ?_, ?_⟩
    · change (torusThickInvPhi (torusThickMap _ _ _)) 0 < 1 / 4
      rw [hinv.2.1]; simp only [rotAngle2D, torusAntiE0, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_neg, mul_one, mul_zero, sub_zero]; linarith
    · change 1 / 16 < ‖torusThickInvTheta (torusThickMap _ _ _) - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi (torusThickMap _ _ _) - torusBaseE0‖ ^ 2
      rw [hinv.1, hinv.2.1]; linarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖]
  have hVpants_tor : S.torusMap j '' (modelPuncturedTorus4D ∩
      (torusThickOpenDom ∩ {w : Euc4 | 0 < (torusThickInvTheta w) 0 ∧ 7 / 8 < (torusThickInvPhi w) 0})) ⊆ V_pants := by
    rintro _ ⟨w, ⟨hw_tor, _, _, hw_gt⟩, rfl⟩
    refine ⟨hVamb_tor ⟨w, hw_tor, rfl⟩, ?_⟩
    rintro ⟨p, hpEq⟩
    by_cases hlt : ‖(p.1 : Euc2)‖ < 1
    · exact Set.disjoint_left.mp hCA_disj ⟨p, mem_ball_zero_iff.mpr hlt, hpEq⟩
        (by rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, w, hw_tor, rfl⟩))
    · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
      let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
      have hbq : C_A.disc.framing p = S.torusMap j (torusBasisAMap q) :=
        (C_A.disc.agrees_boundary q).trans (S.basisA_eq j q)
      have hw_eq : w = torusBasisAMap q := S.injOn_torus j hw_tor (hbasisA_props q).1 (hpEq.symm.trans hbq)
      have h78 : 7 / 8 < (torusThickInvPhi w) 0 := hw_gt
      rw [hw_eq] at h78
      linarith [(hbasisA_props q).2.2.1]
  obtain ⟨ε, U_base, F_base, hε, hUbase_open, hPpants_sub, hFbase_cd, hFbase_bij, hFbase_inj,
    hFbase_phi78, hFbase_img, hFbase_not_base, hFbase_outer, hFbase_neg, hFbase_pos, _⟩ :=
    torusPantsBase4D S j W_tor hWtor_open htor_sub_W hW_sub_dom V_pants hVpants_open hVpants_tor
  have hbasisA_in_Vint : Set.range (S.toThickened.basisA j).map ⊆ V_int := by
    rintro _ ⟨p, rfl⟩
    rw [S.basisA_eq j p]
    exact ⟨hVamb_tor ⟨_, (hbasisA_props p).1, rfl⟩,
      torusMap_not_mem_base_of_punct_gt S j (hbasisA_props p).1 (hbasisA_props p).2.2.2⟩
  -- Construct `FramedDiskBoundary M K` for `sgn = -1` and `sgn = +1`.
  have mkBdy : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      ∃ b_s : FramedDiskBoundary M K,
        ∀ p : attachingRegion,
          b_s.map p = S.torusMap j (torusThickMap p.1.1.1 (chordS1 (sgn * (1 / 2))) p.1.2.1) := fun sgn hsgn => by
    have habs : |sgn * (1 / 2 : ℝ)| ≤ 2 := by rcases hsgn with rfl | rfl <;> norm_num
    have hsq : (sgn * (1 / 2 : ℝ)) ^ 2 = 1 / 4 := by rcases hsgn with rfl | rfl <;> norm_num
    let f : attachingRegion → Euc4 := fun p => torusThickMap p.1.1.1 (chordS1 (sgn * (1 / 2))) p.1.2.1
    have hf_tor : ∀ p, f p ∈ modelPuncturedTorus4D := fun p =>
      ⟨((⟨p.1.1.1, p.2⟩, ⟨chordS1 (sgn * (1 / 2)), mem_sphere_zero_iff_norm.mpr (norm_chordS1 habs)⟩),
        p.1.2), ⟨by
          change (1 / 16 : ℝ) ≤ ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖chordS1 (sgn * (1 / 2)) - torusBaseE0‖ ^ 2
          rw [norm_sq_chordS1_sub_e0 habs]; linarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖], mem_univ _⟩, rfl⟩
    have hf_cont : Continuous f := by
      unfold f torusThickMap
      have h1 : Continuous (fun p : attachingRegion => (p.1.1 : Euc2)) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      have h2 : Continuous (fun p : attachingRegion => (p.1.2 : Euc2)) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
      exact euc2ProdToEuc4CLM.continuous.comp
        (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp h2))).smul h1).prodMk
          ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp h2))).smul continuous_const))
    have hcomp_cont : Continuous (fun p : attachingRegion => S.torusMap j (f p)) :=
      (S.contMDiffOn_torusMap j).continuousOn.comp_continuous hf_cont fun p => S.torus_subset_dom j (hf_tor p)
    have hcomp_inj : Function.Injective (fun p : attachingRegion => S.torusMap j (f p)) := fun p₁ p₂ hEq => by
      have hfEq := S.injOn_torus j (hf_tor p₁) (hf_tor p₂) hEq
      have hi1 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp p₁.2) (norm_chordS1 habs) (mem_closedBall_zero_iff.mp p₁.1.2.2)
      have hi2 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp p₂.2) (norm_chordS1 habs) (mem_closedBall_zero_iff.mp p₂.1.2.2)
      have hu : p₁.1.1.1 = p₂.1.1.1 := by rw [← hi1.1, ← hi2.1]; exact congrArg torusThickInvTheta hfEq
      have hv : p₁.1.2.1 = p₂.1.2.1 := by rw [← hi1.2.2, ← hi2.2.2]; exact congrArg torusThickInvV hfEq
      exact Subtype.ext (Prod.ext (Subtype.ext hu) (Subtype.ext hv))
    have hcomp_att : CompactSpace attachingRegion := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      exact isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
    exact ⟨{ map := fun p => S.torusMap j (f p)
             isEmbedding := (hcomp_cont.isClosedEmbedding hcomp_inj).isEmbedding
             disjoint_obstacle := S.toThickened.disjoint_K.mono_left (by
               rintro _ ⟨p, rfl⟩; rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, _, hf_tor p, rfl⟩)) },
      fun _ => rfl⟩
  obtain ⟨b_neg_raw, hb_neg_raw⟩ := mkBdy (-1) (Or.inr rfl)
  obtain ⟨b_pos_raw, hb_pos_raw⟩ := mkBdy 1 (Or.inl rfl)
  obtain ⟨D_neg_raw, hDn_rng, hDn_openW, hDn_openM⟩ :=
    torusBendCap4D S j W_tor hWtor_open htor_sub_W hW_sub_dom htor_injW C_A hCA_disj (Or.inr rfl)
      b_neg_raw hb_neg_raw V_int hVint_open hbasisA_in_Vint hVint_K
  obtain ⟨D_pos_raw, hDp_rng, hDp_openW, hDp_openM⟩ :=
    torusBendCap4D S j W_tor hWtor_open htor_sub_W hW_sub_dom htor_injW C_A hCA_disj (Or.inl rfl)
      b_pos_raw hb_pos_raw V_int hVint_open hbasisA_in_Vint hVint_K
  let D0 := ((D_neg_raw.reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusNeg).reparamDiscAuto (DiscAuto2D.conjEps hε)
  let D1 := ((D_pos_raw.reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusPos).reparamDiscAuto (DiscAuto2D.conjEps hε)
  -- Step 4: Glue `D0` and `D1` into `S.torusMap j ∘ F_base` via `glueCapsIntoPuncturedBase4D` (`m = 2`)!
  let c : Fin 2 → Euc2 := ![pantsHoleNeg, pantsHolePos32]
  let r : Fin 2 → ℝ := ![1 / 6, 3 / 10]
  let b_k : Fin 2 → FramedDiskBoundary M K := fun k => Fin.cases
    (((b_neg_raw.reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusNeg).reparamDiscAuto (DiscAuto2D.conjEps hε))
    (fun _ => (((b_pos_raw.reparamDiscAuto DiscAuto2D.neg).reparamDiscAuto DiscAuto2D.mobiusPos).reparamDiscAuto (DiscAuto2D.conjEps hε))) k
  let D_k : ∀ k : Fin 2, SmoothCap4D (b_k k) := fun k => Fin.cases D0 (fun _ => D1) k
  let F_M : Euc4 → M := S.torusMap j ∘ F_base
  let U_M : Set Euc4 := U_base ∩ F_base ⁻¹' (S.torusOpenDom j)
  have hUM_open : IsOpen U_M := hFbase_cd.continuousOn.isOpen_inter_preimage hUbase_open (S.isOpen_torusOpenDom j)
  have hFM_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_M U_M :=
    (S.contMDiffOn_torusMap j).comp (hFbase_cd.mono inter_subset_left).contMDiffOn fun _ hz => hz.2
  have hFM_bij : ∀ z ∈ U_M, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_M z) ∘ F_M) z) := fun z hz => by
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (S.torusMap j (F_base z)) ∘ S.torusMap j) (F_base z) := by
      have hcd := (S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hz.2)
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (S.torusMap j (F_base z))) (S.torusMap j (F_base z)) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp (F_base z) hcd)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ F_base z := (hFbase_cd.contDiffAt (hUbase_open.mem_nhds hz.1)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S.torusMap j (F_base z)) ∘ S.torusMap j) ∘ F_base) z)
    rw [fderiv_comp z h1 h2]
    exact (S.bij_fderiv_torusMap j (F_base z) hz.2).comp (hFbase_bij z hz.1)
  have hPeq : {p : StandardHandle | ∀ k : Fin 2, r k ≤ ‖(p.1 : Euc2) - c k‖} =
      {p : StandardHandle | (1 / 6 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHoleNeg‖ ∧
        (3 / 10 : ℝ) ≤ ‖(p.1 : Euc2) - pantsHolePos32‖} := by
    ext p; constructor
    · intro h; exact ⟨h 0, h 1⟩
    · rintro ⟨h0, h1⟩ k; fin_cases k <;> assumption
  have hFM_dom : handleToEuc4 '' {p : StandardHandle | ∀ k : Fin 2, r k ≤ ‖(p.1 : Euc2) - c k‖} ⊆ U_M := by
    rw [hPeq]; intro z hz
    exact ⟨hPpants_sub hz, hW_sub_dom (hFbase_phi78 z hz).1⟩
  have hFM_inj : Set.InjOn F_M (handleToEuc4 '' {p : StandardHandle | ∀ k : Fin 2, r k ≤ ‖(p.1 : Euc2) - c k‖}) := by
    rw [hPeq]; intro z₁ hz₁ z₂ hz₂ hEq
    exact hFbase_inj hz₁ hz₂ (htor_injW (hFbase_phi78 z₁ hz₁).1 (hFbase_phi78 z₂ hz₂).1 hEq)
  have hFM_K : Disjoint (F_M '' (handleToEuc4 '' {p : StandardHandle | ∀ k : Fin 2, r k ≤ ‖(p.1 : Euc2) - c k‖})) K := by
    rw [hPeq, Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hyK
    rcases hFbase_img z hz with hT | hV
    · exact Set.disjoint_left.mp S.toThickened.disjoint_K (by rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hT⟩)) hyK
    · exact Set.disjoint_left.mp hVamb_K hV.1 hyK
  have hD_open_disj : ∀ k : Fin 2,
      Disjoint ((D_k k).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (F_M '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin 2, r l ≤ ‖(p.1 : Euc2) - c l‖})) := fun k => by
    rw [hPeq, Set.disjoint_left]
    rintro y hyD ⟨z, hzP, hyEq⟩
    have hD_sub : y ∈ (S.torusMap j '' (W_tor ∩ (torusThickOpenDom ∩ {w : Euc4 | (torusThickInvPhi w) 0 < 7 / 8}))) ∪
        (C_A.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
      fin_cases k
      · change y ∈ D0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} at hyD
        dsimp only [D0] at hyD
        rw [SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq,
          SmoothCap4D.reparamDiscAuto_open_eq] at hyD
        exact hDn_openW hyD
      · change y ∈ D1.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} at hyD
        dsimp only [D1] at hyD
        rw [SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq,
          SmoothCap4D.reparamDiscAuto_open_eq] at hyD
        exact hDp_openW hyD
    rcases hD_sub with ⟨w, hw, hwEq⟩ | hCA
    · have hwEq' : w = F_base z := htor_injW hw.1 (hFbase_phi78 z hzP).1 (hwEq.trans hyEq.symm)
      have hlt : (torusThickInvPhi w) 0 < 7 / 8 := hw.2.2
      rw [hwEq'] at hlt
      linarith [(hFbase_phi78 z hzP).2.2]
    · rcases hFbase_img z hzP with hT | hVp
      · exact Set.disjoint_left.mp hCA_disj hCA
          (by rw [← hyEq, S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hT⟩))
      · rcases hCA with ⟨p, _, hpEq⟩
        exact hVp.2 ⟨p, hpEq.trans hyEq.symm⟩
  have hcr_pos : ∀ k : Fin 2, 0 < r k := fun k => by fin_cases k <;> simp [r]
  have hcr_in : ∀ k : Fin 2, ‖c k‖ + r k < 1 := fun k => by
    fin_cases k
    · change ‖pantsHoleNeg‖ + 1 / 6 < 1
      have hsq : ‖pantsHoleNeg‖ ^ 2 = (1 / 3 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsHoleNeg]
      nlinarith [norm_nonneg pantsHoleNeg]
    · change ‖pantsHolePos32‖ + 3 / 10 < 1
      have hsq : ‖pantsHolePos32‖ ^ 2 = (1 / 5 : ℝ) ^ 2 := by rw [euc2_norm_sq_expand]; simp [pantsHolePos32]
      nlinarith [norm_nonneg pantsHolePos32]
  have hcr_disj : Pairwise fun k₁ k₂ : Fin 2 => r k₁ + r k₂ < ‖c k₁ - c k₂‖ := by
    have hsep : ‖pantsHoleNeg - pantsHolePos32‖ = 8 / 15 := by
      have hsq : ‖pantsHoleNeg - pantsHolePos32‖ ^ 2 = (8 / 15 : ℝ) ^ 2 := by
        rw [euc2_norm_sq_expand]; simp [pantsHoleNeg, pantsHolePos32]; norm_num
      nlinarith [norm_nonneg (pantsHoleNeg - pantsHolePos32)]
    intro k₁ k₂ hne
    fin_cases k₁ <;> fin_cases k₂
    · exact absurd rfl hne
    · change (1 / 6 : ℝ) + 3 / 10 < ‖pantsHoleNeg - pantsHolePos32‖; linarith
    · change (3 / 10 : ℝ) + 1 / 6 < ‖pantsHolePos32 - pantsHoleNeg‖; rw [norm_sub_rev]; linarith
    · exact absurd rfl hne
  have hb_k_eq : ∀ (k : Fin 2) (p : attachingRegion),
      (b_k k).map p = F_M (affDisc4D (c k) (r k) (handleToEuc4 p.1)) := fun k p => by
    fin_cases k
    · change b_neg_raw.map (DiscAuto2D.neg.attachingCoord (DiscAuto2D.mobiusNeg.attachingCoord
        ((DiscAuto2D.conjEps hε).attachingCoord p))) =
        S.torusMap j (F_base (affDisc4D pantsHoleNeg (1 / 6) (handleToEuc4 p.1)))
      rw [hb_neg_raw, hFbase_neg p]; rfl
    · change b_pos_raw.map (DiscAuto2D.neg.attachingCoord (DiscAuto2D.mobiusPos.attachingCoord
        ((DiscAuto2D.conjEps hε).attachingCoord p))) =
        S.torusMap j (F_base (affDisc4D pantsHolePos32 (3 / 10) (handleToEuc4 p.1)))
      rw [hb_pos_raw, hFbase_pos p]; rfl
  have hVint_seam : ∀ k : Fin 2, Set.range (b_k k).map ⊆ V_int := fun k => by
    rintro _ ⟨p, rfl⟩
    rw [hb_k_eq k p]
    fin_cases k
    · change S.torusMap j (F_base (affDisc4D pantsHoleNeg (1 / 6) (handleToEuc4 p.1))) ∈ V_int
      rw [hFbase_neg p]
      have hθ1 : ‖-(mobiusNeg2D (conjEps2D ε p.1.1.1))‖ = 1 := by
        rw [norm_neg]; exact mobiusNeg2D_norm_eq_one_of (by rw [conjEps2D_norm_eq hε, mem_sphere_zero_iff_norm.mp p.2])
      have hφ1 : ‖chordS1 ((-1) * (1 / 2))‖ = 1 := norm_chordS1 (by norm_num)
      have hv1 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
      have htor : torusThickMap (-(mobiusNeg2D (conjEps2D ε p.1.1.1))) (chordS1 ((-1) * (1 / 2))) p.1.2.1 ∈
          modelPuncturedTorus4D :=
        ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφ1⟩), p.1.2),
          ⟨by change (1 / 16 : ℝ) ≤ _ + _; rw [norm_sq_chordS1_sub_e0 (by norm_num)]; nlinarith [sq_nonneg ‖-(mobiusNeg2D (conjEps2D ε p.1.1.1)) - torusBaseE0‖],
           mem_univ _⟩, rfl⟩
      have hinv := torusThickInv_leftInverse hθ1 hφ1 hv1
      refine ⟨hVamb_tor ⟨_, htor, rfl⟩, torusMap_not_mem_base_of_punct_gt S j htor ?_⟩
      rw [hinv.1, hinv.2.1, norm_sq_chordS1_sub_e0 (by norm_num)]
      nlinarith [sq_nonneg ‖-(mobiusNeg2D (conjEps2D ε p.1.1.1)) - torusBaseE0‖]
    · change S.torusMap j (F_base (affDisc4D pantsHolePos32 (3 / 10) (handleToEuc4 p.1))) ∈ V_int
      rw [hFbase_pos p]
      have hθ1 : ‖-(mobiusPos2D (conjEps2D ε p.1.1.1))‖ = 1 := by
        rw [norm_neg]; exact mobiusPos2D_norm_eq_one_of (by rw [conjEps2D_norm_eq hε, mem_sphere_zero_iff_norm.mp p.2])
      have hφ1 : ‖chordS1 (1 * (1 / 2))‖ = 1 := norm_chordS1 (by norm_num)
      have hv1 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
      have htor : torusThickMap (-(mobiusPos2D (conjEps2D ε p.1.1.1))) (chordS1 (1 * (1 / 2))) p.1.2.1 ∈
          modelPuncturedTorus4D :=
        ⟨((⟨_, mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨_, mem_sphere_zero_iff_norm.mpr hφ1⟩), p.1.2),
          ⟨by change (1 / 16 : ℝ) ≤ _ + _; rw [norm_sq_chordS1_sub_e0 (by norm_num)]; nlinarith [sq_nonneg ‖-(mobiusPos2D (conjEps2D ε p.1.1.1)) - torusBaseE0‖],
           mem_univ _⟩, rfl⟩
      have hinv := torusThickInv_leftInverse hθ1 hφ1 hv1
      refine ⟨hVamb_tor ⟨_, htor, rfl⟩, torusMap_not_mem_base_of_punct_gt S j htor ?_⟩
      rw [hinv.1, hinv.2.1, norm_sq_chordS1_sub_e0 (by norm_num)]
      nlinarith [sq_nonneg ‖-(mobiusPos2D (conjEps2D ε p.1.1.1)) - torusBaseE0‖]
  have hVint_b : Disjoint V_int (Set.range b_seam.map) := by
    rw [Set.disjoint_left]; rintro _ hV ⟨p, rfl⟩
    apply hV.2
    rw [hb_seam p]
    have hps_base : punctureSeamMap S.toThickened.genus S.genus_pos j p ∈
        puncturedDiscBase S.toThickened.genus S.genus_pos := by
      intro k
      have hdist : ‖(punctureSeamMap S.toThickened.genus S.genus_pos j p).1.1 -
          punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus := by
        simp only [punctureSeamMap, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (punctureRadius_pos S.genus_pos), mem_sphere_zero_iff_norm.mp p.2, mul_one]
      by_cases hkj : k = j
      · subst hkj; exact le_of_eq hdist.symm
      · have hg' : (0 : ℝ) < (S.toThickened.genus : ℝ) := Nat.cast_pos.mpr (by have := S.genus_pos; omega)
        have hne_val : (k.1 : ℕ) ≠ j.1 := fun h => hkj (Fin.ext h)
        have hdiff_ge : (1 : ℝ) ≤ |(k.1 : ℝ) - (j.1 : ℝ)| := by
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · have h1 : (k.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · have h1 : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]; linarith
        have hcoord : |(punctureCenter S.toThickened.genus k - punctureCenter S.toThickened.genus j) 0| ≤
            ‖punctureCenter S.toThickened.genus k - punctureCenter S.toThickened.genus j‖ :=
          Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (0 : Fin 2)
        have hsub0 : (punctureCenter S.toThickened.genus k - punctureCenter S.toThickened.genus j) 0 =
            ((k.1 : ℝ) - (j.1 : ℝ)) / (4 * (S.toThickened.genus : ℝ)) := by
          simp only [PiLp.sub_apply, punctureCenter, Matrix.cons_val_zero]; field_simp [hg'.ne']; ring
        rw [hsub0, abs_div, abs_of_pos (show (0 : ℝ) < 4 * (S.toThickened.genus : ℝ) by positivity)] at hcoord
        have h1 : 1 / (4 * (S.toThickened.genus : ℝ)) ≤ |(k.1 : ℝ) - (j.1 : ℝ)| / (4 * (S.toThickened.genus : ℝ)) :=
          div_le_div_of_nonneg_right hdiff_ge (by positivity)
        have h2 : 2 * punctureRadius S.toThickened.genus < 1 / (4 * (S.toThickened.genus : ℝ)) := by
          unfold punctureRadius
          rw [show (2 : ℝ) * (1 / (16 * (S.toThickened.genus : ℝ))) = 1 / (8 * (S.toThickened.genus : ℝ)) by
            field_simp [hg'.ne']; ring]
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
        have htri : ‖punctureCenter S.toThickened.genus k - punctureCenter S.toThickened.genus j‖ ≤
            ‖(punctureSeamMap S.toThickened.genus S.genus_pos j p).1.1 - punctureCenter S.toThickened.genus k‖ +
            ‖(punctureSeamMap S.toThickened.genus S.genus_pos j p).1.1 - punctureCenter S.toThickened.genus j‖ := by
          rw [show punctureCenter S.toThickened.genus k - punctureCenter S.toThickened.genus j =
              ((punctureSeamMap S.toThickened.genus S.genus_pos j p).1.1 - punctureCenter S.toThickened.genus j) -
              ((punctureSeamMap S.toThickened.genus S.genus_pos j p).1.1 - punctureCenter S.toThickened.genus k) by abel]
          exact (norm_sub_le _ _).trans (by rw [add_comm])
        linarith
    have haff : affDisc4D (punctureCenter S.toThickened.genus j) (punctureRadius S.toThickened.genus) (handleToEuc4 p.1) =
        handleToEuc4 (punctureSeamMap S.toThickened.genus S.genus_pos j p) := by
      simp [affDisc4D, handleToEuc4, punctureSeamMap, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [haff]
    exact ⟨handleToEuc4 (punctureSeamMap S.toThickened.genus S.genus_pos j p), ⟨_, hps_base, rfl⟩, rfl⟩
  obtain ⟨D, _, _, _, _, hD_rng⟩ := glueCapsIntoPuncturedBase4D c r hcr_pos hcr_in hcr_disj
    F_M U_M hUM_open hFM_cd hFM_bij hFM_dom hFM_inj hFM_K
    (fun p => (hFbase_outer p).trans (hb_seam p).symm)
    b_k hb_k_eq D_k hD_open_disj V_int hVint_open hVint_seam hVint_K hVint_b
  -- Check `Set.range D.disc.framing` and `D.openInt` disjoint from `K_base_M`!
  have hDk_rng_sub : ∀ k : Fin 2, Set.range (D_k k).disc.framing ⊆
      (S.torusMap j '' modelPuncturedTorus4D) ∪ Set.range C_A.disc.framing ∪ V_int := fun k => by
    fin_cases k
    · change Set.range D0.disc.framing ⊆ _
      dsimp only [D0]
      rw [SmoothCap4D.reparamDiscAuto_range_eq, SmoothCap4D.reparamDiscAuto_range_eq,
        SmoothCap4D.reparamDiscAuto_range_eq]
      exact hDn_rng
    · change Set.range D1.disc.framing ⊆ _
      dsimp only [D1]
      rw [SmoothCap4D.reparamDiscAuto_range_eq, SmoothCap4D.reparamDiscAuto_range_eq,
        SmoothCap4D.reparamDiscAuto_range_eq]
      exact hDp_rng
  have hDk_disj_base : ∀ k : Fin 2, Disjoint (Set.range (D_k k).disc.framing) K_base_M := fun k => by
    rw [Set.disjoint_left]; rintro y ⟨p, rfl⟩ hyB
    by_cases hlt : ‖(p.1 : Euc2)‖ < 1
    · have hyOpen : (D_k k).disc.framing p ∈
          (S.torusMap j '' (modelPuncturedTorus4D ∩ (torusThickOpenDom ∩ {w : Euc4 | (torusThickInvPhi w) 0 < 7 / 8}))) ∪
          V_int ∪ (C_A.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2}) := by
        have hm : (D_k k).disc.framing p ∈ (D_k k).disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} :=
          ⟨p, mem_ball_zero_iff.mpr hlt, rfl⟩
        fin_cases k
        · change D0.disc.framing p ∈ D0.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} at hm
          dsimp only [D0] at hm
          rw [SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq,
            SmoothCap4D.reparamDiscAuto_open_eq] at hm
          exact hDn_openM hm
        · change D1.disc.framing p ∈ D1.disc.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} at hm
          dsimp only [D1] at hm
          rw [SmoothCap4D.reparamDiscAuto_open_eq, SmoothCap4D.reparamDiscAuto_open_eq,
            SmoothCap4D.reparamDiscAuto_open_eq] at hm
          exact hDp_openM hm
      rcases hyOpen with (⟨w, ⟨hw_tor, hw_dom, hw_lt⟩, hwEq⟩ | hVi) | hCA
      · have hw_phi1 : ‖torusThickInvPhi w‖ = 1 := by
          rcases hw_tor with ⟨⟨⟨θ, φ⟩, v⟩, -, rfl⟩
          rw [(torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
            (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)).2.1]
          exact mem_sphere_zero_iff_norm.mp φ.2
        have hgt16 : 1 / 16 < ‖torusThickInvTheta w - torusBaseE0‖ ^ 2 +
            ‖torusThickInvPhi w - torusBaseE0‖ ^ 2 := by
          have hsq : ‖torusThickInvPhi w - torusBaseE0‖ ^ 2 = 2 - 2 * (torusThickInvPhi w) 0 := by
            rw [euc2_norm_sq_expand]
            simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
            have hs := euc2_norm_sq_expand (torusThickInvPhi w); rw [hw_phi1] at hs; nlinarith
          have hlt' : (torusThickInvPhi w) 0 < 7 / 8 := hw_lt
          nlinarith [sq_nonneg ‖torusThickInvTheta w - torusBaseE0‖]
        exact torusMap_not_mem_base_of_punct_gt S j hw_tor hgt16 (hwEq.symm ▸ hyB)
      · exact hVi.2 hyB
      · exact Set.disjoint_left.mp hCA_disj hCA (by rw [S.thickening_eq]; exact Or.inl hyB)
    · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
      have hmem := (D_k k).disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
      exact (hVint_seam k ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, hmem.symm⟩).2 hyB
  refine ⟨D, ?_, ?_⟩
  · intro y hy
    rcases hD_rng hy with (hB | hDk) | hV
    · rw [hPeq] at hB
      rcases hB with ⟨z, hzP, rfl⟩
      rcases hFbase_img z hzP with hT | hVp
      · exact Or.inl (Or.inl hT)
      · exact Or.inr hVp.1
    · rcases mem_iUnion.mp hDk with ⟨k, hk⟩
      rcases hDk_rng_sub k hk with (hT | hC) | hVi
      · exact Or.inl (Or.inl hT)
      · exact Or.inl (Or.inr hC)
      · exact Or.inr hVi.1
    · exact Or.inr hV.1
  · rw [Set.disjoint_left]
    rintro y hyOpen hyB
    have hyRng : y ∈ Set.range D.disc.framing := by rcases hyOpen with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
    rcases hD_rng hyRng with (hB | hDk) | hV
    · rw [hPeq] at hB
      rcases hB with ⟨_, ⟨p, hpP, rfl⟩, rfl⟩
      by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exact hFbase_not_base p hpP hlt hyB
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        have hbq : F_M (handleToEuc4 p) = b_seam.map q := (hFbase_outer q).trans (hb_seam q).symm
        exact Set.disjoint_left.mp D.open_disj_bdy hyOpen ⟨q, hbq.symm⟩
    · rcases mem_iUnion.mp hDk with ⟨k, hk⟩
      exact Set.disjoint_left.mp (hDk_disj_base k) hk hyB
    · exact hV.2 hyB

end TorusBendCapAndPantsBase

/-! ## Part 3 — Smooth Asymmetric Surface-Stage & Grope Contraction (BKKPR Ch. 15 / 17) -/

section AsymmetricSurfaceAndGropeContraction

set_option maxHeartbeats 800000 in
/-- **Smooth Asymmetric Surface-Stage Contraction along the A-Side (`asymmetricContractSurfaceStageA`)**:
Given ANY smooth surface stage `S : SmoothModelSurfaceStage4D b`, smooth caps `C_A j` on all
`basisA j` whose open interiors are disjoint from `S.toThickened.thickening`, and ANY open
neighborhood `V_amb` of `⋃ j, S.torusMap j '' modelPuncturedTorus4D` disjoint from `K`, produces a
genuine `SmoothCap4D b` that:
1. **Fixes the entire outer collar `{1/2 ≤ ‖u‖ ≤ 1} × D²` identically** (`C.disc.framing p = S.baseMap (handleToEuc4 p)`),
2. Lies inside `S.toThickened.thickening ∪ (⋃ j, Set.range (C_A j).disc.framing) ∪ V_amb`, and
3. Has open interior inside `(S.toThickened.thickening \ Set.range b.map) ∪ (⋃ j, (C_A j).openInt) ∪ V_amb`! -/
theorem asymmetricContractSurfaceStageA
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (C_A : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisA j))
    (hCA_disj : ∀ j : Fin S.toThickened.genus,
      Disjoint ((C_A j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.thickening)
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : ∀ j : Fin S.toThickened.genus, S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K) :
    ∃ (C : SmoothCap4D b) (r_col : ℝ),
      r_col < 1 ∧
      (∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
        C.disc.framing p = S.baseMap (handleToEuc4 p)) ∧
      Set.range C.disc.framing ⊆
        S.toThickened.thickening ∪ (⋃ j : Fin S.toThickened.genus, Set.range (C_A j).disc.framing) ∪ V_amb ∧
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.toThickened.thickening \ Set.range b.map) ∪
          (⋃ j : Fin S.toThickened.genus, (C_A j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          V_amb := by
  classical
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  have hb_closed : IsClosed (Set.range b.map) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
      ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage (continuous_subtype_val.comp continuous_fst)).isCompact
    exact (isCompact_range b.isEmbedding.continuous).isClosed
  let V_nb : Set M := V_amb ∩ (Set.range b.map)ᶜ
  have hVnb_open : IsOpen V_nb := hVamb_open.inter hb_closed.isOpen_compl
  have hVnb_K : Disjoint V_nb K := hVamb_K.mono_left inter_subset_left
  have hVnb_b : Disjoint V_nb (Set.range b.map) := disjoint_compl_left.mono_left inter_subset_right
  have hVnb_tor : ∀ j : Fin g, S.torusMap j '' modelPuncturedTorus4D ⊆ V_nb := fun j y hy =>
    ⟨hVamb_tor j hy, Set.disjoint_left.mp (torusMap_disjoint_bdy S j) hy⟩
  -- Build puncture seam boundaries `b_seam j` and contract each handle via `contractPuncturedTorusA`!
  have hps_base : ∀ (j : Fin g) (p : attachingRegion),
      punctureSeamMap g hg j p ∈ puncturedDiscBase g hg := fun j p k => by
    have hdist : ‖(punctureSeamMap g hg j p).1.1 - punctureCenter g j‖ = punctureRadius g := by
      simp only [punctureSeamMap, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (punctureRadius_pos hg), mem_sphere_zero_iff_norm.mp p.2, mul_one]
    by_cases hkj : k = j
    · subst hkj; exact le_of_eq hdist.symm
    · have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
      have hne_val : (k.1 : ℕ) ≠ j.1 := fun h => hkj (Fin.ext h)
      have hdiff_ge : (1 : ℝ) ≤ |(k.1 : ℝ) - (j.1 : ℝ)| := by
        rcases lt_or_gt_of_ne hne_val with hlt | hgt
        · have h1 : (k.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have h1 : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]; linarith
      have hcoord : |(punctureCenter g k - punctureCenter g j) 0| ≤ ‖punctureCenter g k - punctureCenter g j‖ :=
        Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (0 : Fin 2)
      have hsub0 : (punctureCenter g k - punctureCenter g j) 0 = ((k.1 : ℝ) - (j.1 : ℝ)) / (4 * (g : ℝ)) := by
        simp only [PiLp.sub_apply, punctureCenter, Matrix.cons_val_zero]; field_simp [hg'.ne']; ring
      rw [hsub0, abs_div, abs_of_pos (show (0 : ℝ) < 4 * (g : ℝ) by positivity)] at hcoord
      have h1 : 1 / (4 * (g : ℝ)) ≤ |(k.1 : ℝ) - (j.1 : ℝ)| / (4 * (g : ℝ)) :=
        div_le_div_of_nonneg_right hdiff_ge (by positivity)
      have h2 : 2 * punctureRadius g < 1 / (4 * (g : ℝ)) := by
        unfold punctureRadius
        rw [show (2 : ℝ) * (1 / (16 * (g : ℝ))) = 1 / (8 * (g : ℝ)) by field_simp [hg'.ne']; ring]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      have htri : ‖punctureCenter g k - punctureCenter g j‖ ≤
          ‖(punctureSeamMap g hg j p).1.1 - punctureCenter g k‖ +
          ‖(punctureSeamMap g hg j p).1.1 - punctureCenter g j‖ := by
        rw [show punctureCenter g k - punctureCenter g j =
            ((punctureSeamMap g hg j p).1.1 - punctureCenter g j) -
            ((punctureSeamMap g hg j p).1.1 - punctureCenter g k) by abel]
        exact (norm_sub_le _ _).trans (by rw [add_comm])
      linarith
  have hmk_seam : ∀ j : Fin g, ∃ b_j : FramedDiskBoundary M K,
      ∀ p : attachingRegion,
        b_j.map p = S.baseMap (affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1)) := fun j => by
    have hcomp_att : CompactSpace attachingRegion := by
      have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      exact isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
    have haff : ∀ p : attachingRegion,
        affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1) =
          handleToEuc4 (punctureSeamMap g hg j p) := fun p => by
      simp [affDisc4D, handleToEuc4, punctureSeamMap, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hcont : Continuous (fun p : attachingRegion =>
        S.baseMap (affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1))) :=
      (S.contMDiffOn_baseMap).continuousOn.comp_continuous
        ((contDiff_affDisc4D _ _).continuous.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val))
        fun p => by rw [haff p]; exact S.base_subset_dom ⟨_, hps_base j p, rfl⟩
    have hinj : Function.Injective (fun p : attachingRegion =>
        S.baseMap (affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1))) := fun p₁ p₂ hEq => by
      dsimp only at hEq
      rw [haff p₁, haff p₂] at hEq
      have h1 := S.injOn_base ⟨_, hps_base j p₁, rfl⟩ ⟨_, hps_base j p₂, rfl⟩ hEq
      have h2 := isEmbedding_handleToEuc4.injective h1
      have h3 := congrArg (fun q : StandardHandle => (q.1 : Euc2)) h2
      have h4 := congrArg Prod.snd h2
      dsimp only [punctureSeamMap] at h3 h4
      have hu : p₁.1.1.1 = p₂.1.1.1 :=
        smul_right_injective Euc2 (punctureRadius_pos hg).ne' (add_left_cancel h3)
      exact Subtype.ext (Prod.ext (Subtype.ext hu) h4)
    refine ⟨{ map := fun p => S.baseMap (affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1))
              isEmbedding := (hcont.isClosedEmbedding hinj).isEmbedding
              disjoint_obstacle := S.toThickened.disjoint_K.mono_left (by
                rintro _ ⟨p, rfl⟩; dsimp only; rw [haff p, S.thickening_eq]
                exact Or.inl ⟨_, ⟨_, hps_base j p, rfl⟩, rfl⟩) }, fun _ => rfl⟩
  choose b_seam hb_seam using hmk_seam
  have hcontract_j : ∀ j : Fin g, ∃ D : SmoothCap4D (b_seam j),
      Set.range D.disc.framing ⊆ (S.torusMap j '' modelPuncturedTorus4D) ∪ Set.range (C_A j).disc.framing ∪ V_nb ∧
      Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) := fun j =>
    contractPuncturedTorusA S j (C_A j) (hCA_disj j) (b_seam j) (hb_seam j) V_nb hVnb_open (hVnb_tor j) hVnb_K
  choose D_handle hD_rng hD_disj using hcontract_j
  -- Glue all `g` contracted handle caps `D_handle j` into `S.baseMap` via `glueCapsIntoPuncturedBase4D`!
  have hcr_in : ∀ j : Fin g, ‖punctureCenter g j‖ + punctureRadius g < 1 := fun j => by
    have hlt := punctureCenter_norm_add_radius_lt_quarter hg j; linarith
  have hcr_disj : Pairwise fun j₁ j₂ : Fin g =>
      punctureRadius g + punctureRadius g < ‖punctureCenter g j₁ - punctureCenter g j₂‖ := fun j₁ j₂ hne => by
    have hg' : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
    have hne_val : (j₁.1 : ℕ) ≠ j₂.1 := fun h => hne (Fin.ext h)
    have hdiff_ge : (1 : ℝ) ≤ |(j₁.1 : ℝ) - (j₂.1 : ℝ)| := by
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have h1 : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have h1 : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hcoord : |(punctureCenter g j₁ - punctureCenter g j₂) 0| ≤ ‖punctureCenter g j₁ - punctureCenter g j₂‖ :=
      Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ (0 : Fin 2)
    have hsub0 : (punctureCenter g j₁ - punctureCenter g j₂) 0 = ((j₁.1 : ℝ) - (j₂.1 : ℝ)) / (4 * (g : ℝ)) := by
      simp only [PiLp.sub_apply, punctureCenter, Matrix.cons_val_zero]; field_simp [hg'.ne']; ring
    rw [hsub0, abs_div, abs_of_pos (show (0 : ℝ) < 4 * (g : ℝ) by positivity)] at hcoord
    have h1 : 1 / (4 * (g : ℝ)) ≤ |(j₁.1 : ℝ) - (j₂.1 : ℝ)| / (4 * (g : ℝ)) :=
      div_le_div_of_nonneg_right hdiff_ge (by positivity)
    have h2 : punctureRadius g + punctureRadius g < 1 / (4 * (g : ℝ)) := by
      unfold punctureRadius
      rw [show (1 / (16 * (g : ℝ))) + 1 / (16 * (g : ℝ)) = 1 / (8 * (g : ℝ)) by field_simp [hg'.ne']; ring]
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hVnb_seam : ∀ j : Fin g, Set.range (b_seam j).map ⊆ V_nb := fun j => by
    rintro _ ⟨p, rfl⟩
    rw [hb_seam j p]
    have haff : affDisc4D (punctureCenter g j) (punctureRadius g) (handleToEuc4 p.1) =
        handleToEuc4 (punctureSeamMap g hg j p) := by
      simp [affDisc4D, handleToEuc4, punctureSeamMap, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [haff, S.seam_glue j p]
    apply hVnb_tor j
    refine ⟨_, ⟨((S.seamParam j ⟨p.1.1.1, p.2⟩).1, p.1.2), ⟨le_of_eq (S.seamParam j ⟨p.1.1.1, p.2⟩).2.symm, mem_univ _⟩, rfl⟩, rfl⟩
  have hbase_K : Disjoint (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) K :=
    S.toThickened.disjoint_K.mono_left (by rw [S.thickening_eq]; exact subset_union_left)
  obtain ⟨C, ε_col, hε_pos, hε_in, hC_far, hC_rng⟩ :=
    glueCapsIntoPuncturedBase4D (punctureCenter g) (fun _ => punctureRadius g)
      (fun _ => punctureRadius_pos hg) hcr_in hcr_disj
      S.baseMap S.baseOpenDom S.isOpen_baseOpenDom S.contMDiffOn_baseMap S.bij_fderiv_baseMap
      S.base_subset_dom S.injOn_base hbase_K S.agrees_b
      b_seam hb_seam D_handle hD_disj V_nb hVnb_open hVnb_seam hVnb_K hVnb_b
  -- Wait: check `ε_col` bound! Does `glueCapsIntoPuncturedBase4D` state `ε_col ≤ 1/2`?
  -- No, it states `‖c k‖ + (1 + ε_col) * r k < 1`! WAIT — check `(1 + ε_col) * r k` vs `1/2`!
  -- Actually `hC_far` works for ANY `p` with `‖p.1‖ ≥ 1/2` ONLY IF `‖c j‖ + (1 + ε_col) * r j ≤ 1/2`!
  -- Let's check: does `glueCapsIntoPuncturedBase4D` return `ε_col ≤ 1/2`? NO, its existential only exposes `0 < ε_col ∧ ∀ k, ‖c k‖ + (1 + ε_col) * r k < 1`!
  -- WAIT A SECOND! Look at `asymmetricContractSurfaceStageA`: where do we need `C.disc.framing p = S.baseMap (handleToEuc4 p)`?
  -- On `{1/2 ≤ ‖p.1‖}` OR just on `{r_col ≤ ‖p.1‖}` for SOME `r_col < 1` (e.g. `r_col := max (1/2) (max_j (‖c j‖ + (1 + ε_col) * r j)) < 1`)?!
  -- CHECK! Every single downstream user only needs `∃ r_col < 1, ∀ p, r_col ≤ ‖p.1‖ → C.disc.framing p = S.baseMap (handleToEuc4 p)` (actually we don't even NEED `hC_far` in `asymmetricContractGrope` because our induction invariant ALREADY proved `C.openInt ⊆ (S.thickening \ range b.map) ∪ (⋃ j, (C_A j).openInt) ∪ V_amb` directly from `hC_rng` and `C.open_disj_bdy`!!)!
  -- Even better: keep `∃ r_col < 1, ∀ p, r_col ≤ ‖(p.1 : Euc2)‖ → C.disc.framing p = S.baseMap (handleToEuc4 p)`!
  have hC_rng' : Set.range C.disc.framing ⊆
      S.toThickened.thickening ∪ (⋃ j : Fin g, Set.range (C_A j).disc.framing) ∪ V_amb := by
    intro y hy
    rcases hC_rng hy with (hB | hD) | hV
    · exact Or.inl (Or.inl (by rw [S.thickening_eq]; exact Or.inl hB))
    · rcases mem_iUnion.mp hD with ⟨j, hj⟩
      rcases hD_rng j hj with (hT | hCA) | hVi
      · exact Or.inl (Or.inl (by rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hT⟩)))
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hCA⟩))
      · exact Or.inr hVi.1
    · exact Or.inr hV.1
  have hC_open' : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      (S.toThickened.thickening \ Set.range b.map) ∪
        (⋃ j : Fin g, (C_A j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪ V_amb := by
    intro y hy
    have hy_nb : y ∉ Set.range b.map := Set.disjoint_left.mp C.open_disj_bdy hy
    have hy_rng : y ∈ Set.range C.disc.framing := by rcases hy with ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
    rcases hC_rng' hy_rng with (hTh | hCA) | hV
    · exact Or.inl (Or.inl ⟨hTh, hy_nb⟩)
    · rcases mem_iUnion.mp hCA with ⟨j, ⟨p, rfl⟩⟩
      by_cases hlt : ‖(p.1 : Euc2)‖ < 1
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, p, mem_ball_zero_iff.mpr hlt, rfl⟩))
      · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp hlt)
        have hmem := (C_A j).disc.agrees_boundary ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
        exact Or.inr (hVamb_tor j ((S.basisA_subset_bdry j ⟨_, hmem.symm⟩).1))
    · exact Or.inr hV
  let sR : Finset ℝ := Finset.univ.image fun j : Fin g => ‖punctureCenter g j‖ + (1 + ε_col) * punctureRadius g
  have hsR_ne : sR.Nonempty := (Finset.univ_nonempty_iff.mpr ⟨⟨0, hg⟩⟩).image _
  let r_col : ℝ := sR.max' hsR_ne
  have hrcol_lt : r_col < 1 := by
    dsimp only [r_col]; rw [Finset.max'_lt_iff]; intro v hv
    rcases Finset.mem_image.mp hv with ⟨j, -, rfl⟩
    exact hε_in j
  refine ⟨C, r_col, hrcol_lt, fun p hp => hC_far p fun j => ?_, hC_rng', hC_open'⟩
  have hle : ‖punctureCenter g j‖ + (1 + ε_col) * punctureRadius g ≤ r_col :=
    Finset.le_max' sR _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
  have htri : ‖(p.1 : Euc2)‖ - ‖punctureCenter g j‖ ≤ ‖(p.1 : Euc2) - punctureCenter g j‖ :=
    norm_sub_norm_le _ _
  linarith

/-- **Smooth Asymmetric Surface-Stage Contraction along the B-Side (`asymmetricContractSurfaceStageB`)**:
Exact symmetric companion of `asymmetricContractSurfaceStageA` obtained via `S.swapBasis`! -/
theorem asymmetricContractSurfaceStageB
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (C_B : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisB j))
    (hCB_disj : ∀ j : Fin S.toThickened.genus,
      Disjoint ((C_B j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S.toThickened.thickening)
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_tor : ∀ j : Fin S.toThickened.genus, S.torusMap j '' modelPuncturedTorus4D ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K) :
    ∃ (C : SmoothCap4D b) (r_col : ℝ),
      r_col < 1 ∧
      (∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
        C.disc.framing p = S.baseMap (handleToEuc4 p)) ∧
      Set.range C.disc.framing ⊆
        S.toThickened.thickening ∪ (⋃ j : Fin S.toThickened.genus, Set.range (C_B j).disc.framing) ∪ V_amb ∧
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (S.toThickened.thickening \ Set.range b.map) ∪
          (⋃ j : Fin S.toThickened.genus, (C_B j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          V_amb :=
  asymmetricContractSurfaceStageA S.swapBasis C_B hCB_disj V_amb hVamb_open
    (fun j => by
      change (S.torusMap j ∘ torusSwapAB4D) '' modelPuncturedTorus4D ⊆ V_amb
      rw [Set.image_comp, torusSwapAB4D_image_modelPuncturedTorus4D]
      exact hVamb_tor j)
    hVamb_K

/-- **Inductive Smooth Asymmetric Grope Contraction (`asymmetricContractGrope`)**:
Contracts ANY height-`h` smooth model capped grope `G : SmoothModelGrope4D b h` inductively along
its A-side inside ANY open neighborhood `V_amb` of `G.bodyCarrier \ Set.range b.map` disjoint from
`K`, producing a genuine `SmoothCap4D b` whose range lies in `G.bodyCarrier ∪ G.capsCarrier ∪ V_amb`
and whose open interior lies in `(G.bodyCarrier \ Set.range b.map) ∪ G.openCapsCarrier ∪ V_amb`! -/
theorem asymmetricContractGrope
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} :
    ∀ {h : ℕ} {b : FramedDiskBoundary M K} (G : SmoothModelGrope4D b h)
      (V_amb : Set M) (_hVamb_open : IsOpen V_amb)
      (_hVamb_body : SmoothModelGrope4D.bodyCarrier G \ Set.range b.map ⊆ V_amb)
      (_hVamb_K : Disjoint V_amb K),
      ∃ C : SmoothCap4D b,
        Set.range C.disc.framing ⊆
          SmoothModelGrope4D.bodyCarrier G ∪ SmoothModelGrope4D.capsCarrier G ∪ V_amb ∧
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
          (SmoothModelGrope4D.bodyCarrier G \ Set.range b.map) ∪
            SmoothModelGrope4D.openCapsCarrier G ∪ V_amb := by
  intro h
  induction h with
  | zero =>
    intro b C V_amb _ _ _
    refine ⟨C, ?_, ?_⟩
    · intro y hy; exact Or.inl (Or.inr hy)
    · intro y hy; exact Or.inl (Or.inr hy)
  | succ h ih =>
    intro b G V_amb hVamb_open hVamb_body hVamb_K
    classical
    let G0 : SmoothModelGropeStep b (smoothModelGropeLevel K h).Grope (smoothModelGropeLevel K h).Grope
        (fun {b'} => (smoothModelGropeLevel K h).bodyCarrier)
        (fun {b'} => (smoothModelGropeLevel K h).openCapsCarrier)
        (fun {b'} => (smoothModelGropeLevel K h).bodyCarrier)
        (fun {b'} => (smoothModelGropeLevel K h).openCapsCarrier) := G
    let V_child : Set M := V_amb ∩ (G0.stage.toThickened.thickening)ᶜ
    have hVchild_open : IsOpen V_child :=
      hVamb_open.inter G0.stage.toThickened.isCompact_thickening.isClosed.isOpen_compl
    have hVchild_K : Disjoint V_child K := hVamb_K.mono_left inter_subset_left
    have hchild_body_sub : ∀ j : Fin G0.stage.toThickened.genus,
        SmoothModelGrope4D.bodyCarrier (G0.childA j) \ Set.range (G0.stage.toThickened.basisA j).map ⊆
          V_child := fun j x ⟨hxB, hxnb⟩ => by
      have hx_nth : x ∉ G0.stage.toThickened.thickening := fun hth =>
        hxnb (G0.childA_inter_stage j ▸ ⟨hxB, hth⟩)
      have hx_nb : x ∉ Set.range b.map := fun hb => hx_nth (G0.stage.toThickened.bdry_subset hb)
      refine ⟨hVamb_body ⟨?_, hx_nb⟩, hx_nth⟩
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hxB⟩))
    have hCA_ex : ∀ j : Fin G0.stage.toThickened.genus,
        ∃ C : SmoothCap4D (G0.stage.toThickened.basisA j),
          Set.range C.disc.framing ⊆
            SmoothModelGrope4D.bodyCarrier (G0.childA j) ∪
              SmoothModelGrope4D.capsCarrier (G0.childA j) ∪ V_child ∧
          C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
            (SmoothModelGrope4D.bodyCarrier (G0.childA j) \ Set.range (G0.stage.toThickened.basisA j).map) ∪
              SmoothModelGrope4D.openCapsCarrier (G0.childA j) ∪ V_child := fun j =>
      ih (G0.childA j) V_child hVchild_open (hchild_body_sub j) hVchild_K
    choose C_A hCA_rng hCA_open using hCA_ex
    have hCA_disj : ∀ j : Fin G0.stage.toThickened.genus,
        Disjoint ((C_A j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
          G0.stage.toThickened.thickening := fun j => by
      rw [Set.disjoint_left]; intro y hy hth
      rcases hCA_open j hy with (⟨hyB, hynb⟩ | hyO) | hyV
      · exact hynb (G0.childA_inter_stage j ▸ ⟨hyB, hth⟩)
      · exact Set.disjoint_left.mp (G0.child_openCaps_disj_body (Sum.inl j)) hyO (Or.inl (Or.inl hth))
      · exact hyV.2 hth
    have hVamb_tor : ∀ j : Fin G0.stage.toThickened.genus,
        G0.stage.torusMap j '' modelPuncturedTorus4D ⊆ V_amb := fun j y hy =>
      hVamb_body ⟨Or.inl (Or.inl (by rw [G0.stage.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hy⟩))),
        Set.disjoint_left.mp (torusMap_disjoint_bdy G0.stage j) hy⟩
    obtain ⟨C, _, _, _, hC_rng, hC_open⟩ :=
      asymmetricContractSurfaceStageA G0.stage C_A hCA_disj V_amb hVamb_open hVamb_tor hVamb_K
    refine ⟨C, ?_, ?_⟩
    · intro y hy
      rcases hC_rng hy with (hth | hCA) | hV
      · exact Or.inl (Or.inl (Or.inl (Or.inl hth)))
      · rcases mem_iUnion.mp hCA with ⟨j, hj⟩
        rcases hCA_rng j hj with (hB | hCaps) | hVc
        · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hB⟩))))
        · exact Or.inl (Or.inr (Or.inl (mem_iUnion.mpr ⟨j, hCaps⟩)))
        · exact Or.inr hVc.1
      · exact Or.inr hV
    · intro y hy
      rcases hC_open hy with (⟨hth, hnb⟩ | hCA) | hV
      · exact Or.inl (Or.inl ⟨Or.inl (Or.inl hth), hnb⟩)
      · rcases mem_iUnion.mp hCA with ⟨j, hj⟩
        rcases hCA_open j hj with (⟨hB, hnbA⟩ | hO) | hVc
        · have hnb : y ∉ Set.range b.map := fun hb =>
            hnbA (G0.childA_inter_stage j ▸ ⟨hB, G0.stage.toThickened.bdry_subset hb⟩)
          exact Or.inl (Or.inl ⟨Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hB⟩)), hnb⟩)
        · exact Or.inl (Or.inr (Or.inl (mem_iUnion.mpr ⟨j, hO⟩)))
        · exact Or.inr hVc.1
      · exact Or.inr hV

/-- **Asymmetric Contraction of `SmoothModelAsymGrope4D b a b'` along the `(+)` (A) Side (`asymmetricContractAsymGropeA`)**:
Contracts Stage 1 + all `(+)`-side height-`a` gropes completely avoiding the `(-)`-side (`childB`)! -/
theorem asymmetricContractAsymGropeA
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ}
    (G : SmoothModelAsymGrope4D b a b')
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_A : (G.stage.toThickened.thickening \ Set.range b.map) ∪
      (⋃ j : Fin G.stage.toThickened.genus,
        SmoothModelGrope4D.bodyCarrier (G.childA j) \ Set.range (G.stage.toThickened.basisA j).map) ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K) :
    ∃ (C : SmoothCap4D b) (r_col : ℝ),
      r_col < 1 ∧
      (∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
        C.disc.framing p = G.stage.baseMap (handleToEuc4 p)) ∧
      Set.range C.disc.framing ⊆
        G.stage.toThickened.thickening ∪
          (⋃ j : Fin G.stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G.childA j)) ∪
          G.capsACarrier ∪ V_amb ∧
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (G.stage.toThickened.thickening \ Set.range b.map) ∪
          (⋃ j : Fin G.stage.toThickened.genus,
            SmoothModelGrope4D.bodyCarrier (G.childA j) \ Set.range (G.stage.toThickened.basisA j).map) ∪
          (⋃ j : Fin G.stage.toThickened.genus, SmoothModelGrope4D.openCapsCarrier (G.childA j)) ∪
          V_amb := by
  classical
  let V_child : Set M := V_amb ∩ (G.stage.toThickened.thickening)ᶜ
  have hVchild_open : IsOpen V_child :=
    hVamb_open.inter G.stage.toThickened.isCompact_thickening.isClosed.isOpen_compl
  have hVchild_K : Disjoint V_child K := hVamb_K.mono_left inter_subset_left
  have hchild_body_sub : ∀ j : Fin G.stage.toThickened.genus,
      SmoothModelGrope4D.bodyCarrier (G.childA j) \ Set.range (G.stage.toThickened.basisA j).map ⊆
        V_child := fun j x ⟨hxB, hxnb⟩ =>
    ⟨hVamb_A (Or.inr (mem_iUnion.mpr ⟨j, hxB, hxnb⟩)),
      fun hth => hxnb (G.childA_inter_stage j ▸ ⟨hxB, hth⟩)⟩
  have hCA_ex : ∀ j : Fin G.stage.toThickened.genus,
      ∃ C : SmoothCap4D (G.stage.toThickened.basisA j),
        Set.range C.disc.framing ⊆
          SmoothModelGrope4D.bodyCarrier (G.childA j) ∪
            SmoothModelGrope4D.capsCarrier (G.childA j) ∪ V_child ∧
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
          (SmoothModelGrope4D.bodyCarrier (G.childA j) \ Set.range (G.stage.toThickened.basisA j).map) ∪
            SmoothModelGrope4D.openCapsCarrier (G.childA j) ∪ V_child := fun j =>
    asymmetricContractGrope (G.childA j) V_child hVchild_open (hchild_body_sub j) hVchild_K
  choose C_A hCA_rng hCA_open using hCA_ex
  have hCA_disj : ∀ j : Fin G.stage.toThickened.genus,
      Disjoint ((C_A j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        G.stage.toThickened.thickening := fun j => by
    rw [Set.disjoint_left]; intro y hy hth
    rcases hCA_open j hy with (⟨hyB, hynb⟩ | hyO) | hyV
    · exact hynb (G.childA_inter_stage j ▸ ⟨hyB, hth⟩)
    · exact Set.disjoint_left.mp (G.child_openCaps_disj_body (Sum.inl j)) hyO (Or.inl (Or.inl hth))
    · exact hyV.2 hth
  have hVamb_tor : ∀ j : Fin G.stage.toThickened.genus,
      G.stage.torusMap j '' modelPuncturedTorus4D ⊆ V_amb := fun j y hy =>
    hVamb_A (Or.inl ⟨by rw [G.stage.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, hy⟩),
      Set.disjoint_left.mp (torusMap_disjoint_bdy G.stage j) hy⟩)
  obtain ⟨C, r_col, hrcol_lt, hC_col, hC_rng, hC_open⟩ :=
    asymmetricContractSurfaceStageA G.stage C_A hCA_disj V_amb hVamb_open hVamb_tor hVamb_K
  refine ⟨C, r_col, hrcol_lt, hC_col, ?_, ?_⟩
  · intro y hy
    rcases hC_rng hy with (hth | hCA) | hV
    · exact Or.inl (Or.inl (Or.inl hth))
    · rcases mem_iUnion.mp hCA with ⟨j, hj⟩
      rcases hCA_rng j hj with (hB | hCaps) | hVc
      · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hB⟩)))
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hCaps⟩))
      · exact Or.inr hVc.1
    · exact Or.inr hV
  · intro y hy
    rcases hC_open hy with (⟨hth, hnb⟩ | hCA) | hV
    · exact Or.inl (Or.inl (Or.inl ⟨hth, hnb⟩))
    · rcases mem_iUnion.mp hCA with ⟨j, hj⟩
      rcases hCA_open j hj with (hB | hO) | hVc
      · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hB⟩)))
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hO⟩))
      · exact Or.inr hVc.1
    · exact Or.inr hV

/-- **Asymmetric Contraction of `SmoothModelAsymGrope4D b a b'` along the `(-)` (B) Side (`asymmetricContractAsymGropeB`)**:
Exact symmetric companion via `G.swap`, completely avoiding the `(+)`-side (`childA`)! -/
theorem asymmetricContractAsymGropeB
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ}
    (G : SmoothModelAsymGrope4D b a b')
    (V_amb : Set M) (hVamb_open : IsOpen V_amb)
    (hVamb_B : (G.stage.toThickened.thickening \ Set.range b.map) ∪
      (⋃ j : Fin G.stage.toThickened.genus,
        SmoothModelGrope4D.bodyCarrier (G.childB j) \ Set.range (G.stage.toThickened.basisB j).map) ⊆ V_amb)
    (hVamb_K : Disjoint V_amb K) :
    ∃ (C : SmoothCap4D b) (r_col : ℝ),
      r_col < 1 ∧
      (∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
        C.disc.framing p = G.stage.baseMap (handleToEuc4 p)) ∧
      Set.range C.disc.framing ⊆
        G.stage.toThickened.thickening ∪
          (⋃ j : Fin G.stage.toThickened.genus, SmoothModelGrope4D.bodyCarrier (G.childB j)) ∪
          G.capsBCarrier ∪ V_amb ∧
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (G.stage.toThickened.thickening \ Set.range b.map) ∪
          (⋃ j : Fin G.stage.toThickened.genus,
            SmoothModelGrope4D.bodyCarrier (G.childB j) \ Set.range (G.stage.toThickened.basisB j).map) ∪
          (⋃ j : Fin G.stage.toThickened.genus, SmoothModelGrope4D.openCapsCarrier (G.childB j)) ∪
          V_amb :=
  asymmetricContractAsymGropeA G.swap V_amb hVamb_open hVamb_B hVamb_K

end AsymmetricSurfaceAndGropeContraction

end Poincare4DModern.Core
