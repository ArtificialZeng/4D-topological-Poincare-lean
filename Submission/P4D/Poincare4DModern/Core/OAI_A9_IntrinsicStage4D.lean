import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_A9_SeamGluing4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Part (b) Module 2A — Intrinsic OAI Stage Embedding for Any `SmoothModelSurfaceStage4D` (`OAI_A9_IntrinsicStage4D`)

Realizes ANY `SmoothModelSurfaceStage4D b` on ANY smooth 4-manifold `M` (no ambient Euclidean chart
assumption) as an intrinsic smooth embedding `Ψ : C.ambientSurface × ℂ → M` over scaled OAI handle
sites `C = oaiHandleSites_scaled_A9 g hg scale`:

1. **Scaled `HandleSites` & Extended-Annulus Reparametrization (`exists_oaiHandleSites_scaledReparam_A9`)**:
   Maps each scaled site disk `p_j` (`radius = scale * punctureRadius g`, `0 < scale ≤ 1/2`) affinely
   onto the native puncture disk over the ENTIRE extended ball `‖w‖ ≤ 15/8` (`> 7/4`), fixing
   `{7/8 ≤ ‖u‖}` identically.
2. **Reversed Circle Collar Isotopy (`circleCollarIsoRev_A9`) & `O(2)` Normal-Frame Bridge
   (`exists_oaiNormalBridge_A9`)**:
   - `circleCollarIsoRev_A9 H := sphereInversion ∘ circleCollarIso_A9 H ∘ sphereInversion`:
     fixes `{0 < ‖z‖ ≤ 4/7}` identically and matches `f` on `{4/5 ≤ ‖z‖}`.
   - `exists_oaiNormalBridge_A9`: smoothly connects `oaiEuc2Iso.symm` on `{r ≥ 3/4}` to
     `w ↦ (w.re, ±w.im)` on `{r ≤ 1/2}` inside `O(2)` (handling the opaque `stdOrthonormalBasis`).
3. **Automatic Seam Regularity & 4D Seam Gluing (`exists_stage_seam_diffeo_A9`, `exists_stage_seam_glued_A9`)**:
   Extracts `oriPos j : Bool` and a positive `C^∞` lift `H_pos j` from `S.seamParam j` (allowing
   base reflection `reflBase : Bool` via `euc2Refl1_A9`), then glues `S.torusMap j` (on `1/2 ≤ ‖z‖ ≤ 1`)
   to `S.baseMap` (on `1 ≤ ‖z‖ ≤ 15/8`) using `exists_glued_4d_annulus_seam_A9`.
4. **Intrinsic Stage Embedding (`IntrinsicOAIStageEmbedding_A9`, `exists_intrinsic_oai_stage_embedding_A9`)
   & Chart-Cancellation Bridge (`pullback_by_oai_framedSurface_A9`)**.

Zero `sorry`, zero non-standard axioms, zero `instance` declarations (Decision 11).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology Manifold ContDiff Real

/-! ## Section 1 — Scaled `HandleSites`, Extended Reparametrization, Reversed Circle Collar & `O(2)` Bridge -/

/-- Scaled OAI handle site at `punctureCenter g j` with radius `scale * punctureRadius g`. -/
def oaiHandleSite_scaled_A9 (g : ℕ) (hg : 1 ≤ g) (scale : ℝ) (hs0 : 0 < scale) (j : Fin g) :
    ScaledDisk :=
  ⟨oaiEuc2Iso (punctureCenter g j), scale * punctureRadius g,
    mul_pos hs0 (punctureRadius_pos hg)⟩

@[simp] lemma oaiHandleSite_scaled_A9_center (g : ℕ) (hg : 1 ≤ g) (scale : ℝ) (hs0 : 0 < scale)
    (j : Fin g) :
    (oaiHandleSite_scaled_A9 g hg scale hs0 j).center = oaiEuc2Iso (punctureCenter g j) := rfl

@[simp] lemma oaiHandleSite_scaled_A9_radius (g : ℕ) (hg : 1 ≤ g) (scale : ℝ) (hs0 : 0 < scale)
    (j : Fin g) :
    (oaiHandleSite_scaled_A9 g hg scale hs0 j).radius = scale * punctureRadius g := rfl

lemma oaiHandleSite_scaled_A9_parametrize (g : ℕ) (hg : 1 ≤ g) (scale : ℝ) (hs0 : 0 < scale)
    (j : Fin g) (u : Euc2) :
    (oaiHandleSite_scaled_A9 g hg scale hs0 j).parametrize (oaiEuc2Iso u) =
      oaiEuc2Iso (punctureCenter g j + (scale * punctureRadius g) • u) := by
  simp [ScaledDisk.parametrize, oaiHandleSite_scaled_A9]

lemma oaiHandleSite_scaled_A9_inverse_norm (g : ℕ) (hg : 1 ≤ g) (scale : ℝ) (hs0 : 0 < scale)
    (j : Fin g) (u : Euc2) :
    ‖(oaiHandleSite_scaled_A9 g hg scale hs0 j).inverse.parametrize (oaiEuc2Iso u)‖ =
      ‖u - punctureCenter g j‖ / (scale * punctureRadius g) := by
  have hr : 0 < scale * punctureRadius g := mul_pos hs0 (punctureRadius_pos hg)
  have heq : (oaiHandleSite_scaled_A9 g hg scale hs0 j).inverse.parametrize (oaiEuc2Iso u) =
      (scale * punctureRadius g)⁻¹ • (oaiEuc2Iso u - oaiEuc2Iso (punctureCenter g j)) := by
    change (-(scale * punctureRadius g)⁻¹) • oaiEuc2Iso (punctureCenter g j) +
      (scale * punctureRadius g)⁻¹ • oaiEuc2Iso u = _
    rw [neg_smul, smul_sub]; abel
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← map_sub,
    LinearIsometryEquiv.norm_map, div_eq_inv_mul]

lemma oaiHandleSite_scaled_A9_mem_doubleDisk_iff (g : ℕ) (hg : 1 ≤ g) (scale : ℝ) (hs0 : 0 < scale)
    (j : Fin g) (u : Euc2) :
    oaiEuc2Iso u ∈ (oaiHandleSite_scaled_A9 g hg scale hs0 j).doubleDisk ↔
      ‖u - punctureCenter g j‖ ≤ 2 * (scale * punctureRadius g) := by
  have hr : 0 < scale * punctureRadius g := mul_pos hs0 (punctureRadius_pos hg)
  rw [ScaledDisk.doubleDisk, ScaledDisk.mem_image_iff, closedDisk_mem,
    oaiHandleSite_scaled_A9_inverse_norm, div_le_iff₀ hr]

lemma oaiHandleSite_scaled_A9_injective (g : ℕ) (hg : 1 ≤ g) (scale : ℝ) (hs0 : 0 < scale) :
    Injective (oaiHandleSite_scaled_A9 g hg scale hs0) := by
  intro i j h
  by_contra hne
  have hcent : punctureCenter g i = punctureCenter g j :=
    oaiEuc2Iso.injective (congrArg ScaledDisk.center h)
  have hs := punctureCenter_sep hg hne
  rw [hcent, sub_self, norm_zero] at hs
  linarith [punctureRadius_pos hg]

/-- Scaled OAI `HandleSites` for any `0 < scale ≤ 1/2`. -/
def oaiHandleSites_scaled_A9 (g : ℕ) (hg : 1 ≤ g) (scale : ℝ) (hs0 : 0 < scale) (hs2 : scale ≤ 1 / 2) :
    HandleSites where
  sites := range (oaiHandleSite_scaled_A9 g hg scale hs0)
  finite := finite_range _
  disjoint := by
    intro p hp q hq hpq
    rcases hp with ⟨i, rfl⟩
    rcases hq with ⟨j, rfl⟩
    have hij : i ≠ j := fun h => hpq (congrArg (oaiHandleSite_scaled_A9 g hg scale hs0) h)
    refine Set.disjoint_left.mpr fun z hzi hzj => ?_
    let u := oaiEuc2Iso.symm z
    have hzu : oaiEuc2Iso u = z := oaiEuc2Iso.apply_symm_apply z
    rw [← hzu, oaiHandleSite_scaled_A9_mem_doubleDisk_iff] at hzi hzj
    have hsep := punctureCenter_sep hg hij
    have htri : ‖punctureCenter g i - punctureCenter g j‖ ≤
        ‖u - punctureCenter g i‖ + ‖u - punctureCenter g j‖ := by
      have h1 : punctureCenter g i - punctureCenter g j =
          (u - punctureCenter g j) - (u - punctureCenter g i) := by abel
      rw [h1]
      exact (norm_sub_le _ _).trans (by linarith)
    have hr : 0 < punctureRadius g := punctureRadius_pos hg
    nlinarith
  contained := by
    intro p hp z hz
    rcases hp with ⟨j, rfl⟩
    let u := oaiEuc2Iso.symm z
    have hzu : oaiEuc2Iso u = z := oaiEuc2Iso.apply_symm_apply z
    rw [← hzu, oaiHandleSite_scaled_A9_mem_doubleDisk_iff] at hz
    have hr : 0 < punctureRadius g := punctureRadius_pos hg
    have hle : ‖u - punctureCenter g j‖ ≤ punctureRadius g := by nlinarith
    have hlt := punctureBall_norm_lt_quarter hg j hle
    rw [mem_ball_zero_iff, ← hzu, LinearIsometryEquiv.norm_map]
    linarith

def oaiHandleSites_scaled_A9_equiv (g : ℕ) (hg : 1 ≤ g) (scale : ℝ) (hs0 : 0 < scale)
    (hs2 : scale ≤ 1 / 2) :
    Fin g ≃ (oaiHandleSites_scaled_A9 g hg scale hs0 hs2).sites :=
  Equiv.ofBijective (fun j => ⟨oaiHandleSite_scaled_A9 g hg scale hs0 j, ⟨j, rfl⟩⟩)
    ⟨fun _ _ h => oaiHandleSite_scaled_A9_injective g hg scale hs0 (congrArg Subtype.val h),
     fun ⟨_, j, hj⟩ => ⟨j, Subtype.ext hj⟩⟩

lemma oaiHandleSites_scaled_A9_mem_puncturedDisk_iff (g : ℕ) (hg : 1 ≤ g) (scale : ℝ)
    (hs0 : 0 < scale) (hs2 : scale ≤ 1 / 2) (u : Euc2) :
    oaiEuc2Iso u ∈ (oaiHandleSites_scaled_A9 g hg scale hs0 hs2).puncturedDisk ↔
      ‖u‖ ≤ 1 ∧ ∀ j : Fin g, scale * punctureRadius g ≤ ‖u - punctureCenter g j‖ := by
  have hr : 0 < scale * punctureRadius g := mul_pos hs0 (punctureRadius_pos hg)
  rw [HandleSites.puncturedDisk, mem_inter_iff, mem_closedUnitDisk_iff,
    LinearIsometryEquiv.norm_map, HandleSites.mem_puncturedPlane_iff]
  constructor
  · rintro ⟨hu, hp⟩
    refine ⟨hu, fun j => ?_⟩
    have h1 := hp (oaiHandleSite_scaled_A9 g hg scale hs0 j) ⟨j, rfl⟩
    rw [oaiHandleSite_scaled_A9_inverse_norm, le_div_iff₀ hr, one_mul] at h1
    exact h1
  · rintro ⟨hu, hj⟩
    refine ⟨hu, fun p hp => ?_⟩
    rcases hp with ⟨j, rfl⟩
    rw [oaiHandleSite_scaled_A9_inverse_norm, le_div_iff₀ hr, one_mul]
    exact hj j

/-- Extended-annulus base reparametrization: for any `0 < scale ≤ 1/2`, gives a global `C^∞`
diffeomorphism `ψ : SmoothEucDiffeo 2` fixing `{‖u‖ ≥ 7/8}` identically and mapping
`c j + (scale * r) • w ↦ c j + r • w` affinely for ALL `‖w‖ ≤ 15/8` (`> 7/4`)! -/
theorem exists_oaiHandleSites_scaledReparam_A9 (g : ℕ) (hg : 1 ≤ g)
    {scale : ℝ} (hs0 : 0 < scale) (hs2 : scale ≤ 1 / 2) :
    ∃ ψ : SmoothEucDiffeo 2,
      (∀ u : Euc2, 7 / 8 ≤ ‖u‖ → ψ.toEquiv u = u) ∧
      (∀ j : Fin g, ∀ w : Euc2, ‖w‖ ≤ 15 / 8 →
        ψ.toEquiv (punctureCenter g j + (scale * punctureRadius g) • w) =
          punctureCenter g j + punctureRadius g • w) ∧
      (∀ u : Euc2, ‖ψ.toEquiv u‖ ≤ 1 ↔ ‖u‖ ≤ 1) ∧
      (∀ j : Fin g, ∀ u : Euc2,
        punctureRadius g ≤ ‖ψ.toEquiv u - punctureCenter g j‖ ↔
          scale * punctureRadius g ≤ ‖u - punctureCenter g j‖) ∧
      (∀ j : Fin g, ∀ u : Euc2,
        ‖ψ.toEquiv u - punctureCenter g j‖ = punctureRadius g ↔
          ‖u - punctureCenter g j‖ = scale * punctureRadius g) ∧
      (∀ j : Fin g, ∀ u : Euc2,
        ‖ψ.toEquiv u - punctureCenter g j‖ ≤ (15 / 8 : ℝ) * punctureRadius g ↔
          ‖u - punctureCenter g j‖ ≤ (15 / 8 : ℝ) * (scale * punctureRadius g)) := by
  let c := punctureCenter g
  let r := punctureRadius g
  let r_out : ℝ := (15 / 8 : ℝ) * r
  let r_in : ℝ := (15 / 8 : ℝ) * (scale * r)
  have hr : 0 < r := punctureRadius_pos hg
  have hrout : 0 < r_out := by dsimp [r_out]; positivity
  have hrin : 0 < r_in := by dsimp [r_in]; positivity
  have hc (j : Fin g) : ‖c j‖ + r < 1 / 4 := punctureCenter_norm_add_radius_lt_quarter hg j
  have hcout (j : Fin g) : ‖c j‖ + r_out < 1 / 2 := by
    have hr14 : r < 1 / 4 := by linarith [hc j, norm_nonneg (c j)]
    dsimp [r_out]; linarith [hc j]
  have hcin (j : Fin g) : ‖c j‖ + r_in < 1 / 2 := by
    have hle : r_in ≤ r_out := by dsimp [r_in, r_out]; nlinarith
    linarith [hcout j]
  have hsep_out (i j : Fin g) (hij : i ≠ j) : 2 * r_out < ‖c i - c j‖ := by
    have h := punctureCenter_sep hg hij
    change 4 * r ≤ ‖c i - c j‖ at h
    dsimp [r_out]; linarith
  have hsep_in (i j : Fin g) (hij : i ≠ j) : 2 * r_in < ‖c i - c j‖ := by
    have hle : r_in ≤ r_out := by dsimp [r_in, r_out]; nlinarith
    linarith [hsep_out i j hij]
  obtain ⟨ψ, hfix, hmap_raw⟩ := exists_2d_disc_moving_diffeo
    (η := 1 / 2) (by norm_num) (by norm_num) c c (fun _ => r_out) (fun _ => r_in)
    (fun _ => hrout) (fun _ => hrin) (fun j => by linarith [hcout j]) (fun j => by linarith [hcin j])
    (fun i j hij => by linarith [hsep_out i j hij]) (fun i j hij => by linarith [hsep_in i j hij])
  have hfix' (u : Euc2) (hu : 7 / 8 ≤ ‖u‖) : ψ.toEquiv u = u := hfix u (by linarith)
  have hmap (j : Fin g) (w : Euc2) (hw : ‖w‖ ≤ 15 / 8) :
      ψ.toEquiv (c j + (scale * r) • w) = c j + r • w := by
    let w' : Euc2 := (8 / 15 : ℝ) • w
    have hw' : ‖w'‖ ≤ 1 := by
      dsimp [w']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
    have hM := hmap_raw j w' hw'
    have h1 : r_in • w' = (scale * r) • w := by
      dsimp [r_in, w']; rw [smul_smul]; congr 1; ring
    have h2 : r_out • w' = r • w := by
      dsimp [r_out, w']; rw [smul_smul]; congr 1; ring
    rwa [h1, h2] at hM
  have hunit (u : Euc2) : ‖ψ.toEquiv u‖ ≤ 1 ↔ ‖u‖ ≤ 1 := by
    constructor <;> intro h
    · by_contra hgt; push Not at hgt; rw [hfix' u (by linarith)] at h; linarith
    · by_contra hgt; push Not at hgt
      have hEq : ψ.toEquiv u = u := ψ.toEquiv.injective (hfix' (ψ.toEquiv u) (by linarith))
      rw [hEq] at hgt; linarith
  have hscale_iff (t : ℝ) (ht0 : 0 < t) (ht : t ≤ 15 / 8) (j : Fin g) (u : Euc2) :
      ‖ψ.toEquiv u - c j‖ ≤ t * r ↔ ‖u - c j‖ ≤ t * (scale * r) := by
    constructor
    · intro hle
      let w : Euc2 := r⁻¹ • (ψ.toEquiv u - c j)
      have hw : ‖w‖ ≤ 15 / 8 := by
        dsimp [w]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_eq_div, div_le_iff₀ hr]
        nlinarith
      have hEq : c j + r • w = ψ.toEquiv u := by
        dsimp [w]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
      have hM := hmap j w hw
      rw [hEq] at hM
      have hu := ψ.toEquiv.injective hM
      rw [← hu, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hs0 hr)]
      have hw_t : ‖w‖ ≤ t := by
        dsimp [w]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_eq_div, div_le_iff₀ hr]
        exact hle
      nlinarith [mul_pos hs0 hr]
    · intro hle
      let w : Euc2 := (scale * r)⁻¹ • (u - c j)
      have hsr : 0 < scale * r := mul_pos hs0 hr
      have hw_t : ‖w‖ ≤ t := by
        dsimp [w]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsr, inv_mul_eq_div, div_le_iff₀ hsr]
        exact hle
      have hu : c j + (scale * r) • w = u := by
        dsimp [w]; rw [smul_smul, mul_inv_cancel₀ hsr.ne', one_smul, add_sub_cancel]
      rw [← hu, hmap j w (hw_t.trans ht), add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      nlinarith
  have hball (j : Fin g) (u : Euc2) : ‖ψ.toEquiv u - c j‖ < r ↔ ‖u - c j‖ < scale * r := by
    have hsr : 0 < scale * r := mul_pos hs0 hr
    constructor
    · intro hlt
      let w : Euc2 := r⁻¹ • (ψ.toEquiv u - c j)
      have hw : ‖w‖ < 1 := by
        dsimp [w]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_eq_div, div_lt_one hr]
        exact hlt
      have hEq : c j + r • w = ψ.toEquiv u := by
        dsimp [w]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
      have hM := hmap j w (by linarith)
      rw [hEq] at hM
      have hu := ψ.toEquiv.injective hM
      rw [← hu, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hsr]
      nlinarith
    · intro hlt
      let w : Euc2 := (scale * r)⁻¹ • (u - c j)
      have hw : ‖w‖ < 1 := by
        dsimp [w]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsr, inv_mul_eq_div, div_lt_one hsr]
        exact hlt
      have hu : c j + (scale * r) • w = u := by
        dsimp [w]; rw [smul_smul, mul_inv_cancel₀ hsr.ne', one_smul, add_sub_cancel]
      rw [← hu, hmap j w (by linarith), add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      nlinarith
  have hsphere (j : Fin g) (u : Euc2) : ‖ψ.toEquiv u - c j‖ = r ↔ ‖u - c j‖ = scale * r := by
    have h1 := hscale_iff 1 zero_lt_one (by norm_num) j u
    simp only [one_mul] at h1
    have h2 := hball j u
    constructor <;> intro h
    · exact le_antisymm (h1.mp h.le) (not_lt.mp fun hlt => h.not_lt (h2.mpr hlt))
    · exact le_antisymm (h1.mpr h.le) (not_lt.mp fun hlt => h.not_lt (h2.mp hlt))
  exact ⟨ψ, hfix', hmap, hunit, fun j u => not_lt.symm.trans ((not_congr (hball j u)).trans not_lt),
    hsphere, hscale_iff (15 / 8) (by norm_num) le_rfl⟩

/-- Reversed circle-collar diffeomorphism on `{z : ℂ | z ≠ 0}`: fixes `{0 < ‖z‖ ≤ 4/7}` identically
and equals `‖z‖ • f (radialDirection z)` for `{4/5 ≤ ‖z‖}`. -/
def circleCollarIsoRev_A9 (H : ℝ → ℝ) (z : ℂ) : ℂ :=
  sphereInversion (circleCollarIso_A9 H (sphereInversion z))

lemma circleCollarIsoRev_A9_norm (H : ℝ → ℝ) {z : ℂ} (_hz : z ≠ 0) :
    ‖circleCollarIsoRev_A9 H z‖ = ‖z‖ := by
  unfold circleCollarIsoRev_A9
  rw [norm_inversion, circleCollarIso_A9_norm, norm_inversion, inv_inv]

lemma circleCollarIsoRev_A9_eq_id {H : ℝ → ℝ} {z : ℂ} (hz : z ≠ 0) (hle : ‖z‖ ≤ 4 / 7) :
    circleCollarIsoRev_A9 H z = z := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hinv : 7 / 4 ≤ ‖sphereInversion z‖ := by
    rw [norm_inversion, le_inv_comm₀ (by norm_num) hzpos]; linarith
  unfold circleCollarIsoRev_A9
  rw [circleCollarIso_A9_eq_id hinv, inversion_inversion]

lemma circleCollarIsoRev_A9_eq_circle_map {H : ℝ → ℝ} {f : unitCircle → unitCircle}
    (hf : ∀ t : ℝ, f (circleParam t) = circleParam (H t))
    {z : ℂ} (hge : 4 / 5 ≤ ‖z‖) :
    circleCollarIsoRev_A9 H z = (‖z‖ : ℂ) * (f (radialDirection z)).val := by
  have hzpos : 0 < ‖z‖ := by linarith
  have hz : z ≠ 0 := norm_ne_zero_iff.mp hzpos.ne'
  have hinv_ne : sphereInversion z ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_inversion]; exact (inv_pos.mpr hzpos).ne'
  have hinv_le : ‖sphereInversion z‖ ≤ 5 / 4 := by
    rw [norm_inversion, inv_le_comm₀ hzpos (by norm_num)]; linarith
  have hrad_inv : radialDirection (sphereInversion z) = radialDirection z := by
    apply Subtype.ext
    have h1 := scale_radialDirection z
    have h2 := scale_radialDirection (sphereInversion z)
    rw [norm_inversion] at h2
    have hinv_def : sphereInversion z = (‖z‖⁻¹ ^ 2 : ℝ) • z := by
      simp [sphereInversion, sq, Complex.real_smul]
    have hmul : (‖z‖⁻¹ : ℝ) • (radialDirection (sphereInversion z)).val =
        (‖z‖⁻¹ : ℝ) • (radialDirection z).val := by
      rw [h2, hinv_def]
      conv_lhs => arg 2; rw [← h1]
      rw [smul_smul, sq, mul_assoc, inv_mul_cancel₀ hzpos.ne', mul_one]
    exact smul_right_injective ℂ (inv_ne_zero hzpos.ne') hmul
  unfold circleCollarIsoRev_A9
  rw [circleCollarIso_A9_eq_circle_map hf hinv_ne hinv_le, hrad_inv, norm_inversion]
  have hf_norm : ‖(f (radialDirection z)).val‖ = 1 := mem_sphere_zero_iff_norm.mp (f (radialDirection z)).2
  have hn_eq : ‖(↑‖z‖⁻¹ : ℂ) * (f (radialDirection z)).val‖ = ‖z‖⁻¹ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzpos), hf_norm, mul_one]
  simp only [sphereInversion, hn_eq]
  rw [← Complex.real_smul, smul_smul, inv_pow, inv_inv, sq, mul_assoc, mul_inv_cancel₀ hzpos.ne', mul_one,
    Complex.real_smul]

private lemma sphereInversion_contDiffOn_A9 :
    ContDiffOn ℝ ∞ sphereInversion {z : ℂ | z ≠ 0} := by
  intro z hz
  have hsq : ContDiff ℝ ∞ (fun w : ℂ => ‖w‖ ^ 2) := by
    have heq : (fun w : ℂ => ‖w‖ ^ 2) = fun w : ℂ => w.re * w.re + w.im * w.im := funext fun w => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [heq]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hne : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  exact ((hsq.contDiffAt.inv hne).smul contDiffAt_id).contDiffWithinAt

lemma circleCollarIsoRev_A9_contDiffOn {H : ℝ → ℝ} (hH_cd : ContDiff ℝ ∞ H)
    (hH_per : ∀ t, H (t + 1) = H t + 1) :
    ContDiffOn ℝ ∞ (circleCollarIsoRev_A9 H) {z : ℂ | z ≠ 0} := by
  have hmap1 : MapsTo sphereInversion {z : ℂ | z ≠ 0} {z : ℂ | z ≠ 0} := fun z hz => by
    show sphereInversion z ≠ 0
    rw [← norm_ne_zero_iff, norm_inversion]; exact inv_ne_zero (norm_ne_zero_iff.mpr hz)
  have hmap2 : MapsTo (circleCollarIso_A9 H ∘ sphereInversion) {z : ℂ | z ≠ 0} {z : ℂ | z ≠ 0} := fun z hz => by
    show circleCollarIso_A9 H (sphereInversion z) ≠ 0
    rw [← norm_ne_zero_iff, circleCollarIso_A9_norm, norm_inversion]
    exact inv_ne_zero (norm_ne_zero_iff.mpr hz)
  exact sphereInversion_contDiffOn_A9.comp
    ((circleCollarIso_A9_contDiffOn hH_cd hH_per).comp sphereInversion_contDiffOn_A9 hmap1) hmap2

lemma circleCollarIsoRev_A9_injOn {H : ℝ → ℝ} (hH_cd : ContDiff ℝ ∞ H)
    (hH_pos : ∀ t, 0 < deriv H t) (hH_per : ∀ t, H (t + 1) = H t + 1) :
    InjOn (circleCollarIsoRev_A9 H) {z : ℂ | z ≠ 0} := by
  intro z₁ hz₁ z₂ hz₂ hEq
  have h1 : sphereInversion z₁ ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_inversion]; exact inv_ne_zero (norm_ne_zero_iff.mpr hz₁)
  have h2 : sphereInversion z₂ ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_inversion]; exact inv_ne_zero (norm_ne_zero_iff.mpr hz₂)
  have hEq' := congrArg sphereInversion hEq
  dsimp only [circleCollarIsoRev_A9] at hEq'
  rw [inversion_inversion, inversion_inversion] at hEq'
  have hinv := circleCollarIso_A9_injOn hH_cd hH_pos hH_per h1 h2 hEq'
  have hEq'' := congrArg sphereInversion hinv
  rwa [inversion_inversion, inversion_inversion] at hEq''

lemma circleCollarIsoRev_A9_bijective_fderiv {H : ℝ → ℝ} (hH_cd : ContDiff ℝ ∞ H)
    (hH_pos : ∀ t, 0 < deriv H t) (hH_per : ∀ t, H (t + 1) = H t + 1)
    {z : ℂ} (hz : z ≠ 0) :
    Function.Bijective (fderiv ℝ (circleCollarIsoRev_A9 H) z) := by
  have hinv_bij : ∀ w : ℂ, w ≠ 0 → Function.Bijective (fderiv ℝ sphereInversion w) := fun w hw => by
    have hinv_w : sphereInversion w ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_inversion]; exact inv_ne_zero (norm_ne_zero_iff.mpr hw)
    have hdiff1 := (sphereInversion_contDiffOn_A9.contDiffAt (isOpen_ne.mem_nhds hw)).differentiableAt (by simp)
    have hdiff2 := (sphereInversion_contDiffOn_A9.contDiffAt (isOpen_ne.mem_nhds hinv_w)).differentiableAt (by simp)
    have hcomp : (sphereInversion ∘ sphereInversion) =ᶠ[𝓝 w] id :=
      Eventually.of_forall fun q => inversion_inversion q
    have hfd := hcomp.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp w hdiff2 hdiff1, fderiv_id] at hfd
    have hi : Function.Injective (fderiv ℝ sphereInversion w) := fun u v huv => by
      have ha (x : ℂ) : fderiv ℝ sphereInversion (sphereInversion w) (fderiv ℝ sphereInversion w x) = x :=
        congrArg (fun L : ℂ →L[ℝ] ℂ => L x) hfd
      rw [← ha u, ← ha v, huv]
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
  have h1 : sphereInversion z ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_inversion]; exact inv_ne_zero (norm_ne_zero_iff.mpr hz)
  have h2 : circleCollarIso_A9 H (sphereInversion z) ≠ 0 := by
    rw [← norm_ne_zero_iff, circleCollarIso_A9_norm]; exact norm_ne_zero_iff.mpr h1
  have hd1 := (sphereInversion_contDiffOn_A9.contDiffAt (isOpen_ne.mem_nhds hz)).differentiableAt (by simp)
  have hd2 := ((circleCollarIso_A9_contDiffOn hH_cd hH_per).contDiffAt (isOpen_ne.mem_nhds h1)).differentiableAt (by simp)
  have hd3 := (sphereInversion_contDiffOn_A9.contDiffAt (isOpen_ne.mem_nhds h2)).differentiableAt (by simp)
  change Function.Bijective (fderiv ℝ (sphereInversion ∘ (circleCollarIso_A9 H ∘ sphereInversion)) z)
  rw [fderiv_comp z hd3 (hd2.comp z hd1), fderiv_comp z hd2 hd1]
  exact ((hinv_bij _ h2).comp (circleCollarIso_A9_bijective_fderiv hH_cd hH_pos hH_per h1)).comp (hinv_bij z hz)

/-- `O(2)` collar bridge connecting `oaiEuc2Iso.symm : ℂ ≃ₗᵢ[ℝ] Euc2` (at `r ≥ 3/4`) smoothly
through linear isometries to `w ↦ (w.re, ±w.im)` (at `r ≤ 1/2`), completely bypassing the opaque
`stdOrthonormalBasis` in `oaiEuc2Iso`! -/
theorem exists_oaiNormalBridge_A9 :
    ∃ (detPos : Bool) (B : ℝ → ℂ → Euc2) (B_inv : ℝ → Euc2 → ℂ),
      (∀ r : ℝ, ∀ w : ℂ, ‖B r w‖ = ‖w‖) ∧
      (∀ r : ℝ, B r 0 = 0) ∧
      (∀ r : ℝ, ∀ w : ℂ, B_inv r (B r w) = w) ∧
      (∀ r : ℝ, ∀ v : Euc2, B r (B_inv r v) = v) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => B p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × Euc2 => B_inv p.1 p.2) ∧
      (∀ r : ℝ, 3 / 4 ≤ r → ∀ w : ℂ, B r w = oaiEuc2Iso.symm w) ∧
      (∀ r : ℝ, r ≤ 1 / 2 → ∀ w : ℂ,
        B r w = (if detPos then id else ⇑euc2Refl1_A9) (euc2ToComplex_A9.symm w)) := by
  let U : Euc2 ≃ₗᵢ[ℝ] Euc2 := oaiEuc2Iso.trans euc2ToComplex_A9.symm
  let e0 : Euc2 := torusBaseE0
  let e1 : Euc2 := WithLp.toLp 2 ![(0 : ℝ), (1 : ℝ)]
  have he0_norm : ‖e0‖ = 1 := norm_torusBaseE0
  have he1_norm : ‖e1‖ = 1 := by
    have hsq : ‖e1‖ ^ 2 = 1 := by rw [euc2_norm_sq_expand]; simp [e1]
    nlinarith [norm_nonneg e1]
  have horth : inner ℝ e0 e1 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e0, e1, torusBaseE0]
  have hUe0_norm : ‖U e0‖ = 1 := by rw [LinearIsometryEquiv.norm_map, he0_norm]
  have hUe1_norm : ‖U e1‖ = 1 := by rw [LinearIsometryEquiv.norm_map, he1_norm]
  have hUorth : inner ℝ (U e0) (U e1) = 0 := by rw [LinearIsometryEquiv.inner_map_map, horth]
  let z0 : ℂ := euc2ToComplex_A9 (U e0)
  have hz0_norm : ‖z0‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hUe0_norm]
  let θ₀ : ℝ := Complex.arg z0
  have hUe0_eq : U e0 = WithLp.toLp 2 ![Real.cos θ₀, Real.sin θ₀] := by
    have hexp := Complex.norm_mul_exp_arg_mul_I z0
    rw [hz0_norm, Complex.ofReal_one, one_mul] at hexp
    ext i; fin_cases i
    · have h := congrArg Complex.re hexp
      simpa [z0, θ₀, Complex.exp_ofReal_mul_I_re] using h.symm
    · have h := congrArg Complex.im hexp
      simpa [z0, θ₀, Complex.exp_ofReal_mul_I_im] using h.symm
  have hUe1_cases :
      U e1 = WithLp.toLp 2 ![-Real.sin θ₀, Real.cos θ₀] ∨
      U e1 = WithLp.toLp 2 ![Real.sin θ₀, -Real.cos θ₀] := by
    have h1 : (U e0) 0 * (U e1) 0 + (U e0) 1 * (U e1) 1 = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two] at hUorth
      simpa [mul_comm] using hUorth
    rw [hUe0_eq] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have h2 : (U e1) 0 ^ 2 + (U e1) 1 ^ 2 = 1 := by
      have := euc2_norm_sq_expand (U e1); rw [hUe1_norm] at this; linarith
    have hcs : Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ₀
    have hd_sq : ((U e1) 0 * Real.sin θ₀ - (U e1) 1 * Real.cos θ₀) ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp hd_sq with hpos | hneg
    · right
      have ha0 : (U e1) 0 = Real.sin θ₀ := by
        have hcomb : (U e1) 0 = (Real.cos θ₀ * (U e1) 0 + Real.sin θ₀ * (U e1) 1) * Real.cos θ₀ +
            ((U e1) 0 * Real.sin θ₀ - (U e1) 1 * Real.cos θ₀) * Real.sin θ₀ := by
          calc (U e1) 0 = (U e1) 0 * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) := by rw [hcs, mul_one]
            _ = _ := by ring
        rw [h1, hpos] at hcomb; linarith
      have ha1 : (U e1) 1 = -Real.cos θ₀ := by
        have hcomb : (U e1) 1 = (Real.cos θ₀ * (U e1) 0 + Real.sin θ₀ * (U e1) 1) * Real.sin θ₀ -
            ((U e1) 0 * Real.sin θ₀ - (U e1) 1 * Real.cos θ₀) * Real.cos θ₀ := by
          calc (U e1) 1 = (U e1) 1 * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) := by rw [hcs, mul_one]
            _ = _ := by ring
        rw [h1, hpos] at hcomb; linarith
      ext i; fin_cases i
      · exact ha0
      · exact ha1
    · left
      have ha0 : (U e1) 0 = -Real.sin θ₀ := by
        have hcomb : (U e1) 0 = (Real.cos θ₀ * (U e1) 0 + Real.sin θ₀ * (U e1) 1) * Real.cos θ₀ +
            ((U e1) 0 * Real.sin θ₀ - (U e1) 1 * Real.cos θ₀) * Real.sin θ₀ := by
          calc (U e1) 0 = (U e1) 0 * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) := by rw [hcs, mul_one]
            _ = _ := by ring
        rw [h1, hneg] at hcomb; linarith
      have ha1 : (U e1) 1 = Real.cos θ₀ := by
        have hcomb : (U e1) 1 = (Real.cos θ₀ * (U e1) 0 + Real.sin θ₀ * (U e1) 1) * Real.sin θ₀ -
            ((U e1) 0 * Real.sin θ₀ - (U e1) 1 * Real.cos θ₀) * Real.cos θ₀ := by
          calc (U e1) 1 = (U e1) 1 * (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) := by rw [hcs, mul_one]
            _ = _ := by ring
        rw [h1, hneg] at hcomb; linarith
      ext i; fin_cases i
      · exact ha0
      · exact ha1
  have hU_form : ∃ detPos : Bool, ∀ v : Euc2,
      U v = rotAngle2D θ₀ ((if detPos then id else ⇑euc2Refl1_A9) v) := by
    rcases hUe1_cases with hpos | hneg
    · refine ⟨true, fun v => ?_⟩
      have hv : v = v 0 • e0 + v 1 • e1 := by
        ext i; fin_cases i <;> simp [e0, e1, torusBaseE0]
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul, hUe0_eq, hpos]
      ext i; fin_cases i <;> (simp [rotAngle2D]; try ring)
    · refine ⟨false, fun v => ?_⟩
      have hv : v = v 0 • e0 + v 1 • e1 := by
        ext i; fin_cases i <;> simp [e0, e1, torusBaseE0]
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul, hUe0_eq, hneg]
      ext i; fin_cases i <;> (simp [rotAngle2D, euc2Refl1_A9]; try ring)
  obtain ⟨detPos, hU_eq⟩ := hU_form
  let S_sign : Euc2 ≃ₗᵢ[ℝ] Euc2 := if detPos then LinearIsometryEquiv.refl ℝ Euc2 else euc2Refl1_A9
  have hS_inv : ∀ v : Euc2, S_sign (S_sign v) = v := fun v => by
    dsimp [S_sign]; cases detPos <;> simp [euc2Refl1_A9_self]
  have hS_eq : (⇑S_sign : Euc2 → Euc2) = if detPos then id else ⇑euc2Refl1_A9 := by
    dsimp [S_sign]; cases detPos <;> rfl
  have hS_cd : ContDiff ℝ ∞ (⇑S_sign : Euc2 → Euc2) := by
    dsimp [S_sign]; cases detPos
    · exact euc2Refl1_A9.toContinuousLinearEquiv.contDiff
    · exact (LinearIsometryEquiv.refl ℝ Euc2).toContinuousLinearEquiv.contDiff
  let φ : ℝ → ℝ := fun r => Real.smoothTransition (4 * (r - 1 / 2))
  have hφ_cd : ContDiff ℝ ∞ φ :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  let B : ℝ → ℂ → Euc2 := fun r w => S_sign (rotAngle2D (-θ₀ * φ r) (euc2ToComplex_A9.symm w))
  let B_inv : ℝ → Euc2 → ℂ := fun r v => euc2ToComplex_A9 (rotAngle2D (θ₀ * φ r) (S_sign v))
  have hrot_cd : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => rotAngle2D p.1 p.2) := by
    unfold rotAngle2D
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact (Real.contDiff_cos.comp contDiff_fst).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd) |>.sub
        ((Real.contDiff_sin.comp contDiff_fst).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd))
    · exact (Real.contDiff_sin.comp contDiff_fst).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd) |>.add
        ((Real.contDiff_cos.comp contDiff_fst).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd))
  refine ⟨detPos, B, B_inv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r w
    dsimp only [B]
    rw [LinearIsometryEquiv.norm_map, norm_rotAngle2D, LinearIsometryEquiv.norm_map]
  · intro r; simp [B, rotAngle2D]
  · intro r w
    dsimp only [B, B_inv]
    rw [hS_inv, ← rotAngle2D_add, show θ₀ * φ r + -θ₀ * φ r = 0 by ring, rotAngle2D_zero,
      LinearIsometryEquiv.apply_symm_apply]
  · intro r v
    dsimp only [B, B_inv]
    rw [LinearIsometryEquiv.symm_apply_apply, ← rotAngle2D_add,
      show -θ₀ * φ r + θ₀ * φ r = 0 by ring, rotAngle2D_zero, hS_inv]
  · have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℂ => (-θ₀ * φ p.1, euc2ToComplex_A9.symm p.2)) :=
      (contDiff_const.mul (hφ_cd.comp contDiff_fst)).prodMk
        (euc2ToComplex_A9.symm.toContinuousLinearEquiv.contDiff.comp contDiff_snd)
    have hBeq : (fun p : ℝ × ℂ => B p.1 p.2) =
        (⇑S_sign) ∘ (fun p : ℝ × Euc2 => rotAngle2D p.1 p.2) ∘ (fun p : ℝ × ℂ => (-θ₀ * φ p.1, euc2ToComplex_A9.symm p.2)) := rfl
    rw [hBeq]; exact hS_cd.comp (hrot_cd.comp h1)
  · have h1 : ContDiff ℝ ∞ (fun p : ℝ × Euc2 => (θ₀ * φ p.1, S_sign p.2)) :=
      (contDiff_const.mul (hφ_cd.comp contDiff_fst)).prodMk (hS_cd.comp contDiff_snd)
    have hBieq : (fun p : ℝ × Euc2 => B_inv p.1 p.2) =
        (⇑euc2ToComplex_A9) ∘ (fun p : ℝ × Euc2 => rotAngle2D p.1 p.2) ∘ (fun p : ℝ × Euc2 => (θ₀ * φ p.1, S_sign p.2)) := rfl
    rw [hBieq]; exact euc2ToComplex_A9.toContinuousLinearEquiv.contDiff.comp (hrot_cd.comp h1)
  · intro r hr w
    have hφ1 : φ r = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    apply U.injective
    have hU_symm : U (oaiEuc2Iso.symm w) = euc2ToComplex_A9.symm w := by
      simp [U]
    rw [hU_symm, hU_eq, ← hS_eq]
    dsimp only [B]
    rw [hφ1, mul_one, hS_inv, ← rotAngle2D_add, add_neg_cancel, rotAngle2D_zero]
  · intro r hr w
    have hφ0 : φ r = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    dsimp only [B]
    rw [hφ0, mul_zero, rotAngle2D_zero, hS_eq]

/-! ## Section 2 — Torus Orientation Reflection, Automatic Seam Regularity & 4D Seam Gluing -/

/-- Optional reflection of the second torus factor `φ ↦ euc2Refl1_A9 φ` (`oriPos = false`).
Preserves `torusPunctured2D`, fixes `torusBaseE0` and `torusAntiE0`, and flips orientation of
`torusPuncturedBdry`. -/
def R_torus_A9 (oriPos : Bool) (q : BoundaryS1 × BoundaryS1) : BoundaryS1 × BoundaryS1 :=
  if oriPos then q
  else (q.1, ⟨euc2Refl1_A9 q.2.1, mem_sphere_zero_iff_norm.mpr (by
    rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp q.2.2)⟩)

lemma R_torus_A9_involutive (oriPos : Bool) (q : BoundaryS1 × BoundaryS1) :
    R_torus_A9 oriPos (R_torus_A9 oriPos q) = q := by
  cases oriPos
  · apply Prod.ext
    · rfl
    · apply Subtype.ext; exact euc2Refl1_A9_self q.2.1
  · rfl

lemma R_torus_A9_mem_torusPunctured2D (oriPos : Bool) {q : BoundaryS1 × BoundaryS1} :
    R_torus_A9 oriPos q ∈ torusPunctured2D ↔ q ∈ torusPunctured2D := by
  cases oriPos
  · change (1 / 16 : ℝ) ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖euc2Refl1_A9 q.2.1 - torusBaseE0‖ ^ 2 ↔
      (1 / 16 : ℝ) ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2
    have h1 : ‖euc2Refl1_A9 q.2.1 - torusBaseE0‖ = ‖q.2.1 - torusBaseE0‖ := by
      conv_lhs => rw [← euc2Refl1_A9_torusBaseE0]
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    rw [h1]
  · rfl

lemma R_torus_A9_chordPairA3 (oriPos : Bool) {q : Euc2} (hq : ‖q‖ < 1) :
    let q' : Euc2 := if oriPos then q else euc2Refl1_A9 q
    have hq' : ‖q'‖ < 1 := by
      dsimp [q']; cases oriPos
      · simpa using hq
      · exact hq
    R_torus_A9 oriPos (chordPairA3 q hq) = chordPairA3 q' hq' := by
  intro q' hq'
  cases oriPos
  · apply Prod.ext
    · apply Subtype.ext; simp [R_torus_A9, chordPairA3, q', euc2Refl1_A9]
    · apply Subtype.ext
      change euc2Refl1_A9 (chordS1 (q 1)) = chordS1 ((euc2Refl1_A9 q) 1)
      ext i; fin_cases i <;> simp [chordS1, euc2Refl1_A9]
  · rfl

/-- Signed OAI torus bridge `twoTorus → BoundaryS1 × BoundaryS1`. -/
def torusBridgeSigned_A9 (oriPos : Bool) (x : twoTorus) : BoundaryS1 × BoundaryS1 :=
  R_torus_A9 oriPos (oaiTorusBridge_A9 x)

lemma torusBridgeSigned_A9_bijective (oriPos : Bool) :
    Function.Bijective (torusBridgeSigned_A9 oriPos) := by
  have hR : Function.Bijective (R_torus_A9 oriPos) :=
    Function.Involutive.bijective (R_torus_A9_involutive oriPos)
  exact hR.comp oaiTorusBridge_A9_bijective

lemma torusBridgeSigned_A9_mem_puncturedTorus_iff (oriPos : Bool) (x : twoTorus) :
    x ∈ puncturedTorus ↔ torusBridgeSigned_A9 oriPos x ∈ torusPunctured2D := by
  rw [torusBridgeSigned_A9, R_torus_A9_mem_torusPunctured2D, oaiTorusBridge_A9_mem_puncturedTorus_iff]

lemma torusBridgeSigned_A9_diskInTorus (oriPos : Bool) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    let z' : ℂ := if oriPos then z else star z
    let q' : Euc2 := (1 / 4 : ℝ) • euc2ToComplex_A9.symm z'
    have hq' : ‖q'‖ < 1 := by
      dsimp [q', z']
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
        LinearIsometryEquiv.norm_map]
      cases oriPos <;> simp <;> linarith
    torusBridgeSigned_A9 oriPos (diskInTorus z) = chordPairA3 q' hq' := by
  intro z' q' hq'
  unfold torusBridgeSigned_A9
  rw [oaiTorusBridge_A9_diskInTorus hz, R_torus_A9_chordPairA3]
  congr 1
  dsimp only [q', z']
  cases oriPos
  · ext i; fin_cases i <;> simp [euc2Refl1_A9]
  · rfl

lemma torusBridgeSigned_A9_first_axis (oriPos : Bool) (θ : unitCircle) :
    (torusBridgeSigned_A9 oriPos (TorusFactor.first.coordinateCircle θ)).2.1 = torusAntiE0 := by
  have h1 := oaiTorusBridge_A9_first_axis θ
  cases oriPos
  · change euc2Refl1_A9 (oaiTorusBridge_A9 (TorusFactor.first.coordinateCircle θ)).2.1 = torusAntiE0
    rw [h1]; ext i; fin_cases i <;> simp [euc2Refl1_A9, torusAntiE0]
  · exact h1

lemma torusBridgeSigned_A9_second_axis (oriPos : Bool) (φ : unitCircle) :
    (torusBridgeSigned_A9 oriPos (TorusFactor.second.coordinateCircle φ)).1.1 = torusAntiE0 := by
  have h1 := oaiTorusBridge_A9_second_axis φ
  cases oriPos <;> exact h1

lemma euc2Refl1_A9_punctureCenter (g : ℕ) (j : Fin g) :
    euc2Refl1_A9 (punctureCenter g j) = punctureCenter g j := by
  ext i; fin_cases i <;> simp [euc2Refl1_A9, punctureCenter]

/-- Automatic `C^∞` regularity, orientation sign, and positive `C^∞` lift for `S.seamParam j`
(with optional base reflection `reflBase : Bool`). Gives `(oriPos, H_pos)` such that
`circleCollarIso_A9 H_pos` aligns `S.baseMap` (on `‖z‖ = 1`) identically with
`S.torusMap j ∘ torusThickMap ∘ torusBridgeSigned_A9 oriPos ∘ diskInTorus`! -/
theorem exists_stage_seam_diffeo_A9
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (reflBase : Bool)
    (j : Fin S.toThickened.genus) :
    ∃ (oriPos : Bool) (H_pos : ℝ → ℝ),
      ContDiff ℝ ∞ H_pos ∧
      (∀ t : ℝ, 0 < deriv H_pos t) ∧
      (∀ t : ℝ, H_pos (t + 1) = H_pos t + 1) ∧
      (∀ (z : ℂ), ‖z‖ = 1 → ∀ (v : Euc2), ‖v‖ ≤ 1 →
        S.baseMap (euc2ProdToEuc4
          ((if reflBase then ⇑euc2Refl1_A9 else id)
            (punctureCenter S.toThickened.genus j +
              punctureRadius S.toThickened.genus • oaiEuc2Iso.symm (circleCollarIso_A9 H_pos z)), v)) =
        S.torusMap j (torusThickMap
          (torusBridgeSigned_A9 oriPos (diskInTorus z)).1.1
          (torusBridgeSigned_A9 oriPos (diskInTorus z)).2.1 v)) := by
  classical
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  have hr : 0 < punctureRadius g := punctureRadius_pos hg
  let Q_base : Euc2 ≃ₗᵢ[ℝ] Euc2 := if reflBase then euc2Refl1_A9 else LinearIsometryEquiv.refl ℝ Euc2
  have hQ_inv : ∀ u : Euc2, Q_base (Q_base u) = u := fun u => by
    dsimp [Q_base]; cases reflBase <;> simp [euc2Refl1_A9_self]
  have hQ_cd : ContDiff ℝ ∞ (⇑Q_base : Euc2 → Euc2) := by
    dsimp [Q_base]; cases reflBase
    · exact (LinearIsometryEquiv.refl ℝ Euc2).toContinuousLinearEquiv.contDiff
    · exact euc2Refl1_A9.toContinuousLinearEquiv.contDiff
  have hQ_eq : (⇑Q_base : Euc2 → Euc2) = if reflBase then ⇑euc2Refl1_A9 else id := by
    dsimp [Q_base]; cases reflBase <;> rfl
  have hQ_cent : Q_base (punctureCenter g j) = punctureCenter g j := by
    dsimp [Q_base]; cases reflBase
    · rfl
    · exact euc2Refl1_A9_punctureCenter g j
  -- Define `f_inv : unitCircle → unitCircle` matching `S.seamParam j` at `oriPos = true`:
  -- for `u ∈ unitCircle`, `oaiTorusBridge_A9 (diskInTorus u.val) ∈ torusPuncturedBdry`,
  -- so `f_inv u := oaiEuc2Iso (Q_base ((S.seamParam j).symm ⟨oaiTorusBridge_A9 (diskInTorus u.val), _⟩).1)`.
  have hbdry_mem : ∀ u : unitCircle, oaiTorusBridge_A9 (diskInTorus u.val) ∈ torusPuncturedBdry := fun u => by
    have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hbr := oaiTorusBridge_A9_diskInTorus (z := u.val) (by linarith)
    rw [hbr]
    change ‖chordS1 (((1 / 4 : ℝ) • euc2ToComplex_A9.symm u.val) 0) - torusBaseE0‖ ^ 2 +
      ‖chordS1 (((1 / 4 : ℝ) • euc2ToComplex_A9.symm u.val) 1) - torusBaseE0‖ ^ 2 = 1 / 16
    have hq_norm : ‖(1 / 4 : ℝ) • euc2ToComplex_A9.symm u.val‖ = 1 / 4 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
        LinearIsometryEquiv.norm_map, hu, mul_one]
    have hi (i : Fin 2) : |((1 / 4 : ℝ) • euc2ToComplex_A9.symm u.val) i| ≤ 2 := by
      have h1 := PiLp.norm_apply_le ((1 / 4 : ℝ) • euc2ToComplex_A9.symm u.val) i
      rw [Real.norm_eq_abs] at h1; linarith
    rw [norm_sq_chordS1_sub_e0 (hi 0), norm_sq_chordS1_sub_e0 (hi 1)]
    have hsq := euc2_norm_sq_expand ((1 / 4 : ℝ) • euc2ToComplex_A9.symm u.val)
    rw [hq_norm] at hsq; linarith
  let bdryEquiv : unitCircle ≃ torusPuncturedBdry :=
    Equiv.ofBijective (fun u : unitCircle => ⟨oaiTorusBridge_A9 (diskInTorus u.val), hbdry_mem u⟩)
      ⟨fun u₁ u₂ h => by
        have h1 : diskInTorus u₁.val = diskInTorus u₂.val :=
          oaiTorusBridge_A9_bijective.1 (congrArg Subtype.val h)
        have hu1 : u₁.val ∈ closedDisk 2 := closedDisk_mem.mpr (by rw [mem_sphere_zero_iff_norm.mp u₁.2]; norm_num)
        have hu2 : u₂.val ∈ closedDisk 2 := closedDisk_mem.mpr (by rw [mem_sphere_zero_iff_norm.mp u₂.2]; norm_num)
        exact Subtype.ext (diffeoOn_diskInTorus.injOn hu1 hu2 h1),
       fun ⟨q, hq⟩ => by
        have hlt1 : ‖q.1.1 - torusBaseE0‖ ≤ 1 / 4 := by
          have h := hq; change ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 at h
          nlinarith [sq_nonneg ‖q.2.1 - torusBaseE0‖, norm_nonneg (q.1.1 - torusBaseE0)]
        have hlt2 : ‖q.2.1 - torusBaseE0‖ ≤ 1 / 4 := by
          have h := hq; change ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 at h
          nlinarith [sq_nonneg ‖q.1.1 - torusBaseE0‖, norm_nonneg (q.2.1 - torusBaseE0)]
        have ha1 : -1 < q.1.1 0 := by
          have hc := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q.1.1 - torusBaseE0) 0).trans hlt1
          have := (abs_le.mp hc).1; change -(1 / 4 : ℝ) ≤ q.1.1 0 - 1 at this; linarith
        have ha2 : -1 < q.2.1 0 := by
          have hc := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q.2.1 - torusBaseE0) 0).trans hlt2
          have := (abs_le.mp hc).1; change -(1 / 4 : ℝ) ≤ q.2.1 0 - 1 at this; linarith
        let vq : Euc2 := WithLp.toLp 2 ![chordInv q.1.1, chordInv q.2.1]
        have hcs (a : BoundaryS1) (ha : -1 < a.1 0) : chordInv a.1 ^ 2 = ‖a.1 - torusBaseE0‖ ^ 2 := by
          have hu := euc2_norm_sq_expand a.1
          rw [mem_sphere_zero_iff_norm.mp a.2] at hu
          have hpos : 0 < (1 + a.1 0) / 2 := by linarith
          rw [chordInv, div_pow, Real.sq_sqrt hpos.le, euc2_norm_sq_expand]
          simp only [PiLp.sub_apply, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero]
          have h1 : a.1 1 ^ 2 = (1 - a.1 0) * (1 + a.1 0) := by nlinarith
          rw [h1]; field_simp [show 1 + a.1 0 ≠ 0 by linarith]; ring
        have hvq_sq : ‖vq‖ ^ 2 = 1 / 16 := by
          rw [euc2_norm_sq_expand]; simp only [vq, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [hcs q.1 ha1, hcs q.2 ha2]; exact hq
        have hvq_norm : ‖vq‖ = 1 / 4 := by nlinarith [norm_nonneg vq]
        let z : ℂ := (4 : ℂ) * euc2ToComplex_A9 vq
        have hz_norm : ‖z‖ = 1 := by
          dsimp [z]; rw [norm_mul, show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num,
            LinearIsometryEquiv.norm_map, hvq_norm]; norm_num
        refine ⟨⟨z, mem_sphere_zero_iff_norm.mpr hz_norm⟩, Subtype.ext ?_⟩
        change oaiTorusBridge_A9 (diskInTorus z) = q
        rw [oaiTorusBridge_A9_diskInTorus (by linarith)]
        have hqeq : (1 / 4 : ℝ) • euc2ToComplex_A9.symm z = vq := by
          have hz_smul : z = (4 : ℝ) • euc2ToComplex_A9 vq := by simp [z, Complex.real_smul]
          rw [hz_smul, map_smul, LinearIsometryEquiv.symm_apply_apply, smul_smul]; norm_num
        apply Prod.ext <;> apply Subtype.ext
        · change chordS1 (((1 / 4 : ℝ) • euc2ToComplex_A9.symm z) 0) = q.1.1
          rw [hqeq]; exact chordS1_chordInv (mem_sphere_zero_iff_norm.mp q.1.2) ha1
        · change chordS1 (((1 / 4 : ℝ) • euc2ToComplex_A9.symm z) 1) = q.2.1
          rw [hqeq]; exact chordS1_chordInv (mem_sphere_zero_iff_norm.mp q.2.2) ha2⟩
  let uEquiv : BoundaryS1 ≃ unitCircle :=
    Equiv.ofBijective
      (fun θ : BoundaryS1 => ⟨oaiEuc2Iso (Q_base θ.1), mem_sphere_zero_iff_norm.mpr (by
        rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp θ.2)⟩)
      ⟨fun θ₁ θ₂ h => Subtype.ext (Q_base.injective (oaiEuc2Iso.injective (congrArg Subtype.val h))),
       fun u => ⟨⟨Q_base (oaiEuc2Iso.symm u.val), mem_sphere_zero_iff_norm.mpr (by
         rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp u.2)⟩,
         Subtype.ext (by simp [hQ_inv])⟩⟩
  let f_inv : unitCircle → unitCircle := fun u => uEquiv ((S.seamParam j).symm (bdryEquiv u))
  have hf_bij : Function.Bijective f_inv :=
    uEquiv.bijective.comp ((S.seamParam j).symm.bijective.comp bdryEquiv.bijective)
  -- Prove `C^∞` smoothness and nowhere-vanishing derivative of `t ↦ (f_inv (circleParam t)).val`!
  -- Obtain a smooth local inverse `inv_base` of `S.baseMap` around `handleToEuc4 '' puncturedDiscBase g hg`!
  have hKbase_cpt : IsCompact (handleToEuc4 '' puncturedDiscBase g hg) :=
    (isCompact_puncturedDiscBase g hg).image isEmbedding_handleToEuc4.continuous
  obtain ⟨W_base, inv_base, hWb_o, hKb_Wb, hWb_sub, _, hFb_open, hinv_b_cd, hinv_b_l, _⟩ :=
    exists_open_diffeo_of_compact_injOn S.isOpen_baseOpenDom hKbase_cpt S.base_subset_dom
      S.contMDiffOn_baseMap S.bij_fderiv_baseMap S.injOn_base
  -- Define `γ_tor : ℝ → Euc4` tracing the puncture boundary inside `modelPuncturedTorus4D`:
  let γ_tor : ℝ → Euc4 := fun t =>
    torusThickMap
      (chordS1 ((1 / 4 : ℝ) * (circleParam t).val.re))
      (chordS1 ((1 / 4 : ℝ) * (circleParam t).val.im)) 0
  have hγ_tor_eq : ∀ t : ℝ, γ_tor t =
      torusThickMap (oaiTorusBridge_A9 (diskInTorus (circleParam t).val)).1.1
        (oaiTorusBridge_A9 (diskInTorus (circleParam t).val)).2.1 0 := fun t => by
    have hnorm : ‖(circleParam t).val‖ = 1 := mem_sphere_zero_iff_norm.mp (circleParam t).2
    have hbr := oaiTorusBridge_A9_diskInTorus (z := (circleParam t).val) (by linarith)
    rw [hbr]; rfl
  have hγ_tor_mem : ∀ t : ℝ, γ_tor t ∈ modelPuncturedTorus4D := fun t => by
    rw [hγ_tor_eq t]
    exact ⟨(oaiTorusBridge_A9 (diskInTorus (circleParam t).val),
      ⟨0, mem_closedBall_self zero_le_one⟩),
      ⟨(oaiTorusBridge_A9_mem_puncturedTorus_iff _).mp
        (diskInTorus_mem_of_circle (mem_unitCircleSet.mpr (mem_sphere_zero_iff_norm.mp (circleParam t).2))),
       mem_univ _⟩, rfl⟩
  have hseam_eq : ∀ t : ℝ,
      S.torusMap j (γ_tor t) =
        S.baseMap (euc2ProdToEuc4
          (punctureCenter g j + punctureRadius g • Q_base (oaiEuc2Iso.symm (f_inv (circleParam t)).val), 0)) := fun t => by
    let θ := (S.seamParam j).symm (bdryEquiv (circleParam t))
    let p_att : attachingRegion := ⟨(boundaryS1ToD2 θ, ⟨0, mem_closedBall_self zero_le_one⟩), θ.2⟩
    have hsg := S.seam_glue j p_att
    have hsp : S.seamParam j ⟨p_att.1.1.1, p_att.2⟩ = bdryEquiv (circleParam t) := by
      change S.seamParam j θ = bdryEquiv (circleParam t); exact (S.seamParam j).apply_symm_apply _
    have hQf : Q_base (oaiEuc2Iso.symm (f_inv (circleParam t)).val) = θ.1 := by
      change Q_base (oaiEuc2Iso.symm (oaiEuc2Iso (Q_base θ.1))) = θ.1
      rw [LinearIsometryEquiv.symm_apply_apply, hQ_inv]
    rw [hQf, hγ_tor_eq t]
    have hpt : handleToEuc4 (punctureSeamMap g hg j p_att) =
        euc2ProdToEuc4 (punctureCenter g j + punctureRadius g • θ.1, 0) := rfl
    rw [← hpt, hsg, hsp]; rfl
  have hpt_base_mem : ∀ t : ℝ,
      euc2ProdToEuc4 (punctureCenter g j + punctureRadius g • Q_base (oaiEuc2Iso.symm (f_inv (circleParam t)).val), 0) ∈
        handleToEuc4 '' puncturedDiscBase g hg := fun t => by
    let θ := (S.seamParam j).symm (bdryEquiv (circleParam t))
    let p_att : attachingRegion := ⟨(boundaryS1ToD2 θ, ⟨0, mem_closedBall_self zero_le_one⟩), θ.2⟩
    have hQf : Q_base (oaiEuc2Iso.symm (f_inv (circleParam t)).val) = θ.1 := by
      change Q_base (oaiEuc2Iso.symm (oaiEuc2Iso (Q_base θ.1))) = θ.1
      rw [LinearIsometryEquiv.symm_apply_apply, hQ_inv]
    rw [hQf]
    refine ⟨punctureSeamMap g hg j p_att, ?_, rfl⟩
    intro j'
    change punctureRadius g ≤ ‖punctureCenter g j + punctureRadius g • θ.1 - punctureCenter g j'‖
    by_cases hjj : j = j'
    · subst hjj; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
        mem_sphere_zero_iff_norm.mp θ.2, mul_one]
    · have hsep := punctureCenter_sep hg hjj
      have htri : ‖punctureCenter g j - punctureCenter g j'‖ ≤
          ‖punctureCenter g j + punctureRadius g • θ.1 - punctureCenter g j'‖ + ‖punctureRadius g • θ.1‖ := by
        have h1 : punctureCenter g j - punctureCenter g j' =
            (punctureCenter g j + punctureRadius g • θ.1 - punctureCenter g j') - punctureRadius g • θ.1 := by abel
        rw [h1]; exact norm_sub_le _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mem_sphere_zero_iff_norm.mp θ.2, mul_one] at htri
      linarith
  have hf_formula : ∀ t : ℝ,
      (f_inv (circleParam t)).val =
        oaiEuc2Iso (Q_base ((punctureRadius g)⁻¹ •
          ((euc4ToEuc2Prod (inv_base (S.torusMap j (γ_tor t)))).1 - punctureCenter g j))) := fun t => by
    rw [hseam_eq t, hinv_b_l _ (hKb_Wb (hpt_base_mem t)), euc4ToEuc2Prod_euc2ProdToEuc4,
      add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, hQ_inv,
      LinearIsometryEquiv.apply_symm_apply]
  have hγ_tor_cd : ContDiff ℝ ∞ γ_tor := by
    have hcp : ContDiff ℝ ∞ (fun t : ℝ => (circleParam t).val) := by
      have heq : (fun t : ℝ => (circleParam t).val) = fun t : ℝ => Complex.exp (↑(2 * Real.pi * t) * Complex.I) :=
        funext fun t => rfl
      rw [heq]
      exact Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
    have hre : ContDiff ℝ ∞ (fun t : ℝ => (1 / 4 : ℝ) * (circleParam t).val.re) :=
      contDiff_const.mul (Complex.reCLM.contDiff.comp hcp)
    have him : ContDiff ℝ ∞ (fun t : ℝ => (1 / 4 : ℝ) * (circleParam t).val.im) :=
      contDiff_const.mul (Complex.imCLM.contDiff.comp hcp)
    have hc1 : ContDiff ℝ ∞ (fun t : ℝ => chordS1 ((1 / 4 : ℝ) * (circleParam t).val.re)) :=
      contDiff_iff_contDiffAt.mpr fun t => by
        have hlt : |(circleParam t).val.re| ≤ 1 := by
          have := Complex.abs_re_le_norm (circleParam t).val
          rwa [mem_sphere_zero_iff_norm.mp (circleParam t).2] at this
        have hmem : (1 / 4 : ℝ) * (circleParam t).val.re ∈ Ioo (-2 : ℝ) 2 :=
          ⟨by linarith [(abs_le.mp hlt).1], by linarith [(abs_le.mp hlt).2]⟩
        exact ContDiffAt.comp (g := chordS1) t (contDiffOn_chordS1.contDiffAt (isOpen_Ioo.mem_nhds hmem)) hre.contDiffAt
    have hc2 : ContDiff ℝ ∞ (fun t : ℝ => chordS1 ((1 / 4 : ℝ) * (circleParam t).val.im)) :=
      contDiff_iff_contDiffAt.mpr fun t => by
        have hlt : |(circleParam t).val.im| ≤ 1 := by
          have := Complex.abs_im_le_norm (circleParam t).val
          rwa [mem_sphere_zero_iff_norm.mp (circleParam t).2] at this
        have hmem : (1 / 4 : ℝ) * (circleParam t).val.im ∈ Ioo (-2 : ℝ) 2 :=
          ⟨by linarith [(abs_le.mp hlt).1], by linarith [(abs_le.mp hlt).2]⟩
        exact ContDiffAt.comp (g := chordS1) t (contDiffOn_chordS1.contDiffAt (isOpen_Ioo.mem_nhds hmem)) him.contDiffAt
    have heq : γ_tor = fun t => euc2ProdToEuc4 (chordS1 ((1 / 4 : ℝ) * (circleParam t).val.re),
        chordS1 ((1 / 4 : ℝ) * (circleParam t).val.im)) := funext fun t => by
      simp [γ_tor, torusThickMap]
    rw [heq]
    exact euc2ProdToEuc4CLM.contDiff.comp (hc1.prodMk hc2)
  have hinv_comp_cd : ContDiff ℝ ∞ (fun t : ℝ => inv_base (S.torusMap j (γ_tor t))) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (S.torusMap j) (γ_tor t) :=
      (S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds (S.torus_subset_dom j (hγ_tor_mem t)))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_base (S.torusMap j (γ_tor t)) :=
      hinv_b_cd.contMDiffAt (hFb_open.mem_nhds (by rw [hseam_eq t]; exact ⟨_, hKb_Wb (hpt_base_mem t), rfl⟩))
    have h3 : ContMDiffAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ γ_tor t := hγ_tor_cd.contDiffAt.contMDiffAt
    exact contMDiffAt_iff_contDiffAt.mp ((h2.comp (γ_tor t) h1).comp t h3)
  have hg_cd : ContDiff ℝ ∞ (fun t : ℝ => (f_inv (circleParam t)).val) := by
    have heq : (fun t : ℝ => (f_inv (circleParam t)).val) =
        fun t : ℝ => oaiEuc2Iso (Q_base ((punctureRadius g)⁻¹ •
          ((euc4ToEuc2Prod (inv_base (S.torusMap j (γ_tor t)))).1 - punctureCenter g j))) :=
      funext hf_formula
    rw [heq]
    have hsub : ContDiff ℝ ∞ (fun t : ℝ => (euc4ToEuc2Prod (inv_base (S.torusMap j (γ_tor t)))).1 - punctureCenter g j) :=
      (euc4FstCLM.contDiff.comp hinv_comp_cd).sub contDiff_const
    exact oaiEuc2Iso.toContinuousLinearEquiv.contDiff.comp (hQ_cd.comp (hsub.const_smul (punctureRadius g)⁻¹))
  -- Nowhere-vanishing derivative of `t ↦ (f_inv (circleParam t)).val`!
  have hg_nd : ∀ t : ℝ, deriv (fun s : ℝ => (f_inv (circleParam s)).val) t ≠ 0 := by
    intro t h0
    let α : ℝ → Euc4 := fun s =>
      euc2ProdToEuc4 (punctureCenter g j + punctureRadius g • Q_base (oaiEuc2Iso.symm (f_inv (circleParam s)).val), 0)
    have hα_eq : ∀ s : ℝ, inv_base (S.torusMap j (γ_tor s)) = α s := fun s => by
      rw [hseam_eq s, hinv_b_l _ (hKb_Wb (hpt_base_mem s))]
    have hα_deriv0 : deriv α t = 0 := by
      let L_lin : ℂ →L[ℝ] Euc4 :=
        euc2ProdToEuc4CLM.comp
          ((punctureRadius g • (Q_base.toContinuousLinearEquiv.toContinuousLinearMap.comp
            oaiEuc2Iso.symm.toContinuousLinearEquiv.toContinuousLinearMap)).prod 0)
      have hα_form : α = fun s => euc2ProdToEuc4 (punctureCenter g j, 0) + L_lin (f_inv (circleParam s)).val := by
        funext s
        have h1 : (euc2ProdToEuc4CLM (punctureCenter g j, 0) : Euc4) +
            euc2ProdToEuc4CLM (punctureRadius g • Q_base (oaiEuc2Iso.symm (f_inv (circleParam s)).val), 0) =
            euc2ProdToEuc4CLM (punctureCenter g j + punctureRadius g • Q_base (oaiEuc2Iso.symm (f_inv (circleParam s)).val), 0) := by
          rw [← euc2ProdToEuc4CLM.map_add]; simp
        exact h1.symm
      have hd_f : HasDerivAt (fun s => (f_inv (circleParam s)).val) 0 t :=
        ((hg_cd.differentiable (by decide) t).hasDerivAt).congr_deriv h0
      have hd_α : HasDerivAt α (L_lin 0) t :=
        ((L_lin.hasFDerivAt.comp_hasDerivAt t hd_f).const_add _).congr_of_eventuallyEq
          (Eventually.of_forall fun s => congrFun hα_form s)
      rw [hd_α.deriv, map_zero]
    -- Also `inv_base ∘ torusMap j` has bijective `fderiv` at `γ_tor t`:
    have hU_it : IsOpen (S.torusOpenDom j ∩ S.torusMap j ⁻¹' (S.baseMap '' W_base)) :=
      (S.contMDiffOn_torusMap j).continuousOn.isOpen_inter_preimage (S.isOpen_torusOpenDom j) hFb_open
    have hγt_mem : γ_tor t ∈ S.torusOpenDom j ∩ S.torusMap j ⁻¹' (S.baseMap '' W_base) :=
      ⟨S.torus_subset_dom j (hγ_tor_mem t), by rw [mem_preimage, hseam_eq t]; exact ⟨_, hKb_Wb (hpt_base_mem t), rfl⟩⟩
    have hit_cd : ContDiffOn ℝ ∞ (inv_base ∘ S.torusMap j) (S.torusOpenDom j ∩ S.torusMap j ⁻¹' (S.baseMap '' W_base)) := by
      rw [← contMDiffOn_iff_contDiffOn]
      exact hinv_b_cd.comp ((S.contMDiffOn_torusMap j).mono inter_subset_left) (fun _ hz => hz.2)
    have hit_diff : DifferentiableAt ℝ (inv_base ∘ S.torusMap j) (γ_tor t) :=
      (hit_cd.contDiffAt (hU_it.mem_nhds hγt_mem)).differentiableAt (by simp)
    have hcomp_bij : Function.Bijective (fderiv ℝ (inv_base ∘ S.torusMap j) (γ_tor t)) := by
      let y := S.torusMap j (γ_tor t)
      let c := chartAt Euc4 y
      have hy_src : y ∈ c.source := mem_chart_source _ y
      have hW_mem : inv_base y ∈ W_base := by
        dsimp only [y]; rw [hseam_eq t, hinv_b_l _ (hKb_Wb (hpt_base_mem t))]; exact hKb_Wb (hpt_base_mem t)
      have hy_eq : S.baseMap (inv_base y) = y := by
        dsimp only [y]; rw [hseam_eq t, hinv_b_l _ (hKb_Wb (hpt_base_mem t))]
      have hev : (c ∘ S.torusMap j) =ᶠ[𝓝 (γ_tor t)] (c ∘ S.baseMap) ∘ (inv_base ∘ S.torusMap j) := by
        filter_upwards [hU_it.mem_nhds hγt_mem] with q hq
        change c (S.torusMap j q) = c (S.baseMap (inv_base (S.torusMap j q)))
        obtain ⟨w, hwW, hwEq⟩ := hq.2
        rw [← hwEq, hinv_b_l w hwW]
      have hchart_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (↑c) (S.baseMap (inv_base y)) := by
        rw [hy_eq]; exact (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := y)).contMDiffAt (c.open_source.mem_nhds hy_src)
      have hbase_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ S.baseMap (inv_base y) :=
        S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds (hWb_sub hW_mem))
      have hFb_diff : DifferentiableAt ℝ (c ∘ S.baseMap) (inv_base y) :=
        ((hchart_at.comp (inv_base y) hbase_at).mdifferentiableAt (by simp)).differentiableAt
      have hfd := hev.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp (γ_tor t) hFb_diff hit_diff] at hfd
      have hbij_L : Function.Bijective (fderiv ℝ (c ∘ S.torusMap j) (γ_tor t)) :=
        S.bij_fderiv_torusMap j (γ_tor t) (S.torus_subset_dom j (hγ_tor_mem t))
      have hi : Function.Injective (fderiv ℝ (inv_base ∘ S.torusMap j) (γ_tor t)) := fun u v huv =>
        hbij_L.1 (by rw [hfd]; simp [huv])
      exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
    have hγ_d : HasDerivAt γ_tor (deriv γ_tor t) t := (hγ_tor_cd.differentiable (by decide) t).hasDerivAt
    have hcomp_d : HasDerivAt (fun s => inv_base (S.torusMap j (γ_tor s)))
        (fderiv ℝ (inv_base ∘ S.torusMap j) (γ_tor t) (deriv γ_tor t)) t :=
      hit_diff.hasFDerivAt.comp_hasDerivAt t hγ_d
    have hfd_zero : fderiv ℝ (inv_base ∘ S.torusMap j) (γ_tor t) (deriv γ_tor t) = 0 := by
      rw [← hcomp_d.deriv, show (fun s => inv_base (S.torusMap j (γ_tor s))) = α from funext hα_eq, hα_deriv0]
    have hγ_zero : deriv γ_tor t = 0 := hcomp_bij.1 (by rw [hfd_zero, map_zero])
    let ψ_ext : Euc4 → ℂ := fun q =>
      ⟨4 * chordInv (torusThickInvTheta q), 4 * chordInv (torusThickInvPhi q)⟩
    have hψ_comp : ∀ s : ℝ, ψ_ext (γ_tor s) = (circleParam s).val := fun s => by
      have ha (x : ℝ) (hx : |x| ≤ 1) : ‖chordS1 ((1 / 4 : ℝ) * x)‖ = 1 ∧ chordInv (chordS1 ((1 / 4 : ℝ) * x)) = (1 / 4 : ℝ) * x := by
        have hx2 : |(1 / 4 : ℝ) * x| < 2 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
        refine ⟨norm_chordS1 hx2.le, chordInv_chordS1 hx2⟩
      have hre : |(circleParam s).val.re| ≤ 1 := by
        have := Complex.abs_re_le_norm (circleParam s).val
        rwa [mem_sphere_zero_iff_norm.mp (circleParam s).2] at this
      have him : |(circleParam s).val.im| ≤ 1 := by
        have := Complex.abs_im_le_norm (circleParam s).val
        rwa [mem_sphere_zero_iff_norm.mp (circleParam s).2] at this
      have hinv := torusThickInv_leftInverse (ha _ hre).1 (ha _ him).1 (by simp : ‖(0 : Euc2)‖ ≤ 1)
      apply Complex.ext
      · change 4 * chordInv (torusThickInvTheta (γ_tor s)) = (circleParam s).val.re
        rw [show torusThickInvTheta (γ_tor s) = chordS1 ((1 / 4 : ℝ) * (circleParam s).val.re) from hinv.1,
          (ha _ hre).2]; ring
      · change 4 * chordInv (torusThickInvPhi (γ_tor s)) = (circleParam s).val.im
        rw [show torusThickInvPhi (γ_tor s) = chordS1 ((1 / 4 : ℝ) * (circleParam s).val.im) from hinv.2.1,
          (ha _ him).2]; ring
    have hγt_open : γ_tor t ∈ torusThickOpenDom := by
      have hre : |(circleParam t).val.re| ≤ 1 := by
        have := Complex.abs_re_le_norm (circleParam t).val
        rwa [mem_sphere_zero_iff_norm.mp (circleParam t).2] at this
      have him : |(circleParam t).val.im| ≤ 1 := by
        have := Complex.abs_im_le_norm (circleParam t).val
        rwa [mem_sphere_zero_iff_norm.mp (circleParam t).2] at this
      have h1 : ‖chordS1 ((1 / 4 : ℝ) * (circleParam t).val.re)‖ = 1 :=
        norm_chordS1 (by rw [abs_mul, abs_of_pos (by norm_num)]; linarith)
      have h2 : ‖chordS1 ((1 / 4 : ℝ) * (circleParam t).val.im)‖ = 1 :=
        norm_chordS1 (by rw [abs_mul, abs_of_pos (by norm_num)]; linarith)
      exact torusThickMap_mem_openDom h1 h2 (by simp)
    have hψ_diff : DifferentiableAt ℝ ψ_ext (γ_tor t) := by
      have htθ : ContDiffAt ℝ ∞ torusThickInvTheta (γ_tor t) :=
        (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hγt_open)
      have htφ : ContDiffAt ℝ ∞ torusThickInvPhi (γ_tor t) :=
        ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hγt_open)
      have hre : |(circleParam t).val.re| ≤ 1 := by
        have := Complex.abs_re_le_norm (circleParam t).val
        rwa [mem_sphere_zero_iff_norm.mp (circleParam t).2] at this
      have him : |(circleParam t).val.im| ≤ 1 := by
        have := Complex.abs_im_le_norm (circleParam t).val
        rwa [mem_sphere_zero_iff_norm.mp (circleParam t).2] at this
      have h1 : ‖chordS1 ((1 / 4 : ℝ) * (circleParam t).val.re)‖ = 1 :=
        norm_chordS1 (by rw [abs_mul, abs_of_pos (by norm_num)]; linarith)
      have h2 : ‖chordS1 ((1 / 4 : ℝ) * (circleParam t).val.im)‖ = 1 :=
        norm_chordS1 (by rw [abs_mul, abs_of_pos (by norm_num)]; linarith)
      have hinv := torusThickInv_leftInverse h1 h2 (by simp : ‖(0 : Euc2)‖ ≤ 1)
      have hgt1 : (-1 : ℝ) < torusThickInvTheta (γ_tor t) 0 := by
        rw [show torusThickInvTheta (γ_tor t) = chordS1 ((1 / 4 : ℝ) * (circleParam t).val.re) from hinv.1]
        simp only [chordS1, Matrix.cons_val_zero]
        nlinarith [sq_abs ((circleParam t).val.re), abs_nonneg ((circleParam t).val.re)]
      have hgt2 : (-1 : ℝ) < torusThickInvPhi (γ_tor t) 0 := by
        rw [show torusThickInvPhi (γ_tor t) = chordS1 ((1 / 4 : ℝ) * (circleParam t).val.im) from hinv.2.1]
        simp only [chordS1, Matrix.cons_val_zero]
        nlinarith [sq_abs ((circleParam t).val.im), abs_nonneg ((circleParam t).val.im)]
      have hopen : IsOpen {θ : Euc2 | -1 < θ 0} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      have hc1 := (contDiffOn_chordInv.contDiffAt (hopen.mem_nhds hgt1)).comp (γ_tor t) htθ
      have hc2 := (contDiffOn_chordInv.contDiffAt (hopen.mem_nhds hgt2)).comp (γ_tor t) htφ
      have heq : ψ_ext = fun q => euc2ToComplex_A9 (WithLp.toLp 2 ![4 * chordInv (torusThickInvTheta q),
          4 * chordInv (torusThickInvPhi q)]) := funext fun q => by apply Complex.ext <;> rfl
      have hψ_cd : ContDiffAt ℝ ∞ ψ_ext (γ_tor t) := by
        rw [heq]
        refine euc2ToComplex_A9.toContinuousLinearEquiv.contDiff.contDiffAt.comp (γ_tor t)
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp (γ_tor t)
            (contDiffAt_pi.mpr fun i => ?_))
        fin_cases i
        · exact contDiffAt_const.mul hc1
        · exact contDiffAt_const.mul hc2
      exact hψ_cd.differentiableAt (by simp)
    have hcp_d0 : HasDerivAt (fun s : ℝ => (circleParam s).val) 0 t := by
      have h := hψ_diff.hasFDerivAt.comp_hasDerivAt t hγ_d
      rw [hγ_zero, map_zero] at h
      exact h.congr_of_eventuallyEq (Eventually.of_forall fun s => (hψ_comp s).symm)
    have hcp_d1 : HasDerivAt (fun s : ℝ => (circleParam s).val)
        (Complex.exp (↑(2 * Real.pi * t) * Complex.I) * (↑(2 * Real.pi) * Complex.I)) t := by
      have h1 : HasDerivAt (fun s : ℝ => (2 * Real.pi * s : ℝ)) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id' t).const_mul (2 * Real.pi)
      have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1).mul_const Complex.I
      exact h2.cexp
    have hne : Complex.exp (↑(2 * Real.pi * t) * Complex.I) * (↑(2 * Real.pi) * Complex.I) ≠ 0 :=
      mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero)
    exact hne (hcp_d1.unique hcp_d0)
  -- Apply `exists_circle_diffeo_lift_A9` to `f_inv`!
  obtain ⟨H_raw, oriPos, hH_cd, hH_lift, hH_ori⟩ := exists_circle_diffeo_lift_A9 hf_bij hg_cd hg_nd
  cases oriPos with
  | true =>
    simp only [↓reduceIte] at hH_ori
    refine ⟨true, H_raw, hH_cd, hH_ori.1, hH_ori.2, fun z hz v hv => ?_⟩
    have hzne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hiso := circleCollarIso_A9_eq_circle_map hH_lift hzne (by linarith : ‖z‖ ≤ 5 / 4)
    rw [hz, Complex.ofReal_one, one_mul] at hiso
    have hrad : (radialDirection z).val = z := by
      have h1 := scale_radialDirection z; rw [hz, one_smul] at h1; exact h1
    let uz : unitCircle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
    have hrad_eq : radialDirection z = uz := Subtype.ext hrad
    rw [hiso, hrad_eq, ← hQ_eq, map_add, hQ_cent, map_smul]
    let θ := (S.seamParam j).symm (bdryEquiv uz)
    let p_att : attachingRegion := ⟨(boundaryS1ToD2 θ, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), θ.2⟩
    have hQf : Q_base (oaiEuc2Iso.symm (f_inv uz).val) = θ.1 := by
      change Q_base (oaiEuc2Iso.symm (oaiEuc2Iso (Q_base θ.1))) = θ.1
      rw [LinearIsometryEquiv.symm_apply_apply, hQ_inv]
    rw [hQf]
    have hsg := S.seam_glue j p_att
    have hsp : S.seamParam j ⟨p_att.1.1.1, p_att.2⟩ = bdryEquiv uz :=
      (S.seamParam j).apply_symm_apply _
    have hpt : handleToEuc4 (punctureSeamMap g hg j p_att) =
        euc2ProdToEuc4 (punctureCenter g j + punctureRadius g • θ.1, v) := rfl
    rw [← hpt, hsg, hsp]; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hH_ori
    let H_pos : ℝ → ℝ := fun t => H_raw (-t)
    have hHpos_cd : ContDiff ℝ ∞ H_pos := hH_cd.comp contDiff_neg
    have hHpos_d : ∀ t : ℝ, 0 < deriv H_pos t := fun t => by
      have hd1 : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id' t).neg
      have hd2 : HasDerivAt H_raw (deriv H_raw (-t)) (-t) := (hH_cd.differentiable (by decide) (-t)).hasDerivAt
      have hcomp := hd2.comp t hd1
      change 0 < deriv (H_raw ∘ Neg.neg) t
      rw [hcomp.deriv, mul_neg_one]; linarith [hH_ori.1 (-t)]
    have hHpos_per : ∀ t : ℝ, H_pos (t + 1) = H_pos t + 1 := fun t => by
      dsimp only [H_pos]
      have h1 := hH_ori.2 (-(t + 1))
      rw [show -(t + 1) + 1 = -t by ring] at h1
      linarith
    let f_pos : unitCircle → unitCircle := fun u => f_inv ⟨star u.val, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_star]; exact mem_sphere_zero_iff_norm.mp u.2)⟩
    have hfpos_lift : ∀ t : ℝ, f_pos (circleParam t) = circleParam (H_pos t) := fun t => by
      have hstar : (⟨star (circleParam t).val, mem_sphere_zero_iff_norm.mpr (by
          rw [norm_star]; exact mem_sphere_zero_iff_norm.mp (circleParam t).2)⟩ : unitCircle) = circleParam (-t) := by
        apply Subtype.ext
        change star (Complex.exp (↑(2 * Real.pi * t) * Complex.I)) = Complex.exp (↑(2 * Real.pi * (-t)) * Complex.I)
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1
        rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
        push_cast; ring
      dsimp only [f_pos, H_pos]
      rw [hstar, hH_lift (-t)]
    refine ⟨false, H_pos, hHpos_cd, hHpos_d, hHpos_per, fun z hz v hv => ?_⟩
    have hzne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hiso := circleCollarIso_A9_eq_circle_map hfpos_lift hzne (by linarith : ‖z‖ ≤ 5 / 4)
    rw [hz, Complex.ofReal_one, one_mul] at hiso
    have hrad : (radialDirection z).val = z := by
      have h1 := scale_radialDirection z; rw [hz, one_smul] at h1; exact h1
    let uz : unitCircle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
    let uz_star : unitCircle := ⟨star z, mem_sphere_zero_iff_norm.mpr (by rw [norm_star, hz])⟩
    have hrad_eq : radialDirection z = uz := Subtype.ext hrad
    rw [hiso, hrad_eq, ← hQ_eq, map_add, hQ_cent, map_smul]
    let θ := (S.seamParam j).symm (bdryEquiv uz_star)
    let p_att : attachingRegion := ⟨(boundaryS1ToD2 θ, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), θ.2⟩
    have hQf : Q_base (oaiEuc2Iso.symm (f_pos uz).val) = θ.1 := by
      change Q_base (oaiEuc2Iso.symm (oaiEuc2Iso (Q_base θ.1))) = θ.1
      rw [LinearIsometryEquiv.symm_apply_apply, hQ_inv]
    rw [hQf]
    have hsg := S.seam_glue j p_att
    have hsp : S.seamParam j ⟨p_att.1.1.1, p_att.2⟩ = bdryEquiv uz_star :=
      (S.seamParam j).apply_symm_apply _
    have hpt : handleToEuc4 (punctureSeamMap g hg j p_att) =
        euc2ProdToEuc4 (punctureCenter g j + punctureRadius g • θ.1, v) := rfl
    rw [← hpt, hsg, hsp]
    have htor_eq : (bdryEquiv uz_star).1 = torusBridgeSigned_A9 false (diskInTorus z) := by
      change oaiTorusBridge_A9 (diskInTorus (star z)) = torusBridgeSigned_A9 false (diskInTorus z)
      rw [oaiTorusBridge_A9_diskInTorus (z := star z) (by rw [norm_star, hz]; norm_num),
        torusBridgeSigned_A9_diskInTorus false (z := z) (by rw [hz]; norm_num)]
      simp only [Bool.false_eq_true, ↓reduceIte]
    rw [htor_eq]

/-- Local 4D seam gluing at the `j`-th handle of `S` over the annulus `{1/2 ≤ ‖u‖ ≤ 15/8, ‖v‖ ≤ 1}`
(where `u` lives in `Euc2` via `oaiEuc2Iso.symm`):
- On `1/2 ≤ ‖u‖ ≤ 1 - 2δ`: agrees identically with
  `S.torusMap j (torusThickMap (torusBridgeSigned_A9 oriPos (diskInTorus (sphereInversion (oaiEuc2Iso u)))) v)`
- On `1 + ε_hi ≤ ‖u‖ ≤ 15/8`: agrees identically with
  `S.baseMap (Q_base (c_j + r_g • oaiEuc2Iso.symm (circleCollarIso_A9 H_pos (oaiEuc2Iso u))), v)`
- In particular, on `max (1 + ε_hi) (7/4) ≤ ‖u‖ ≤ 15/8`: agrees identically with
  `S.baseMap (Q_base (c_j + r_g • u), v)`! -/
theorem exists_stage_seam_glued_A9
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (reflBase : Bool)
    (j : Fin S.toThickened.genus) :
    ∃ (oriPos : Bool) (H_pos : ℝ → ℝ) (δ ε_hi : ℝ) (W_j : Set Euc4) (F_j : Euc4 → M),
      ContDiff ℝ ∞ H_pos ∧
      (∀ t : ℝ, 0 < deriv H_pos t) ∧
      (∀ t : ℝ, H_pos (t + 1) = H_pos t + 1) ∧
      0 < δ ∧ δ ≤ 1 / 8 ∧ (1 / 2 : ℝ) < 1 - 2 * δ ∧ 0 < ε_hi ∧ 1 + ε_hi < 15 / 8 ∧
      IsOpen W_j ∧
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 15 / 8 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ W_j ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_j W_j ∧
      (∀ z ∈ W_j, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_j z) ∘ F_j) z)) ∧
      InjOn F_j W_j ∧
      (∀ z ∈ W_j, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - 2 * δ →
        F_j z = S.torusMap j (torusThickMap
          (torusBridgeSigned_A9 oriPos (diskInTorus (sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z).1)))).1.1
          (torusBridgeSigned_A9 oriPos (diskInTorus (sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z).1)))).2.1
          (euc4ToEuc2Prod z).2)) ∧
      (∀ z ∈ W_j, 1 + ε_hi ≤ ‖(euc4ToEuc2Prod z).1‖ →
        F_j z = S.baseMap (euc2ProdToEuc4
          ((if reflBase then ⇑euc2Refl1_A9 else id)
            (punctureCenter S.toThickened.genus j +
              punctureRadius S.toThickened.genus • oaiEuc2Iso.symm (circleCollarIso_A9 H_pos (oaiEuc2Iso (euc4ToEuc2Prod z).1))),
           (euc4ToEuc2Prod z).2))) ∧
      (∀ z : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ < 1 →
        (euc4ToEuc2Prod z).2 = 0 →
        ∃ (w : Euc4), 1 / 2 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ < 1 ∧
          ‖(euc4ToEuc2Prod w).2‖ ≤ 1 ∧
          F_j z = S.torusMap j (torusThickMap
            (torusBridgeSigned_A9 oriPos (diskInTorus (sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod w).1)))).1.1
            (torusBridgeSigned_A9 oriPos (diskInTorus (sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod w).1)))).2.1
            (euc4ToEuc2Prod w).2)) ∧
      (∀ z : Euc4, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 15 / 8 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        ∃ (w : Euc4), 1 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 15 / 8 ∧
          ‖(euc4ToEuc2Prod w).2‖ ≤ 1 ∧
          let u_w := euc2ProdToEuc4
            ((if reflBase then ⇑euc2Refl1_A9 else id)
              (punctureCenter S.toThickened.genus j +
                punctureRadius S.toThickened.genus • oaiEuc2Iso.symm (circleCollarIso_A9 H_pos (oaiEuc2Iso (euc4ToEuc2Prod w).1))),
             (euc4ToEuc2Prod w).2)
          u_w ∈ handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos ∧
          F_j z = S.baseMap u_w) := by
  classical
  let g := S.toThickened.genus
  have hg : 1 ≤ g := S.genus_pos
  have hr : 0 < punctureRadius g := punctureRadius_pos hg
  let Q_base : Euc2 ≃ₗᵢ[ℝ] Euc2 := if reflBase then euc2Refl1_A9 else LinearIsometryEquiv.refl ℝ Euc2
  have hQ_eq : (⇑Q_base : Euc2 → Euc2) = if reflBase then ⇑euc2Refl1_A9 else id := by
    dsimp [Q_base]; cases reflBase <;> rfl
  have hQ_cent (k : Fin g) : Q_base (punctureCenter g k) = punctureCenter g k := by
    dsimp [Q_base]; cases reflBase
    · rfl
    · exact euc2Refl1_A9_punctureCenter g k
  obtain ⟨oriPos, H_pos, hH_cd, hH_pos, hH_per, hH_seam⟩ := exists_stage_seam_diffeo_A9 S reflBase j
  -- Inner map `F_in = S.torusMap j ∘ Ψ_in` on `{1/4 < ‖u‖ < 2, ‖v‖ < 3/2}`:
  let toChord : Euc4 → Euc4 := fun z =>
    let x := sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z).1)
    let x' := if oriPos then x else star x
    let q := (1 / 4 : ℝ) • euc2ToComplex_A9.symm x'
    torusThickMap (chordS1 (q 0)) (chordS1 (q 1)) (euc4ToEuc2Prod z).2
  let U_in_dom : Set Euc4 :=
    {z : Euc4 | 1 / 4 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} ∩
      toChord ⁻¹' S.torusOpenDom j
  let F_in : Euc4 → M := fun z => S.torusMap j (toChord z)
  have htoChord_eq : ∀ z : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ →
      toChord z = torusThickMap
        (torusBridgeSigned_A9 oriPos (diskInTorus (sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z).1)))).1.1
        (torusBridgeSigned_A9 oriPos (diskInTorus (sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z).1)))).2.1
        (euc4ToEuc2Prod z).2 := fun z hz => by
    have hnorm : ‖sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z).1)‖ ≤ 2 := by
      rw [norm_inversion, LinearIsometryEquiv.norm_map, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hbr := torusBridgeSigned_A9_diskInTorus oriPos hnorm
    rw [hbr]; rfl
  have htoChord_cd : ContDiffOn ℝ ∞ toChord
      {z : Euc4 | 1 / 4 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).2‖ < 3 / 2} := by
    intro z hz
    have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
    have hne : oaiEuc2Iso (euc4ToEuc2Prod z).1 ≠ 0 := by
      rw [← norm_ne_zero_iff, LinearIsometryEquiv.norm_map]; exact hu_pos.ne'
    have hinv_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod q).1)) z :=
      (sphereInversion_contDiffOn_A9.contDiffAt (isOpen_ne.mem_nhds hne)).comp z
        (oaiEuc2Iso.toContinuousLinearEquiv.contDiff.comp euc4FstCLM.contDiff).contDiffAt
    have hx'_cd : ContDiffAt ℝ ∞ (fun q : Euc4 =>
        if oriPos then sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod q).1)
        else star (sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod q).1))) z := by
      cases oriPos
      · exact Complex.conjCLE.contDiff.contDiffAt.comp z hinv_cd
      · exact hinv_cd
    have hq_cd : ContDiffAt ℝ ∞ (fun q : Euc4 =>
        (1 / 4 : ℝ) • euc2ToComplex_A9.symm (if oriPos then sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod q).1)
        else star (sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod q).1)))) z :=
      (euc2ToComplex_A9.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z hx'_cd).const_smul (1 / 4 : ℝ)
    have hq_lt : ‖(1 / 4 : ℝ) • euc2ToComplex_A9.symm (if oriPos then sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z).1)
        else star (sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z).1)))‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
        LinearIsometryEquiv.norm_map]
      have h1 : ‖sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z).1)‖ < 4 := by
        rw [norm_inversion, LinearIsometryEquiv.norm_map, inv_lt_comm₀ hu_pos (by norm_num)]; linarith [hz.1]
      cases oriPos <;> simp <;> linarith
    have hch (i : Fin 2) : ContDiffAt ℝ ∞ (fun q : Euc4 =>
        chordS1 (((1 / 4 : ℝ) • euc2ToComplex_A9.symm (if oriPos then sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod q).1)
        else star (sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod q).1)))) i)) z := by
      have hi : |((1 / 4 : ℝ) • euc2ToComplex_A9.symm (if oriPos then sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z).1)
          else star (sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z).1)))) i| < 2 := by
        have h1 := PiLp.norm_apply_le ((1 / 4 : ℝ) • euc2ToComplex_A9.symm (if oriPos then sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z).1)
            else star (sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z).1)))) i
        rw [Real.norm_eq_abs] at h1; linarith
      exact (contDiffOn_chordS1.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [(abs_lt.mp hi).1], by linarith [(abs_lt.mp hi).2]⟩)).comp z
        ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp z hq_cd)
    have hv (i : Fin 2) : ContDiffAt ℝ ∞ (fun q : Euc4 => (euc4ToEuc2Prod q).2 i) z :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp euc4SndCLM.contDiff).contDiffAt
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
      (((contDiffAt_const.add (contDiffAt_const.mul (hv 0))).smul (hch 0)).prodMk
        ((contDiffAt_const.add (contDiffAt_const.mul (hv 1))).smul (hch 1)))).contDiffWithinAt
  -- Explicit inverse of `toChord` on `{1/4 < ‖u‖, ‖v‖ < 3/2}`!
  let toChordInv : Euc4 → Euc4 := fun y =>
    let q : Euc2 := WithLp.toLp 2 ![chordInv (torusThickInvTheta y), chordInv (torusThickInvPhi y)]
    let x' : ℂ := (4 : ℝ) • euc2ToComplex_A9 q
    let x : ℂ := if oriPos then x' else star x'
    euc2ProdToEuc4 (oaiEuc2Iso.symm (sphereInversion x), torusThickInvV y)
  have htoChord_inv_left : ∀ z : Euc4, 1 / 4 < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).2‖ < 3 / 2 →
      toChord z ∈ torusThickOpenDom ∧ toChordInv (toChord z) = z := by
    intro z hz1 hz2
    have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
    let x := sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z).1)
    let x' := if oriPos then x else star x
    let q := (1 / 4 : ℝ) • euc2ToComplex_A9.symm x'
    have hq_lt : ‖q‖ < 1 := by
      dsimp [q, x', x]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), LinearIsometryEquiv.norm_map]
      have h1 : ‖sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z).1)‖ < 4 := by
        rw [norm_inversion, LinearIsometryEquiv.norm_map, inv_lt_comm₀ hu_pos (by norm_num)]; linarith
      cases oriPos <;> simp <;> linarith
    have hi (i : Fin 2) : |q i| < 2 := by
      have h1 := PiLp.norm_apply_le q i; rw [Real.norm_eq_abs] at h1; linarith
    have hn0 : ‖chordS1 (q 0)‖ = 1 := norm_chordS1 (hi 0).le
    have hn1 : ‖chordS1 (q 1)‖ = 1 := norm_chordS1 (hi 1).le
    have hv0 : |(euc4ToEuc2Prod z).2 0| < 2 := by
      have h1 := PiLp.norm_apply_le (euc4ToEuc2Prod z).2 0; rw [Real.norm_eq_abs] at h1; linarith
    have hv1 : |(euc4ToEuc2Prod z).2 1| < 2 := by
      have h1 := PiLp.norm_apply_le (euc4ToEuc2Prod z).2 1; rw [Real.norm_eq_abs] at h1; linarith
    have hc0 : 0 < 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 0 := by linarith [(abs_lt.mp hv0).1]
    have hc1 : 0 < 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 1 := by linarith [(abs_lt.mp hv1).1]
    have hnm1 : ‖(euc4ToEuc2Prod (toChord z)).1‖ = 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 0 := by
      rw [show (euc4ToEuc2Prod (toChord z)).1 = (1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 0) • chordS1 (q 0) from
        by simp [toChord, torusThickMap, q, x', x, euc4ToEuc2Prod_euc2ProdToEuc4]]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0, hn0, mul_one]
    have hnm2 : ‖(euc4ToEuc2Prod (toChord z)).2‖ = 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 1 := by
      rw [show (euc4ToEuc2Prod (toChord z)).2 = (1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 1) • chordS1 (q 1) from
        by simp [toChord, torusThickMap, q, x', x, euc4ToEuc2Prod_euc2ProdToEuc4]]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc1, hn1, mul_one]
    have hdom : toChord z ∈ torusThickOpenDom := by
      change 1 / 2 < _ ∧ _ < 3 / 2 ∧ 1 / 2 < _ ∧ _ < 3 / 2
      rw [hnm1, hnm2]
      exact ⟨by linarith [(abs_lt.mp hv0).1], by linarith [(abs_lt.mp hv0).2],
        by linarith [(abs_lt.mp hv1).1], by linarith [(abs_lt.mp hv1).2]⟩
    have hθ : torusThickInvTheta (toChord z) = chordS1 (q 0) := by
      unfold torusThickInvTheta; rw [hnm1]
      simp only [toChord, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, q, x', x]
      rw [inv_mul_cancel₀ hc0.ne', one_smul]
    have hφ : torusThickInvPhi (toChord z) = chordS1 (q 1) := by
      unfold torusThickInvPhi; rw [hnm2]
      simp only [toChord, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, q, x', x]
      rw [inv_mul_cancel₀ hc1.ne', one_smul]
    have hv : torusThickInvV (toChord z) = (euc4ToEuc2Prod z).2 := by
      unfold torusThickInvV; rw [hnm1, hnm2]; ext i; fin_cases i <;> simp
    refine ⟨hdom, ?_⟩
    dsimp only [toChordInv]
    rw [hθ, hφ, hv, chordInv_chordS1 (hi 0), chordInv_chordS1 (hi 1)]
    have hq_rec : (WithLp.toLp 2 ![q 0, q 1] : Euc2) = q := by ext i; fin_cases i <;> rfl
    rw [hq_rec]
    have hx'_rec : (4 : ℝ) • euc2ToComplex_A9 q = x' := by
      dsimp [q]; rw [euc2ToComplex_A9.map_smul, LinearIsometryEquiv.apply_symm_apply]
      simp only [Complex.real_smul]; push_cast; ring
    rw [hx'_rec]
    have hx_rec : (if oriPos then x' else star x') = x := by
      dsimp [x']; cases oriPos <;> simp
    rw [hx_rec]
    dsimp [x]
    rw [inversion_inversion, LinearIsometryEquiv.symm_apply_apply, euc2ProdToEuc4_euc4ToEuc2Prod]
  have htoChord_bij : ∀ z : Euc4, 1 / 4 < ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).2‖ < 3 / 2 →
      Function.Bijective (fderiv ℝ toChord z) := by
    intro z hz1 hz2
    have hOpen : IsOpen {q : Euc4 | 1 / 4 < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).2‖ < 3 / 2} :=
      (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
    have hF_diff : DifferentiableAt ℝ toChord z :=
      (htoChord_cd.contDiffAt (hOpen.mem_nhds ⟨hz1, hz2⟩)).differentiableAt (by simp)
    have hdom := (htoChord_inv_left z hz1 hz2).1
    have hG_diff : DifferentiableAt ℝ toChordInv (toChord z) := by
      let y := toChord z
      have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
      let x := sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z).1)
      let x' := if oriPos then x else star x
      let q := (1 / 4 : ℝ) • euc2ToComplex_A9.symm x'
      have hq_lt : ‖q‖ < 1 := by
        dsimp [q, x', x]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), LinearIsometryEquiv.norm_map]
        have h1 : ‖sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z).1)‖ < 4 := by
          rw [norm_inversion, LinearIsometryEquiv.norm_map, inv_lt_comm₀ hu_pos (by norm_num)]; linarith
        cases oriPos <;> simp <;> linarith
      have hi (i : Fin 2) : |q i| < 2 := by
        have h1 := PiLp.norm_apply_le q i; rw [Real.norm_eq_abs] at h1; linarith
      have hv0 : |(euc4ToEuc2Prod z).2 0| < 2 := by
        have h1 := PiLp.norm_apply_le (euc4ToEuc2Prod z).2 0; rw [Real.norm_eq_abs] at h1; linarith
      have hv1 : |(euc4ToEuc2Prod z).2 1| < 2 := by
        have h1 := PiLp.norm_apply_le (euc4ToEuc2Prod z).2 1; rw [Real.norm_eq_abs] at h1; linarith
      have hc0 : 0 < 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 0 := by linarith [(abs_lt.mp hv0).1]
      have hc1 : 0 < 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 1 := by linarith [(abs_lt.mp hv1).1]
      have hn0 : ‖chordS1 (q 0)‖ = 1 := norm_chordS1 (hi 0).le
      have hn1 : ‖chordS1 (q 1)‖ = 1 := norm_chordS1 (hi 1).le
      have hnm1 : ‖(euc4ToEuc2Prod y).1‖ = 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 0 := by
        rw [show (euc4ToEuc2Prod y).1 = (1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 0) • chordS1 (q 0) from
          by simp [y, toChord, torusThickMap, q, x', x, euc4ToEuc2Prod_euc2ProdToEuc4]]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0, hn0, mul_one]
      have hnm2 : ‖(euc4ToEuc2Prod y).2‖ = 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 1 := by
        rw [show (euc4ToEuc2Prod y).2 = (1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 1) • chordS1 (q 1) from
          by simp [y, toChord, torusThickMap, q, x', x, euc4ToEuc2Prod_euc2ProdToEuc4]]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc1, hn1, mul_one]
      have hθ : torusThickInvTheta y = chordS1 (q 0) := by
        unfold torusThickInvTheta; rw [hnm1]
        simp only [y, toChord, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, q, x', x]
        rw [inv_mul_cancel₀ hc0.ne', one_smul]
      have hφ : torusThickInvPhi y = chordS1 (q 1) := by
        unfold torusThickInvPhi; rw [hnm2]
        simp only [y, toChord, torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, q, x', x]
        rw [inv_mul_cancel₀ hc1.ne', one_smul]
      have htθ : ContDiffAt ℝ ∞ torusThickInvTheta y :=
        (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hdom)
      have htφ : ContDiffAt ℝ ∞ torusThickInvPhi y :=
        ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hdom)
      have htv : ContDiffAt ℝ ∞ torusThickInvV y :=
        ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hdom)
      have hopen : IsOpen {θ : Euc2 | -1 < θ 0} :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
      have hgt1 : -1 < torusThickInvTheta y 0 := by
        rw [hθ]; simp only [chordS1, Matrix.cons_val_zero]
        have hq0 : q 0 ^ 2 < 1 := by
          have := PiLp.norm_apply_le q 0; rw [Real.norm_eq_abs] at this
          rw [← sq_abs]; nlinarith [abs_nonneg (q 0)]
        linarith
      have hgt2 : -1 < torusThickInvPhi y 0 := by
        rw [hφ]; simp only [chordS1, Matrix.cons_val_zero]
        have hq1 : q 1 ^ 2 < 1 := by
          have := PiLp.norm_apply_le q 1; rw [Real.norm_eq_abs] at this
          rw [← sq_abs]; nlinarith [abs_nonneg (q 1)]
        linarith
      have hq_cd : ContDiffAt ℝ ∞ (fun w => (WithLp.toLp 2 ![chordInv (torusThickInvTheta w), chordInv (torusThickInvPhi w)] : Euc2)) y := by
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp y (contDiffAt_pi.mpr fun i => ?_)
        fin_cases i
        · exact (contDiffOn_chordInv.contDiffAt (hopen.mem_nhds hgt1)).comp y htθ
        · exact (contDiffOn_chordInv.contDiffAt (hopen.mem_nhds hgt2)).comp y htφ
      have hx'_cd : ContDiffAt ℝ ∞ (fun w => (4 : ℝ) • euc2ToComplex_A9 (WithLp.toLp 2 ![chordInv (torusThickInvTheta w), chordInv (torusThickInvPhi w)])) y :=
        (euc2ToComplex_A9.toContinuousLinearEquiv.contDiff.contDiffAt.comp y hq_cd).const_smul (4 : ℝ)
      have hx_cd : ContDiffAt ℝ ∞ (fun w =>
          let xw := (4 : ℝ) • euc2ToComplex_A9 (WithLp.toLp 2 ![chordInv (torusThickInvTheta w), chordInv (torusThickInvPhi w)])
          if oriPos then xw else star xw) y := by
        cases oriPos
        · exact Complex.conjCLE.contDiff.contDiffAt.comp y hx'_cd
        · exact hx'_cd
      have hx_val_ne : (let xw := (4 : ℝ) • euc2ToComplex_A9 (WithLp.toLp 2 ![chordInv (torusThickInvTheta y), chordInv (torusThickInvPhi y)])
          if oriPos then xw else star xw) ≠ 0 := by
        dsimp only
        rw [hθ, hφ, chordInv_chordS1 (hi 0), chordInv_chordS1 (hi 1)]
        have hqr : (WithLp.toLp 2 ![q 0, q 1] : Euc2) = q := by ext i; fin_cases i <;> rfl
        have hx'r : (4 : ℝ) • euc2ToComplex_A9 q = x' := by
          dsimp [q]; rw [euc2ToComplex_A9.map_smul, LinearIsometryEquiv.apply_symm_apply]
          simp only [Complex.real_smul]; push_cast; ring
        rw [hqr, hx'r,
          show (if oriPos then x' else star x') = x by dsimp [x']; cases oriPos <;> simp]
        change sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z).1) ≠ 0
        rw [← norm_ne_zero_iff, norm_inversion, LinearIsometryEquiv.norm_map]
        exact inv_ne_zero hu_pos.ne'
      have hsi_cd : ContDiffAt ℝ ∞ (fun w => sphereInversion
          (let xw := (4 : ℝ) • euc2ToComplex_A9 (WithLp.toLp 2 ![chordInv (torusThickInvTheta w), chordInv (torusThickInvPhi w)])
           if oriPos then xw else star xw)) y :=
        ContDiffAt.comp (g := sphereInversion) y
          (sphereInversion_contDiffOn_A9.contDiffAt (isOpen_ne.mem_nhds hx_val_ne)) hx_cd
      exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp y
        ((oaiEuc2Iso.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp y hsi_cd).prodMk htv)).differentiableAt (by simp)
    have hleft : (toChordInv ∘ toChord) =ᶠ[𝓝 z] id := by
      filter_upwards [hOpen.mem_nhds ⟨hz1, hz2⟩] with q hq
      exact (htoChord_inv_left q hq.1 hq.2).2
    have hfd := hleft.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp z hG_diff hF_diff, fderiv_id] at hfd
    have hi : Function.Injective (fderiv ℝ toChord z) := fun u v huv => by
      have ha (w : Euc4) : fderiv ℝ toChordInv (toChord z) (fderiv ℝ toChord z w) = w :=
        congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w) hfd
      rw [← ha u, ← ha v, huv]
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
  -- Outer map `F_out = S.baseMap ∘ Ψ_out` on `{‖u‖ > 0}`:
  let Ψ_out : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 (Q_base (punctureCenter g j +
      punctureRadius g • oaiEuc2Iso.symm (circleCollarIso_A9 H_pos (oaiEuc2Iso (euc4ToEuc2Prod z).1))),
      (euc4ToEuc2Prod z).2)
  let U_out_dom : Set Euc4 :=
    {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖} ∩ Ψ_out ⁻¹' S.baseOpenDom
  let F_out : Euc4 → M := fun z => S.baseMap (Ψ_out z)
  have hQ_cd : ContDiff ℝ ∞ (⇑Q_base : Euc2 → Euc2) := by
    dsimp [Q_base]; cases reflBase
    · exact (LinearIsometryEquiv.refl ℝ Euc2).toContinuousLinearEquiv.contDiff
    · exact euc2Refl1_A9.toContinuousLinearEquiv.contDiff
  have hΨ_out_cd : ContDiffOn ℝ ∞ Ψ_out {z : Euc4 | 0 < ‖(euc4ToEuc2Prod z).1‖} := by
    intro z hz
    have hne : oaiEuc2Iso (euc4ToEuc2Prod z).1 ≠ 0 := by
      rw [← norm_ne_zero_iff, LinearIsometryEquiv.norm_map]; exact hz.ne'
    have hcc : ContDiffAt ℝ ∞ (fun q : Euc4 => circleCollarIso_A9 H_pos (oaiEuc2Iso (euc4ToEuc2Prod q).1)) z :=
      ((circleCollarIso_A9_contDiffOn hH_cd hH_per).contDiffAt (isOpen_ne.mem_nhds hne)).comp z
        (oaiEuc2Iso.toContinuousLinearEquiv.contDiff.comp euc4FstCLM.contDiff).contDiffAt
    have hfst_cd : ContDiffAt ℝ ∞ (fun q : Euc4 => Q_base (punctureCenter g j +
        punctureRadius g • oaiEuc2Iso.symm (circleCollarIso_A9 H_pos (oaiEuc2Iso (euc4ToEuc2Prod q).1)))) z :=
      hQ_cd.contDiffAt.comp z (contDiffAt_const.add
        ((oaiEuc2Iso.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z hcc).const_smul (punctureRadius g)))
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
      (hfst_cd.prodMk euc4SndCLM.contDiff.contDiffAt)).contDiffWithinAt
  have hΨ_out_bij : ∀ z : Euc4, 0 < ‖(euc4ToEuc2Prod z).1‖ → Function.Bijective (fderiv ℝ Ψ_out z) := by
    intro z hz
    have hne : oaiEuc2Iso (euc4ToEuc2Prod z).1 ≠ 0 := by
      rw [← norm_ne_zero_iff, LinearIsometryEquiv.norm_map]; exact hz.ne'
    let L1 : ℂ → Euc2 := fun w => Q_base (punctureCenter g j + punctureRadius g • oaiEuc2Iso.symm w)
    let g1 : Euc2 → Euc2 := fun u => L1 (circleCollarIso_A9 H_pos (oaiEuc2Iso u))
    have hg1_bij : Function.Bijective (fderiv ℝ g1 (euc4ToEuc2Prod z).1) := by
      have hL1_cd : ContDiff ℝ ∞ L1 :=
        hQ_cd.comp (contDiff_const.add (oaiEuc2Iso.symm.toContinuousLinearEquiv.contDiff.const_smul (punctureRadius g)))
      have hL1_bij : Function.Bijective (fderiv ℝ L1 (circleCollarIso_A9 H_pos (oaiEuc2Iso (euc4ToEuc2Prod z).1))) := by
        let A : ℂ →L[ℝ] Euc2 :=
          punctureRadius g • (Q_base.toContinuousLinearEquiv.toContinuousLinearMap.comp
            oaiEuc2Iso.symm.toContinuousLinearEquiv.toContinuousLinearMap)
        have hL1_eq : L1 = fun w => Q_base (punctureCenter g j) + A w := funext fun w => by
          simp [L1, A, map_add, map_smul]
        rw [hL1_eq, fderiv_const_add, A.fderiv]
        have hiA : Function.Injective A := fun u v huv => by
          dsimp [A] at huv
          exact oaiEuc2Iso.symm.injective (Q_base.injective (smul_right_injective Euc2 hr.ne' huv))
        exact ⟨hiA, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin])).mp hiA⟩
      have hd_oai := oaiEuc2Iso.toContinuousLinearEquiv.differentiableAt (x := (euc4ToEuc2Prod z).1)
      have hd_cc := ((circleCollarIso_A9_contDiffOn hH_cd hH_per).contDiffAt (isOpen_ne.mem_nhds hne)).differentiableAt (by simp)
      have hd_L1 : DifferentiableAt ℝ L1 (circleCollarIso_A9 H_pos (oaiEuc2Iso (euc4ToEuc2Prod z).1)) :=
        hL1_cd.differentiable (by decide) _
      have hoai_fd : fderiv ℝ (⇑oaiEuc2Iso) (euc4ToEuc2Prod z).1 =
          oaiEuc2Iso.toContinuousLinearEquiv.toContinuousLinearMap :=
        oaiEuc2Iso.toContinuousLinearEquiv.hasFDerivAt.fderiv
      change Function.Bijective (fderiv ℝ (L1 ∘ (circleCollarIso_A9 H_pos ∘ oaiEuc2Iso)) (euc4ToEuc2Prod z).1)
      rw [fderiv_comp (euc4ToEuc2Prod z).1 hd_L1 (hd_cc.comp (euc4ToEuc2Prod z).1 hd_oai),
        fderiv_comp (euc4ToEuc2Prod z).1 hd_cc hd_oai, hoai_fd]
      exact (hL1_bij.comp (circleCollarIso_A9_bijective_fderiv hH_cd hH_pos hH_per hne)).comp
        oaiEuc2Iso.toContinuousLinearEquiv.bijective
    have hg1_diff : DifferentiableAt ℝ g1 (euc4ToEuc2Prod z).1 := by
      have hL1_cd : ContDiff ℝ ∞ L1 :=
        hQ_cd.comp (contDiff_const.add (oaiEuc2Iso.symm.toContinuousLinearEquiv.contDiff.const_smul (punctureRadius g)))
      have h1 : ContDiffAt ℝ ∞ g1 (euc4ToEuc2Prod z).1 :=
        hL1_cd.contDiffAt.comp (euc4ToEuc2Prod z).1
          (((circleCollarIso_A9_contDiffOn hH_cd hH_per).contDiffAt (isOpen_ne.mem_nhds hne)).comp (euc4ToEuc2Prod z).1
            oaiEuc2Iso.toContinuousLinearEquiv.contDiff.contDiffAt)
      exact h1.differentiableAt (by simp)
    have hpair_d : HasFDerivAt (fun q => (g1 (euc4FstCLM q), euc4SndCLM q))
        ((fderiv ℝ g1 (euc4ToEuc2Prod z).1).comp euc4FstCLM |>.prod euc4SndCLM) z := by
      have h1 : HasFDerivAt (g1 ∘ euc4FstCLM) ((fderiv ℝ g1 (euc4ToEuc2Prod z).1).comp euc4FstCLM) z :=
        hg1_diff.hasFDerivAt.comp z euc4FstCLM.hasFDerivAt
      exact h1.prodMk euc4SndCLM.hasFDerivAt
    have hfd_eq : fderiv ℝ Ψ_out z =
        euc2ProdToEuc4CLM.comp ((fderiv ℝ g1 (euc4ToEuc2Prod z).1).comp euc4FstCLM |>.prod euc4SndCLM) :=
      (euc2ProdToEuc4CLM.hasFDerivAt.comp z hpair_d).fderiv
    rw [hfd_eq]
    have hi : Function.Injective (euc2ProdToEuc4CLM.comp ((fderiv ℝ g1 (euc4ToEuc2Prod z).1).comp euc4FstCLM |>.prod euc4SndCLM)) := by
      intro u v huv
      have h1 := congrArg euc4ToEuc2Prod huv
      change euc4ToEuc2Prod (euc2ProdToEuc4 ((fderiv ℝ g1 (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod u).1, (euc4ToEuc2Prod u).2)) =
        euc4ToEuc2Prod (euc2ProdToEuc4 ((fderiv ℝ g1 (euc4ToEuc2Prod z).1) (euc4ToEuc2Prod v).1, (euc4ToEuc2Prod v).2)) at h1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at h1
      have hfst := hg1_bij.1 h1.1
      apply euc4HomeoEuc2Prod.injective
      exact Prod.ext hfst h1.2
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
  -- Check that `Ψ_out` maps `{1 ≤ ‖u‖ ≤ 15/8, ‖v‖ ≤ 1}` into `handleToEuc4 '' puncturedDiscBase g hg`!
  have hΨ_out_mem_base : ∀ z : Euc4, 1 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 15 / 8 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → Ψ_out z ∈ handleToEuc4 '' puncturedDiscBase g hg := by
    intro z h1 h2 hv
    let u' : Euc2 := oaiEuc2Iso.symm (circleCollarIso_A9 H_pos (oaiEuc2Iso (euc4ToEuc2Prod z).1))
    have hu'_norm : ‖u'‖ = ‖(euc4ToEuc2Prod z).1‖ := by
      dsimp [u']
      rw [LinearIsometryEquiv.norm_map, circleCollarIso_A9_norm, LinearIsometryEquiv.norm_map]
    let p_u : Euc2 := Q_base (punctureCenter g j + punctureRadius g • u')
    have hp_norm : ‖p_u‖ ≤ 1 := by
      dsimp [p_u]; rw [LinearIsometryEquiv.norm_map]
      have hlt := punctureCenter_norm_add_radius_lt_quarter hg j
      have hr14 : punctureRadius g < 1 / 4 := by linarith [norm_nonneg (punctureCenter g j)]
      have htri : ‖punctureCenter g j + punctureRadius g • u'‖ ≤
          ‖punctureCenter g j‖ + punctureRadius g * ‖u'‖ := by
        calc ‖punctureCenter g j + punctureRadius g • u'‖
            ≤ ‖punctureCenter g j‖ + ‖punctureRadius g • u'‖ := norm_add_le _ _
          _ = ‖punctureCenter g j‖ + punctureRadius g * ‖u'‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      nlinarith
    refine ⟨(⟨p_u, mem_closedBall_zero_iff.mpr hp_norm⟩, ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv⟩), ?_, rfl⟩
    intro k
    change punctureRadius g ≤ ‖p_u - punctureCenter g k‖
    have heq_norm : ‖p_u - punctureCenter g k‖ = ‖punctureCenter g j + punctureRadius g • u' - punctureCenter g k‖ := by
      dsimp [p_u]
      conv_lhs => rw [← hQ_cent k]
      rw [← map_sub, LinearIsometryEquiv.norm_map]
    rw [heq_norm]
    by_cases hjk : j = k
    · subst hjk; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu'_norm]
      nlinarith
    · have hsep := punctureCenter_sep hg hjk
      have htri : ‖punctureCenter g j - punctureCenter g k‖ ≤
          ‖punctureCenter g j + punctureRadius g • u' - punctureCenter g k‖ + ‖punctureRadius g • u'‖ := by
        have h1' : punctureCenter g j - punctureCenter g k =
            (punctureCenter g j + punctureRadius g • u' - punctureCenter g k) - punctureRadius g • u' := by abel
        rw [h1']; exact norm_sub_le _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu'_norm] at htri
      nlinarith
  -- Check `toChord` maps `{1/2 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1}` into `modelPuncturedTorus4D`!
  have htoChord_mem_tor : ∀ z : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → toChord z ∈ modelPuncturedTorus4D := by
    intro z hlo hhi hv
    rw [htoChord_eq z hlo]
    have hinv_ge : 1 ≤ ‖sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z).1)‖ := by
      rw [norm_inversion, LinearIsometryEquiv.norm_map, one_le_inv₀ (by linarith)]; exact hhi
    have hinv_le : ‖sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z).1)‖ ≤ 2 := by
      rw [norm_inversion, LinearIsometryEquiv.norm_map, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    exact ⟨(torusBridgeSigned_A9 oriPos (diskInTorus (sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z).1))),
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv⟩),
      ⟨(torusBridgeSigned_A9_mem_puncturedTorus_iff oriPos _).mp ((puncturedTorus_diskInTorus hinv_le).mpr hinv_ge),
       mem_univ _⟩, rfl⟩
  -- Apply `exists_glued_4d_annulus_seam_A9` with `r_lo = 1/2`, `r_hi = 15/8`!
  have hU_in_open : IsOpen U_in_dom :=
    htoChord_cd.continuousOn.isOpen_inter_preimage
      ((isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
      (S.isOpen_torusOpenDom j)
  have hU_out_open : IsOpen U_out_dom :=
    hΨ_out_cd.continuousOn.isOpen_inter_preimage
      (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous))
      S.isOpen_baseOpenDom
  have hSub_in : {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_in_dom :=
    fun z ⟨h1, h2, h3⟩ => ⟨⟨by linarith, by linarith⟩, S.torus_subset_dom j (htoChord_mem_tor z h1 h2 h3)⟩
  have hSub_out : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 15 / 8 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_out_dom :=
    fun z ⟨h1, h2, h3⟩ => ⟨show (0 : ℝ) < ‖(euc4ToEuc2Prod z).1‖ by linarith, S.base_subset_dom (hΨ_out_mem_base z h1 h2 h3)⟩
  have hFin_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_in U_in_dom :=
    (S.contMDiffOn_torusMap j).comp (htoChord_cd.mono inter_subset_left).contMDiffOn (fun _ hz => hz.2)
  have hFin_bij : ∀ z ∈ U_in_dom, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_in z) ∘ F_in) z) := fun z hz => by
    have hOpen : IsOpen {q : Euc4 | 1 / 4 < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).2‖ < 3 / 2} :=
      (isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        (isOpen_lt (continuous_norm.comp euc4SndCLM.continuous) continuous_const)
    have h1 := (htoChord_cd.contDiffAt (hOpen.mem_nhds hz.1)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (chartAt Euc4 (S.torusMap j (toChord z)) ∘ S.torusMap j) (toChord z) :=
      ((((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := S.torusMap j (toChord z))).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp (toChord z)
        ((S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hz.2))).mdifferentiableAt (by simp)).differentiableAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S.torusMap j (toChord z)) ∘ S.torusMap j) ∘ toChord) z)
    rw [fderiv_comp z h2 h1]
    exact (S.bij_fderiv_torusMap j (toChord z) hz.2).comp (htoChord_bij z hz.1.1 hz.1.2)
  have hFin_inj : InjOn F_in {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
    intro x hx y hy hEq
    have htc := S.injOn_torus j (htoChord_mem_tor x hx.1 hx.2.1 hx.2.2) (htoChord_mem_tor y hy.1 hy.2.1 hy.2.2) hEq
    rw [← (htoChord_inv_left x (by linarith [hx.1]) (by linarith [hx.2.2])).2,
      ← (htoChord_inv_left y (by linarith [hy.1]) (by linarith [hy.2.2])).2, htc]
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out_dom :=
    S.contMDiffOn_baseMap.comp (hΨ_out_cd.mono inter_subset_left).contMDiffOn (fun _ hz => hz.2)
  have hFout_bij : ∀ z ∈ U_out_dom, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := fun z hz => by
    have hOpen : IsOpen {q : Euc4 | 0 < ‖(euc4ToEuc2Prod q).1‖} :=
      isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)
    have h1 := (hΨ_out_cd.contDiffAt (hOpen.mem_nhds hz.1)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (chartAt Euc4 (S.baseMap (Ψ_out z)) ∘ S.baseMap) (Ψ_out z) :=
      ((((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := S.baseMap (Ψ_out z))).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp (Ψ_out z)
        (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hz.2))).mdifferentiableAt (by simp)).differentiableAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S.baseMap (Ψ_out z)) ∘ S.baseMap) ∘ Ψ_out) z)
    rw [fderiv_comp z h2 h1]
    exact (S.bij_fderiv_baseMap (Ψ_out z) hz.2).comp (hΨ_out_bij z hz.1)
  have hFout_inj : InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 15 / 8 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
    intro x hx y hy hEq
    have hψ := S.injOn_base (hΨ_out_mem_base x hx.1 hx.2.1 hx.2.2) (hΨ_out_mem_base y hy.1 hy.2.1 hy.2.2) hEq
    have hpair := congrArg euc4ToEuc2Prod hψ
    simp only [Ψ_out, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hpair
    have hcc : circleCollarIso_A9 H_pos (oaiEuc2Iso (euc4ToEuc2Prod x).1) =
        circleCollarIso_A9 H_pos (oaiEuc2Iso (euc4ToEuc2Prod y).1) := by
      have h1 := Q_base.injective hpair.1
      have h2 := add_left_cancel h1
      have h3 := smul_right_injective Euc2 hr.ne' h2
      exact oaiEuc2Iso.symm.injective h3
    have hxne : oaiEuc2Iso (euc4ToEuc2Prod x).1 ≠ 0 := by
      rw [← norm_ne_zero_iff, LinearIsometryEquiv.norm_map]; linarith [hx.1]
    have hyne : oaiEuc2Iso (euc4ToEuc2Prod y).1 ≠ 0 := by
      rw [← norm_ne_zero_iff, LinearIsometryEquiv.norm_map]; linarith [hy.1]
    have hfst := oaiEuc2Iso.injective (circleCollarIso_A9_injOn hH_cd hH_pos hH_per hxne hyne hcc)
    apply euc4HomeoEuc2Prod.injective
    exact Prod.ext hfst hpair.2
  have hSeam : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 → F_in z = F_out z := by
    intro z h1 h2
    dsimp only [F_in, F_out, Ψ_out]
    rw [htoChord_eq z (by linarith), hQ_eq,
      inversion_eq_on_circle (mem_unitCircleSet.mpr (by rw [LinearIsometryEquiv.norm_map, h1]))]
    exact (hH_seam (oaiEuc2Iso (euc4ToEuc2Prod z).1) (by rw [LinearIsometryEquiv.norm_map, h1])
      (euc4ToEuc2Prod z).2 h2).symm
  have hDisj : ∀ z₁ z₂ : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z₁).1‖ → ‖(euc4ToEuc2Prod z₁).1‖ < 1 →
      ‖(euc4ToEuc2Prod z₁).2‖ ≤ 1 → 1 ≤ ‖(euc4ToEuc2Prod z₂).1‖ → ‖(euc4ToEuc2Prod z₂).1‖ ≤ 15 / 8 →
      ‖(euc4ToEuc2Prod z₂).2‖ ≤ 1 → F_in z₁ ≠ F_out z₂ := by
    intro z₁ z₂ h1lo h1hi hv1 h2lo h2hi hv2 hEq
    -- By `S.base_inter_torus j`, `F_in z₁ = F_out z₂` must lie in `S.baseMap '' (handleToEuc4 '' punctureSeam g j)`,
    -- which equals `S.torusMap j '' {torusThickMap θ φ v | (θ, φ) ∈ torusPuncturedBdry}`!
    have hmem_inter : F_out z₂ ∈
        (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) ∩ (S.torusMap j '' modelPuncturedTorus4D) :=
      ⟨⟨Ψ_out z₂, hΨ_out_mem_base z₂ h2lo h2hi hv2, rfl⟩,
       ⟨toChord z₁, htoChord_mem_tor z₁ h1lo h1hi.le hv1, hEq⟩⟩
    rw [S.base_inter_torus j] at hmem_inter
    rcases hmem_inter with ⟨_, ⟨p, hp_seam, rfl⟩, hp_eq⟩
    have hp_att : (p.1 : Euc2) ∈ Metric.sphere (punctureCenter g j) (punctureRadius g) := hp_seam
    -- Rewrite `S.baseMap (handleToEuc4 p)` via `S.seam_glue j`!
    let u_p : Euc2 := (punctureRadius g)⁻¹ • ((p.1 : Euc2) - punctureCenter g j)
    have hup_norm : ‖u_p‖ = 1 := by
      dsimp [u_p]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
      have hdist : ‖(p.1 : Euc2) - punctureCenter g j‖ = punctureRadius g := by
        simpa [dist_eq_norm] using mem_sphere.mp hp_att
      rw [hdist, inv_mul_cancel₀ hr.ne']
    let p_att : attachingRegion := ⟨(⟨u_p, mem_closedBall_zero_iff.mpr hup_norm.le⟩, p.2),
      mem_sphere_zero_iff_norm.mpr hup_norm⟩
    have hp_eq_seam : punctureSeamMap g hg j p_att = p := by
      apply Prod.ext <;> apply Subtype.ext
      · change punctureCenter g j + punctureRadius g • u_p = (p.1 : Euc2)
        dsimp [u_p]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
      · rfl
    have htor_eq : S.torusMap j (toChord z₁) =
        S.torusMap j (torusThickMap (S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).1.1.1
          (S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).1.2.1 p.2.1) := by
      have hp_base : S.baseMap (handleToEuc4 p) = S.torusMap j (toChord z₁) := hp_eq.trans hEq.symm
      rw [← hp_base, ← hp_eq_seam]; exact S.seam_glue j p_att
    have hmem_bdry : torusThickMap (S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).1.1.1
        (S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).1.2.1 p.2.1 ∈ modelPuncturedTorus4D :=
      ⟨((S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).1, p.2),
       ⟨le_of_eq (S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).2.symm, mem_univ _⟩, rfl⟩
    have htc_eq := S.injOn_torus j (htoChord_mem_tor z₁ h1lo h1hi.le hv1) hmem_bdry htor_eq
    rw [htoChord_eq z₁ h1lo] at htc_eq
    have hpair_eq : torusBridgeSigned_A9 oriPos (diskInTorus (sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z₁).1))) =
        (S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).1 := by
      have h1 := torusThickMap_injOn (a₁ := (torusBridgeSigned_A9 oriPos (diskInTorus (sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z₁).1))),
          ⟨(euc4ToEuc2Prod z₁).2, mem_closedBall_zero_iff.mpr hv1⟩))
        (a₂ := ((S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).1, p.2)) htc_eq
      exact congrArg Prod.fst h1
    -- Contradiction: `‖sphereInversion (oaiEuc2Iso z₁.1)‖ > 1`, so its squared distance to `(e₀, e₀)` is `> 1/16`!
    have hinv_gt : 1 < ‖sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z₁).1)‖ := by
      rw [norm_inversion, LinearIsometryEquiv.norm_map, one_lt_inv₀ (by linarith)]; exact h1hi
    have hinv_le : ‖sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z₁).1)‖ ≤ 2 := by
      rw [norm_inversion, LinearIsometryEquiv.norm_map, inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hbr := torusBridgeSigned_A9_diskInTorus oriPos hinv_le
    have hbdry_val : ‖(torusBridgeSigned_A9 oriPos (diskInTorus (sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z₁).1)))).1.1 - torusBaseE0‖ ^ 2 +
        ‖(torusBridgeSigned_A9 oriPos (diskInTorus (sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z₁).1)))).2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := by
      rw [hpair_eq]; exact (S.seamParam j ⟨u_p, mem_sphere_zero_iff_norm.mpr hup_norm⟩).2
    rw [hbr] at hbdry_val
    let x' := if oriPos then sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z₁).1)
      else star (sphereInversion (oaiEuc2Iso (euc4ToEuc2Prod z₁).1))
    let q' := (1 / 4 : ℝ) • euc2ToComplex_A9.symm x'
    have hq'_gt : 1 / 4 < ‖q'‖ := by
      dsimp [q', x']
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), LinearIsometryEquiv.norm_map]
      cases oriPos <;> simp <;> linarith
    have hq'_le : ‖q'‖ ≤ 1 / 2 := by
      dsimp [q', x']
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), LinearIsometryEquiv.norm_map]
      cases oriPos <;> simp <;> linarith
    have hi (i : Fin 2) : |q' i| ≤ 2 := by
      have h1 := PiLp.norm_apply_le q' i; rw [Real.norm_eq_abs] at h1; linarith
    change ‖chordS1 (q' 0) - torusBaseE0‖ ^ 2 + ‖chordS1 (q' 1) - torusBaseE0‖ ^ 2 = 1 / 16 at hbdry_val
    rw [norm_sq_chordS1_sub_e0 (hi 0), norm_sq_chordS1_sub_e0 (hi 1)] at hbdry_val
    have hsq := euc2_norm_sq_expand q'
    nlinarith [norm_nonneg q']
  obtain ⟨δ, ε_hi, W_j, F_j, _, hδ0, hδ8, hδlo, hε0, hεhi,
    hWj_o, hK_Wj, hFj_cd, hFj_bij, hFj_inj, _, _, _, _, hEq_in, hEq_out, hCore_in, hOut_in⟩ :=
    exists_glued_4d_annulus_seam_A9 (r_lo := 1 / 2) (r_hi := 15 / 8)
      (by norm_num) (by norm_num) (by norm_num)
      hU_in_open hU_out_open hSub_in hSub_out hFin_cd hFin_bij hFin_inj
      hFout_cd hFout_bij hFout_inj hSeam hDisj
  refine ⟨oriPos, H_pos, δ, ε_hi, W_j, F_j, hH_cd, hH_pos, hH_per,
    hδ0, hδ8, hδlo, hε0, hεhi, hWj_o, hK_Wj, hFj_cd, hFj_bij, hFj_inj, ?_, ?_, ?_, ?_⟩
  · intro z hzW hzlo hzle
    rw [hEq_in z hzW hzle]; dsimp [F_in]; rw [htoChord_eq z hzlo]
  · intro z hzW hzge
    rw [hEq_out z hzW hzge]; dsimp [F_out, Ψ_out]; rw [hQ_eq]
  · intro z h1 h2 h3
    obtain ⟨w, ⟨hw1, hw2, hw3⟩, hwEq⟩ := hCore_in z h1 h2 h3
    exact ⟨w, hw1, hw2, hw3, by rw [← hwEq]; dsimp [F_in]; rw [htoChord_eq w hw1]⟩
  · intro z h1 h2 h3
    obtain ⟨w, ⟨hw1, hw2, hw3⟩, hwEq⟩ := hOut_in z h1 h2 h3
    refine ⟨w, hw1, hw2, hw3, ?_, ?_⟩
    · rw [← hQ_eq]; exact hΨ_out_mem_base w hw1 hw2 hw3
    · rw [← hwEq]; dsimp [F_out, Ψ_out]; rw [hQ_eq]

end Poincare4DModern.Core
