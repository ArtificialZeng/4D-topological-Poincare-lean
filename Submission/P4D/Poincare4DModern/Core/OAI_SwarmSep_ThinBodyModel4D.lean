import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18CapToParentCore4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18Height2TransverseCopies4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18AsymContract4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Body-Thinning Model for Height-2 Smooth Gropes (`OAI_SwarmSep_ThinBodyModel4D`)

Implements radial normal-fiber thinning of `SmoothModelSurfaceStage4D` and
`SmoothModelHeight2Grope4D`, shrinking the torus normal disk radius from `1` to
`ρ ∈ (0, 1/2]` while keeping the outer attaching boundary `b` (and any compact
subset `K_keep ⊆ ClosedD2` avoiding the base punctures) identically fixed.

This exposes a clean normal shell `{ρ < ‖v‖ ≤ 1}` strictly inside the original
thickened body and 100% disjoint from the thinned body, containing:
1. the original top-cap attaching boundaries and native radial exits, and
2. the original linking-annulus meridional boundaries `linkAnnMeridBdry`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Topology Manifold ContDiff BigOperators

/-! ## Part 1 — Radial Normal-Fiber Rescaling on `torusThickOpenDom` -/

section TorusNormalScale

/-- Radial normal-fiber scaling on `torusThickOpenDom`:
`torusThickMap θ φ v ↦ torusThickMap θ φ (ρ • v)`. -/
def torusNormalScale (ρ : ℝ) (z : Euc4) : Euc4 :=
  torusThickMap (torusThickInvTheta z) (torusThickInvPhi z) (ρ • torusThickInvV z)

lemma torusNormalScale_torusThickMap {ρ : ℝ} {θ φ v : Euc2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ ≤ 1) :
    torusNormalScale ρ (torusThickMap θ φ v) = torusThickMap θ φ (ρ • v) := by
  have hinv := torusThickInv_leftInverse hθ hφ hv
  simp [torusNormalScale, hinv.1, hinv.2.1, hinv.2.2]

private lemma isCompact_modelPuncturedTorus4D_tb : IsCompact modelPuncturedTorus4D := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hcl : IsClosed torusPunctured2D :=
    isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
        (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
  have hcont : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 =>
      torusThickMap p.1.1.1 p.1.2.1 p.2.1) := by
    unfold torusThickMap
    have hθ : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.1.1 : Euc2)) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
    have hφ : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.1.2 : Euc2)) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    have hv0 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.2 : Euc2) 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    have hv1 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.2 : Euc2) 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
    exact contDiff_euc2ProdToEuc4.continuous.comp
      (((continuous_const.add (continuous_const.mul hv0)).smul hθ).prodMk
        ((continuous_const.add (continuous_const.mul hv1)).smul hφ))
  exact (hcl.isCompact.prod isCompact_univ).image hcont

private lemma torusThickInv_norm_coords {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    ‖torusThickInvTheta z‖ = 1 ∧ ‖torusThickInvPhi z‖ = 1 ∧
    |torusThickInvV z 0| < 2 ∧ |torusThickInvV z 1| < 2 := by
  have hn1 : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  have hn2 : 0 < ‖(euc4ToEuc2Prod z).2‖ := by linarith [hz.2.2.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold torusThickInvTheta
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn1, inv_mul_cancel₀ hn1.ne']
  · unfold torusThickInvPhi
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hn2, inv_mul_cancel₀ hn2.ne']
  · have hv0 : torusThickInvV z 0 = 4 * (‖(euc4ToEuc2Prod z).1‖ - 1) := by simp [torusThickInvV]
    rw [hv0]; exact abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2.1]⟩
  · have hv1 : torusThickInvV z 1 = 4 * (‖(euc4ToEuc2Prod z).2‖ - 1) := by simp [torusThickInvV]
    rw [hv1]; exact abs_lt.mpr ⟨by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩

private lemma torusThickMap_wide_inv {θ φ v : Euc2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv0 : |v 0| < 2) (hv1 : |v 1| < 2) :
    torusThickMap θ φ v ∈ torusThickOpenDom ∧
    torusThickInvTheta (torusThickMap θ φ v) = θ ∧
    torusThickInvPhi (torusThickMap θ φ v) = φ ∧
    torusThickInvV (torusThickMap θ φ v) = v := by
  have hc0 : 0 < 1 + (1 / 4 : ℝ) * v 0 := by linarith [(abs_lt.mp hv0).1]
  have hc1 : 0 < 1 + (1 / 4 : ℝ) * v 1 := by linarith [(abs_lt.mp hv1).1]
  have hn1 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ = 1 + (1 / 4 : ℝ) * v 0 := by
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc0, hθ, mul_one]
  have hn2 : ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ = 1 + (1 / 4 : ℝ) * v 1 := by
    simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
      abs_of_pos hc1, hφ, mul_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ ∧
      ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).1‖ < 3 / 2 ∧
      (1 / 2 : ℝ) < ‖(euc4ToEuc2Prod (torusThickMap θ φ v)).2‖ ∧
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
    ext i; fin_cases i <;> simp

lemma torusNormalScale_invCoords {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    torusNormalScale ρ z ∈ torusThickOpenDom ∧
    torusThickInvTheta (torusNormalScale ρ z) = torusThickInvTheta z ∧
    torusThickInvPhi (torusNormalScale ρ z) = torusThickInvPhi z ∧
    torusThickInvV (torusNormalScale ρ z) = ρ • torusThickInvV z := by
  have hc := torusThickInv_norm_coords hz
  have hv0 : |(ρ • torusThickInvV z) 0| < 2 := by
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hρ0]
    nlinarith [hc.2.2.1, abs_nonneg (torusThickInvV z 0)]
  have hv1 : |(ρ • torusThickInvV z) 1| < 2 := by
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hρ0]
    nlinarith [hc.2.2.2, abs_nonneg (torusThickInvV z 1)]
  exact torusThickMap_wide_inv hc.1 hc.2.1 hv0 hv1

lemma torusNormalScale_mem_openDom {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    torusNormalScale ρ z ∈ torusThickOpenDom :=
  (torusNormalScale_invCoords hρ0 hρ1 hz).1

lemma torusNormalScale_leftInv {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    torusNormalScale ρ⁻¹ (torusNormalScale ρ z) = z := by
  have hi := torusNormalScale_invCoords hρ0 hρ1 hz
  change torusThickMap (torusThickInvTheta (torusNormalScale ρ z))
    (torusThickInvPhi (torusNormalScale ρ z))
    (ρ⁻¹ • torusThickInvV (torusNormalScale ρ z)) = z
  rw [hi.2.1, hi.2.2.1, hi.2.2.2, smul_smul, inv_mul_cancel₀ hρ0.ne', one_smul]
  exact torusThickMap_rightInverse hz

lemma contDiffOn_torusNormalScale (ρ : ℝ) :
    ContDiffOn ℝ ∞ (torusNormalScale ρ) torusThickOpenDom := by
  have hinv := contDiffOn_torusThickInv
  have hθ : ContDiffOn ℝ ∞ torusThickInvTheta torusThickOpenDom :=
    contDiff_fst.comp_contDiffOn hinv
  have hφ : ContDiffOn ℝ ∞ torusThickInvPhi torusThickOpenDom :=
    (contDiff_fst.comp contDiff_snd).comp_contDiffOn hinv
  have hv : ContDiffOn ℝ ∞ torusThickInvV torusThickOpenDom :=
    (contDiff_snd.comp contDiff_snd).comp_contDiffOn hinv
  have hv0 : ContDiffOn ℝ ∞ (fun z => (ρ • torusThickInvV z) 0) torusThickOpenDom :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn (hv.const_smul ρ)
  have hv1 : ContDiffOn ℝ ∞ (fun z => (ρ • torusThickInvV z) 1) torusThickOpenDom :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn (hv.const_smul ρ)
  have hc0 : ContDiffOn ℝ ∞ (fun z => (1 + (1 / 4 : ℝ) * (ρ • torusThickInvV z) 0) • torusThickInvTheta z)
      torusThickOpenDom :=
    (contDiffOn_const.add (contDiffOn_const.mul hv0)).smul hθ
  have hc1 : ContDiffOn ℝ ∞ (fun z => (1 + (1 / 4 : ℝ) * (ρ • torusThickInvV z) 1) • torusThickInvPhi z)
      torusThickOpenDom :=
    (contDiffOn_const.add (contDiffOn_const.mul hv1)).smul hφ
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn (hc0.prodMk hc1)

lemma torusNormalScale_bijective_fderiv {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {z : Euc4} (hz : z ∈ torusThickOpenDom) :
    Function.Bijective (fderiv ℝ (torusNormalScale ρ) z) := by
  have hz' : torusNormalScale ρ z ∈ torusThickOpenDom := torusNormalScale_mem_openDom hρ0 hρ1 hz
  have h1 : DifferentiableAt ℝ (torusNormalScale ρ) z :=
    ((contDiffOn_torusNormalScale ρ).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (torusNormalScale ρ⁻¹) (torusNormalScale ρ z) :=
    ((contDiffOn_torusNormalScale ρ⁻¹).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hz')).differentiableAt (by simp)
  have hcomp : fderiv ℝ (torusNormalScale ρ⁻¹) (torusNormalScale ρ z) ∘L fderiv ℝ (torusNormalScale ρ) z =
      ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z h2 h1]
    have hev : (torusNormalScale ρ⁻¹ ∘ torusNormalScale ρ) =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem (isOpen_torusThickOpenDom.mem_nhds hz) fun w hw =>
        torusNormalScale_leftInv hρ0 hρ1 hw
    rw [hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (torusNormalScale ρ) z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [← ha, hab, hb]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma torusNormalScale_injOn {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    Set.InjOn (torusNormalScale ρ) torusThickOpenDom := by
  intro x hx y hy hEq
  have := congrArg (torusNormalScale ρ⁻¹) hEq
  rwa [torusNormalScale_leftInv hρ0 hρ1 hx, torusNormalScale_leftInv hρ0 hρ1 hy] at this

lemma torusNormalScale_mem_torus {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {z : Euc4} (hz : z ∈ modelPuncturedTorus4D) :
    torusNormalScale ρ z ∈ modelPuncturedTorus4D := by
  rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpunc, _⟩, rfl⟩
  rw [torusNormalScale_torusThickMap (mem_sphere_zero_iff_norm.mp θ.2)
    (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)]
  refine ⟨((θ, φ), ⟨ρ • v.1, ?_⟩), ⟨hpunc, mem_univ _⟩, rfl⟩
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
  nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1]

lemma torusNormalScale_mem_torusInt {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {z : Euc4} (hz : z ∈ modelPuncturedTorus4DInt) :
    torusNormalScale ρ z ∈ modelPuncturedTorus4DInt := by
  rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpunc, hv⟩, rfl⟩
  have hv_lt : ‖v.1‖ < 1 := mem_ball_zero_iff.mp hv
  rw [torusNormalScale_torusThickMap (mem_sphere_zero_iff_norm.mp θ.2)
    (mem_sphere_zero_iff_norm.mp φ.2) hv_lt.le]
  have hρv : ‖ρ • v.1‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
    nlinarith [norm_nonneg v.1]
  exact ⟨((θ, φ), ⟨ρ • v.1, mem_closedBall_zero_iff.mpr hρv.le⟩),
    ⟨hpunc, mem_ball_zero_iff.mpr hρv⟩, rfl⟩

lemma torusNormalScale_core_image {ρ : ℝ} :
    torusNormalScale ρ '' modelPuncturedTorusCore = modelPuncturedTorusCore := by
  ext y
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    rw [torusNormalScale_torusThickMap (mem_sphere_zero_iff_norm.mp q.1.2)
      (mem_sphere_zero_iff_norm.mp q.2.2) (by simp), smul_zero]
    exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨torusThickMap q.1.1 q.2.1 0, ⟨q, hq, rfl⟩, ?_⟩
    rw [torusNormalScale_torusThickMap (mem_sphere_zero_iff_norm.mp q.1.2)
      (mem_sphere_zero_iff_norm.mp q.2.2) (by simp), smul_zero]

lemma torusNormalScale_normV_le {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {w : Euc4} (hw : w ∈ torusNormalScale ρ '' modelPuncturedTorus4D) :
    ‖torusThickInvV w‖ ≤ ρ := by
  rcases hw with ⟨z, hz, rfl⟩
  rcases hz with ⟨⟨⟨θ, φ⟩, v⟩, _, rfl⟩
  rw [torusNormalScale_torusThickMap (mem_sphere_zero_iff_norm.mp θ.2)
    (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)]
  have hρv : ‖ρ • v.1‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
    nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1]
  rw [(torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
    (mem_sphere_zero_iff_norm.mp φ.2) hρv).2.2, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
  nlinarith [mem_closedBall_zero_iff.mp v.2]

/-- Any point with normal radius `ρ < ‖v‖ ≤ 1` lies strictly outside
`torusNormalScale ρ '' modelPuncturedTorus4D`. -/
lemma torusNormalScale_exposedShell_notMem {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {θ φ v : Euc2} (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv_gt : ρ < ‖v‖) (hv_le : ‖v‖ ≤ 1) :
    torusThickMap θ φ v ∉ torusNormalScale ρ '' modelPuncturedTorus4D := by
  intro hmem
  have hle := torusNormalScale_normV_le hρ0 hρ1 hmem
  rw [(torusThickInv_leftInverse hθ hφ hv_le).2.2] at hle
  linarith

/-- Every point of `modelLinkingAnnulus4D α ρ'` on `{1/2 ≤ ‖u‖ ≤ 3/2, ‖v‖ ≤ 1}` has
torus normal radius `≥ 5/8`, hence avoids `torusNormalScale ρ '' modelPuncturedTorus4D`
for every `ρ ≤ 1/2`. -/
lemma modelLinkingAnnulus4D_normV_ge {α ρ' : ℝ}
    (hρ'0 : 0 < ρ') (hρ'32 : ρ' ≤ 1 / 32) {z : Euc4}
    (hu1 : 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖) (hu2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2)
    (hv : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    (5 / 8 : ℝ) ≤ ‖torusThickInvV (modelLinkingAnnulus4D α ρ' z)‖ := by
  let u := (euc4ToEuc2Prod z).1
  let v := (euc4ToEuc2Prod z).2
  have hru_pos : 0 < ‖u‖ := by linarith
  let s : ℝ := 2 * (‖u‖ - 1)
  have hs1 : -1 ≤ s := by dsimp [s]; linarith
  have hs2 : s ≤ 1 := by dsimp [s]; linarith
  have hv1 : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans hv
  have hs_sq : 0 ≤ 1 - s ^ 2 ∧ 1 - s ^ 2 ≤ 1 := ⟨by nlinarith, by nlinarith [sq_nonneg s]⟩
  have hrv : |ρ' * v 1| ≤ 1 / 32 := by
    rw [abs_mul, abs_of_pos hρ'0]; nlinarith [abs_nonneg (v 1)]
  have hfac : 1 / 2 ≤ 1 + (1 / 2 : ℝ) * ρ' * v 1 ∧ 1 + (1 / 2 : ℝ) * ρ' * v 1 ≤ 3 / 2 := by
    rcases abs_le.mp hrv with ⟨hlo, hhi⟩; constructor <;> linarith
  let rad : ℝ := 1 - (1 / 4 : ℝ) * (1 - s ^ 2) * (1 + (1 / 2 : ℝ) * ρ' * v 1)
  have hrad_lo : 5 / 8 ≤ rad := by dsimp [rad]; nlinarith [hs_sq.1, hs_sq.2, hfac.1, hfac.2]
  have hrad_hi : rad ≤ 1 := by dsimp [rad]; nlinarith [hs_sq.1, hs_sq.2, hfac.1, hfac.2]
  have hθ : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hru_pos, inv_mul_cancel₀ hru_pos.ne']
  have hφ : ‖rotAngle2D ((1 / 8 : ℝ) * s * (Real.sin α + ρ' * v 1)) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hvn : ‖rad • rotAngle2D (Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ' * v 0) torusBaseE0‖ = rad := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), norm_rotAngle2D, norm_torusBaseE0, mul_one]
  have hinv := torusThickInv_leftInverse hθ hφ (by rw [hvn]; exact hrad_hi)
  change (5 / 8 : ℝ) ≤ ‖torusThickInvV (torusThickMap _ _ _)‖
  rw [hinv.2.2, hvn]
  exact hrad_lo

end TorusNormalScale

/-! ## Part 2 — Smooth Base Normal-Fiber Thinning & `SmoothModelSurfaceStage4D.thinNormal` -/

section StageThinNormal

/-- Smooth base-fiber rescaling `(u, v) ↦ (u, lam u • v)` on `Euc4`. -/
def baseNormalScale4D (lam : Euc2 → ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, lam (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)

lemma contDiff_baseNormalScale4D {lam : Euc2 → ℝ} (hlam : ContDiff ℝ ∞ lam) :
    ContDiff ℝ ∞ (baseNormalScale4D lam) :=
  euc2ProdToEuc4CLM.contDiff.comp
    (euc4FstCLM.contDiff.prodMk ((hlam.comp euc4FstCLM.contDiff).smul euc4SndCLM.contDiff))

lemma baseNormalScale4D_leftInv {lam : Euc2 → ℝ} (hpos : ∀ u, 0 < lam u) (z : Euc4) :
    baseNormalScale4D (fun u => (lam u)⁻¹) (baseNormalScale4D lam z) = z := by
  unfold baseNormalScale4D
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ (hpos _).ne', one_smul]
  exact euc2ProdToEuc4_euc4ToEuc2Prod z

lemma baseNormalScale4D_injective {lam : Euc2 → ℝ} (hpos : ∀ u, 0 < lam u) :
    Function.Injective (baseNormalScale4D lam) :=
  (show LeftInverse (baseNormalScale4D (fun u => (lam u)⁻¹)) (baseNormalScale4D lam) from
    baseNormalScale4D_leftInv hpos).injective

lemma baseNormalScale4D_bijective_fderiv {lam : Euc2 → ℝ} (hlam : ContDiff ℝ ∞ lam)
    (hpos : ∀ u, 0 < lam u) (z : Euc4) :
    Function.Bijective (fderiv ℝ (baseNormalScale4D lam) z) := by
  have hinv_cd : ContDiff ℝ ∞ (fun u => (lam u)⁻¹) := hlam.inv fun u => (hpos u).ne'
  have h1 := (contDiff_baseNormalScale4D hlam).differentiable (by simp) z
  have h2 := (contDiff_baseNormalScale4D hinv_cd).differentiable (by simp) (baseNormalScale4D lam z)
  have hcomp : fderiv ℝ (baseNormalScale4D (fun u => (lam u)⁻¹)) (baseNormalScale4D lam z) ∘L
      fderiv ℝ (baseNormalScale4D lam) z = ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z h2 h1,
      show baseNormalScale4D (fun u => (lam u)⁻¹) ∘ baseNormalScale4D lam = id from
        funext (baseNormalScale4D_leftInv hpos), fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (baseNormalScale4D lam) z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [← ha, hab, hb]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

private lemma contDiff_finset_prod_tb {ι : Type} (s : Finset ι) (f : ι → Euc2 → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun u => ∏ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const (c := (1 : ℝ)))
  | @insert a s ha ih =>
    have hEq : (fun u => ∏ i ∈ insert a s, f i u) = fun u => f a u * ∏ i ∈ s, f i u :=
      funext fun u => Finset.prod_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma finset_prod_Icc_unit_tb {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact ⟨mul_nonneg h1.1 h2.1, by nlinarith⟩

/-- Construct a smooth scalar `lam : Euc2 → ℝ` with `ρ ≤ lam u ≤ 1` everywhere,
`lam u = 1` on `K_keep ∪ BoundaryS1`, and `lam u = ρ` on every puncture circle
`‖u - punctureCenter g j‖ = punctureRadius g`, for any compact `K_keep ⊆ ClosedD2`
avoiding all closed puncture balls. -/
theorem exists_punctureThinScalar {g : ℕ} (hg : 1 ≤ g) {ρ : ℝ} (_hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (K_keep : Set Euc2) (hKcpt : IsCompact K_keep)
    (hKavoid : ∀ j : Fin g, ∀ u ∈ K_keep, punctureRadius g < ‖u - punctureCenter g j‖) :
    ∃ lam : Euc2 → ℝ,
      ContDiff ℝ ∞ lam ∧
      (∀ u, ρ ≤ lam u ∧ lam u ≤ 1) ∧
      (∀ u ∈ K_keep ∪ BoundaryS1, lam u = 1) ∧
      (∀ j : Fin g, ∀ u : Euc2, ‖u - punctureCenter g j‖ = punctureRadius g → lam u = ρ) := by
  classical
  let K' : Set Euc2 := K_keep ∪ BoundaryS1
  have hK'cpt : IsCompact K' := hKcpt.union (isCompact_sphere (0 : Euc2) 1)
  have hK'ne : K'.Nonempty := ⟨torusBaseE0, Or.inr (mem_sphere_zero_iff_norm.mpr norm_torusBaseE0)⟩
  have hK'avoid : ∀ j : Fin g, ∀ u ∈ K', punctureRadius g < ‖u - punctureCenter g j‖ := by
    intro j u hu
    rcases hu with h | h
    · exact hKavoid j u h
    · by_contra hle
      have h1 := punctureBall_norm_lt_quarter hg j (not_lt.mp hle)
      have h2 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp h
      linarith
  have hgap : ∀ j : Fin g, ∃ δ > 0, ∀ u ∈ K', punctureRadius g + δ ≤ ‖u - punctureCenter g j‖ := by
    intro j
    obtain ⟨u₀, hu₀, hmin⟩ := hK'cpt.exists_isMinOn hK'ne
      ((continuous_id.sub continuous_const).norm).continuousOn
    refine ⟨(‖u₀ - punctureCenter g j‖ - punctureRadius g) / 2,
      by linarith [hK'avoid j u₀ hu₀], fun u hu => ?_⟩
    have hle : ‖u₀ - punctureCenter g j‖ ≤ ‖u - punctureCenter g j‖ := hmin hu
    linarith [hK'avoid j u₀ hu₀]
  choose δ hδpos hδle using hgap
  let r0 : ℝ := punctureRadius g
  have hr0 : 0 < r0 := punctureRadius_pos hg
  let χj : Fin g → Euc2 → ℝ := fun j u =>
    Real.smoothTransition ((‖u - punctureCenter g j‖ ^ 2 - r0 ^ 2) / ((r0 + δ j) ^ 2 - r0 ^ 2))
  have hdenom_pos (j : Fin g) : 0 < (r0 + δ j) ^ 2 - r0 ^ 2 := by
    nlinarith [hr0, hδpos j]
  have hχj_cd (j : Fin g) : ContDiff ℝ ∞ (χj j) := by
    have hsq : ContDiff ℝ ∞ (fun u : Euc2 => ‖u - punctureCenter g j‖ ^ 2) := by
      have hEq : (fun u : Euc2 => ‖u - punctureCenter g j‖ ^ 2) =
          fun u => (u 0 - punctureCenter g j 0) ^ 2 + (u 1 - punctureCenter g j 1) ^ 2 := by
        funext u
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hEq]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).pow 2)
    exact Real.smoothTransition.contDiff.comp ((hsq.sub contDiff_const).div_const _)
  let χ : Euc2 → ℝ := fun u => ∏ j : Fin g, χj j u
  have hχ_cd : ContDiff ℝ ∞ χ := contDiff_finset_prod_tb Finset.univ χj fun j _ => hχj_cd j
  have hχ_bounds (u : Euc2) : 0 ≤ χ u ∧ χ u ≤ 1 :=
    finset_prod_Icc_unit_tb Finset.univ (fun j => χj j u) fun j _ =>
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let lam : Euc2 → ℝ := fun u => ρ + (1 - ρ) * χ u
  refine ⟨lam, contDiff_const.add (contDiff_const.mul hχ_cd), ?_, ?_, ?_⟩
  · intro u
    have hb := hχ_bounds u
    exact ⟨by dsimp [lam]; nlinarith, by dsimp [lam]; nlinarith⟩
  · intro u hu
    have hprod : χ u = 1 := by
      apply Finset.prod_eq_one
      intro j _
      have hge := hδle j u hu
      have hsq : (r0 + δ j) ^ 2 ≤ ‖u - punctureCenter g j‖ ^ 2 := by
        nlinarith [hr0, hδpos j, norm_nonneg (u - punctureCenter g j)]
      have h1 : 1 ≤ (‖u - punctureCenter g j‖ ^ 2 - r0 ^ 2) / ((r0 + δ j) ^ 2 - r0 ^ 2) :=
        (one_le_div (hdenom_pos j)).mpr (by linarith)
      exact Real.smoothTransition.one_of_one_le h1
    dsimp [lam]; rw [hprod]; ring
  · intro j u hu
    have h0 : χj j u = 0 := by
      have hval : (‖u - punctureCenter g j‖ ^ 2 - r0 ^ 2) / ((r0 + δ j) ^ 2 - r0 ^ 2) = 0 := by
        rw [hu]; simp [r0]
      dsimp [χj]; rw [hval]
      exact Real.smoothTransition.zero_of_nonpos le_rfl
    have hprod : χ u = 0 := Finset.prod_eq_zero (Finset.mem_univ j) h0
    dsimp [lam]; rw [hprod]; ring

private def scaleStandardHandle {lam : Euc2 → ℝ} (hlo : ∀ u, 0 ≤ lam u) (hhi : ∀ u, lam u ≤ 1)
    (p : StandardHandle) : StandardHandle :=
  (p.1, ⟨lam p.1.1 • p.2.1, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hlo p.1.1)]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2, hhi p.1.1, norm_nonneg p.2.1]⟩)

private lemma handleToEuc4_scaleStandardHandle {lam : Euc2 → ℝ}
    (hlo : ∀ u, 0 ≤ lam u) (hhi : ∀ u, lam u ≤ 1) (p : StandardHandle) :
    handleToEuc4 (scaleStandardHandle hlo hhi p) = baseNormalScale4D lam (handleToEuc4 p) := by
  simp [handleToEuc4, scaleStandardHandle, baseNormalScale4D, euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma isOpen_image_of_immersion_tb
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {U : Set Euc4} {F : Euc4 → M} (hU : IsOpen U)
    (hFcd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U)
    (hFbij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    {A : Set Euc4} (hA : IsOpen A) (hAU : A ⊆ U) : IsOpen (F '' A) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hzA, rfl⟩
  let e := chartAt Euc4 (F z)
  have hFz_src : F z ∈ e.source := mem_chart_source Euc4 _
  have hV0_open : IsOpen (A ∩ F ⁻¹' e.source) :=
    (hFcd.continuousOn.mono hAU).isOpen_inter_preimage hA e.open_source
  have hz_V0 : z ∈ A ∩ F ⁻¹' e.source := ⟨hzA, hFz_src⟩
  have hcd_at : ContDiffAt ℝ ∞ (e ∘ F) z := by
    have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (F z) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hFz_src
    exact contMDiffAt_iff_contDiffAt.mp (hc.comp z (hFcd.contMDiffAt (hU.mem_nhds (hAU hzA))))
  let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ F) z)
    (LinearMap.ker_eq_bot.mpr (hFbij z (hAU hzA)).1) (LinearMap.range_eq_top.mpr (hFbij z (hAU hzA)).2)
  have hstrict : HasStrictFDerivAt (e ∘ F) (L : Euc4 →L[ℝ] Euc4) z := hcd_at.hasStrictFDerivAt_fderiv (by simp)
  let ph := hstrict.toOpenPartialHomeomorph (e ∘ F)
  have hmem_src : z ∈ ph.source ∩ (A ∩ F ⁻¹' e.source) := ⟨hstrict.mem_toOpenPartialHomeomorph_source, hz_V0⟩
  have hopen_img : IsOpen (ph '' (ph.source ∩ (A ∩ F ⁻¹' e.source))) :=
    ph.isOpen_image_of_subset_source (ph.open_source.inter hV0_open) inter_subset_left
  have hmem_img : e (F z) ∈ ph '' (ph.source ∩ (A ∩ F ⁻¹' e.source)) := ⟨z, hmem_src, rfl⟩
  have hpre_open : IsOpen (e.source ∩ e ⁻¹' (ph '' (ph.source ∩ (A ∩ F ⁻¹' e.source)))) :=
    e.continuousOn.isOpen_inter_preimage e.open_source hopen_img
  refine Filter.mem_of_superset (hpre_open.mem_nhds ⟨hFz_src, hmem_img⟩) ?_
  rintro y ⟨hy_src, ⟨w, ⟨_, hwA, hw_src⟩, hEq⟩⟩
  exact ⟨w, hwA, e.injOn hw_src hy_src hEq⟩

private lemma torusBasisAMap_mem_torus_tb (p : attachingRegion) :
    torusBasisAMap p ∈ modelPuncturedTorus4D := by
  have hφ1 : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv1 : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusBaseE0]
  have hcos : (1 / 2 : ℝ) ≤ Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) := by
    have hw0 : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 0| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num)]
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      linarith
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc2) 0)
    rw [← sq_abs] at h1; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
  have hdist : (1 / 16 : ℝ) ≤ ‖p.1.1.1 - torusBaseE0‖ ^ 2 +
      ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 := by
    have hc0 : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0) 0 ≤ -(3 / 2) := by
      simp [rotAngle2D_torusAntiE0, torusBaseE0]; linarith
    have hn := PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0) (0 : Fin 2)
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)] at hn
    nlinarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖,
      norm_nonneg (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0)]
  exact ⟨((⟨p.1.1.1, p.2⟩, ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0,
    mem_sphere_zero_iff_norm.mpr hφ1⟩),
    ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0, mem_closedBall_zero_iff.mpr hv1.le⟩),
    ⟨hdist, mem_univ _⟩, rfl⟩

private lemma torusBasisBMap_mem_torus_tb (p : attachingRegion) :
    torusBasisBMap p ∈ modelPuncturedTorus4D := by
  have hθ1 : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hv1 : ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hcos : (1 / 2 : ℝ) ≤ Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) := by
    have hw0 : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 0| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num)]
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      linarith
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc2) 0)
    rw [← sq_abs] at h1; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0)]
  have hdist : (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0‖ ^ 2 +
      ‖p.1.1.1 - torusBaseE0‖ ^ 2 := by
    have hc0 : (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0) 0 ≤ -(3 / 2) := by
      simp [rotAngle2D_torusAntiE0, torusBaseE0]; linarith
    have hn := PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0) (0 : Fin 2)
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)] at hn
    nlinarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖,
      norm_nonneg (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0 - torusBaseE0)]
  exact ⟨((⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0,
    mem_sphere_zero_iff_norm.mpr hθ1⟩, ⟨p.1.1.1, p.2⟩),
    ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusAntiE0, mem_closedBall_zero_iff.mpr hv1.le⟩),
    ⟨hdist, mem_univ _⟩, rfl⟩

private lemma continuous_torusBasisAMap_tb : Continuous torusBasisAMap := by
  unfold torusBasisAMap torusThickMap
  have hu : Continuous (fun p : attachingRegion => (p.1.1 : Euc2)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hw0 : Continuous (fun p : attachingRegion => (1 / 8 : ℝ) * (p.1.2 : Euc2) 0) :=
    continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
  have hw1 : Continuous (fun p : attachingRegion => (1 / 8 : ℝ) * (p.1.2 : Euc2) 1) :=
    continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
  have hφ : Continuous (fun p : attachingRegion => rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0) := by
    simp only [rotAngle2D_torusAntiE0]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => by
      fin_cases i
      · exact (Real.continuous_cos.comp hw0).neg
      · exact (Real.continuous_sin.comp hw0).neg)
  have hv : Continuous (fun p : attachingRegion => rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0) := by
    simp only [rotAngle2D_torusBaseE0]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => by
      fin_cases i
      · exact Real.continuous_cos.comp hw1
      · exact Real.continuous_sin.comp hw1)
  exact contDiff_euc2ProdToEuc4.continuous.comp
    (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hv))).smul hu).prodMk
     ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hv))).smul hφ))

private lemma continuous_torusBasisBMap_tb : Continuous torusBasisBMap := by
  unfold torusBasisBMap torusThickMap
  have hu : Continuous (fun p : attachingRegion => (p.1.1 : Euc2)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hw0 : Continuous (fun p : attachingRegion => (1 / 8 : ℝ) * (p.1.2 : Euc2) 0) :=
    continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
  have hw1 : Continuous (fun p : attachingRegion => (1 / 8 : ℝ) * (p.1.2 : Euc2) 1) :=
    continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
  have hθ : Continuous (fun p : attachingRegion => rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0) := by
    simp only [rotAngle2D_torusAntiE0]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => by
      fin_cases i
      · exact (Real.continuous_cos.comp hw0).neg
      · exact (Real.continuous_sin.comp hw0).neg)
  have hv : Continuous (fun p : attachingRegion => rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusAntiE0) := by
    simp only [rotAngle2D_torusAntiE0]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => by
      fin_cases i
      · exact (Real.continuous_cos.comp hw1).neg
      · exact (Real.continuous_sin.comp hw1).neg)
  exact contDiff_euc2ProdToEuc4.continuous.comp
    (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hv))).smul hθ).prodMk
     ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hv))).smul hu))

private lemma isOpen_modelPuncturedTorus4DInt_tb : IsOpen modelPuncturedTorus4DInt := by
  have hEq : modelPuncturedTorus4DInt =
      (torusThickOpenDom ∩ {z : Euc4 | (1 / 16 : ℝ) <
        ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}) ∩
      (torusThickOpenDom ∩ {z : Euc4 | ‖torusThickInvV z‖ < 1}) := by
    ext z; constructor
    · rintro ⟨⟨⟨θ, φ⟩, v⟩, ⟨h1, h2⟩, rfl⟩
      have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
      have hdom := torusThickMap_mem_openDom (mem_sphere_zero_iff_norm.mp θ.2)
        (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
      refine ⟨⟨hdom, ?_⟩, ⟨hdom, ?_⟩⟩
      · change (1 / 16 : ℝ) < ‖torusThickInvTheta (torusThickMap θ.1 φ.1 v.1) - torusBaseE0‖ ^ 2 +
          ‖torusThickInvPhi (torusThickMap θ.1 φ.1 v.1) - torusBaseE0‖ ^ 2
        rw [hinv.1, hinv.2.1]; exact h1
      · change ‖torusThickInvV (torusThickMap θ.1 φ.1 v.1)‖ < 1
        rw [hinv.2.2]; exact mem_ball_zero_iff.mp h2
    · rintro ⟨⟨hz, h1⟩, ⟨_, h2⟩⟩
      have hc := torusThickInv_norm_coords hz
      refine ⟨((⟨torusThickInvTheta z, mem_sphere_zero_iff_norm.mpr hc.1⟩,
        ⟨torusThickInvPhi z, mem_sphere_zero_iff_norm.mpr hc.2.1⟩),
        ⟨torusThickInvV z, mem_closedBall_zero_iff.mpr h2.le⟩),
        ⟨h1, mem_ball_zero_iff.mpr h2⟩, torusThickMap_rightInverse hz⟩
  rw [hEq]
  have hinv_c := contDiffOn_torusThickInv.continuousOn
  have hθ_c : ContinuousOn torusThickInvTheta torusThickOpenDom := continuous_fst.comp_continuousOn hinv_c
  have hφ_c : ContinuousOn torusThickInvPhi torusThickOpenDom :=
    (continuous_fst.comp continuous_snd).comp_continuousOn hinv_c
  have hv_c : ContinuousOn torusThickInvV torusThickOpenDom :=
    (continuous_snd.comp continuous_snd).comp_continuousOn hinv_c
  have hfun1 : ContinuousOn (fun z => ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
      ‖torusThickInvPhi z - torusBaseE0‖ ^ 2) torusThickOpenDom :=
    ((hθ_c.sub continuousOn_const).norm.pow 2).add ((hφ_c.sub continuousOn_const).norm.pow 2)
  exact (hfun1.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Ioi).inter
    (hv_c.norm.isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio)

private lemma torusBasisAMap_invV_tb (p : attachingRegion) :
    torusThickInvV (torusBasisAMap p) = rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0 :=
  (torusThickInv_leftInverse
    (θ := p.1.1.1) (φ := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0)
    (v := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0)
    (mem_sphere_zero_iff_norm.mp p.2)
    (by rw [norm_rotAngle2D, norm_torusAntiE0])
    (by rw [norm_rotAngle2D, norm_torusBaseE0])).2.2

private lemma torusBasisBMap_invV_tb (p : attachingRegion) :
    torusThickInvV (torusBasisBMap p) = rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusAntiE0 :=
  (torusThickInv_leftInverse
    (θ := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 0) torusAntiE0) (φ := p.1.1.1)
    (v := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusAntiE0)
    (by rw [norm_rotAngle2D, norm_torusAntiE0])
    (mem_sphere_zero_iff_norm.mp p.2)
    (by rw [norm_rotAngle2D, norm_torusAntiE0])).2.2

private lemma torusBasisAB_disjoint_tb :
    Disjoint (range torusBasisAMap) (range torusBasisBMap) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hEq⟩
  have hvEq : rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0 =
      rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc2) 1) torusAntiE0 := by
    rw [← torusBasisAMap_invV_tb p, ← torusBasisBMap_invV_tb q, hEq]
  have hc0 := congrArg (fun v : Euc2 => v 0) hvEq
  simp only [rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0, Matrix.cons_val_zero] at hc0
  have hcp : (1 / 2 : ℝ) ≤ Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) := by
    have hw : |(1 / 8 : ℝ) * (p.1.2 : Euc2) 1| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num)]
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      linarith
    have hcos := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (p.1.2 : Euc2) 1)
    rw [← sq_abs] at hcos; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1)]
  have hcq : (1 / 2 : ℝ) ≤ Real.cos ((1 / 8 : ℝ) * (q.1.2 : Euc2) 1) := by
    have hw : |(1 / 8 : ℝ) * (q.1.2 : Euc2) 1| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num)]
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
      linarith
    have hcos := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (q.1.2 : Euc2) 1)
    rw [← sq_abs] at hcos; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (q.1.2 : Euc2) 1)]
  linarith

set_option maxHeartbeats 800000 in
/-- **Radial normal-fiber thinning of a `SmoothModelSurfaceStage4D b`**:
shrinks torus normal fibers by `ρ ∈ (0, 1]` and scales base normal fibers by `lam u ∈ [ρ, 1]`
(with `lam = 1` on `BoundaryS1` and `lam = ρ` on every puncture seam). Preserves the exact
attaching boundary `b`, `coreSurface`, smoothness, and exposes `{ρ < ‖v‖ ≤ 1}` on every torus! -/
def SmoothModelSurfaceStage4D.thinNormal
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (lam : Euc2 → ℝ) (hlam_cd : ContDiff ℝ ∞ lam)
    (hlam_lo : ∀ u, ρ ≤ lam u) (hlam_hi : ∀ u, lam u ≤ 1)
    (hlam_bdy : ∀ u ∈ BoundaryS1, lam u = 1)
    (hlam_seam : ∀ j : Fin S.toThickened.genus, ∀ u : Euc2,
      ‖u - punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus → lam u = ρ) :
    SmoothModelSurfaceStage4D b := by
  classical
  let g := S.toThickened.genus
  let hg := S.genus_pos
  have hlam_pos : ∀ u, 0 < lam u := fun u => lt_of_lt_of_le hρ0 (hlam_lo u)
  have hlam_nn : ∀ u, 0 ≤ lam u := fun u => (hlam_pos u).le
  let baseMap' : Euc4 → M := S.baseMap ∘ baseNormalScale4D lam
  let baseOpenDom' : Set Euc4 := baseNormalScale4D lam ⁻¹' S.baseOpenDom
  let torusMap' : Fin g → Euc4 → M := fun j => S.torusMap j ∘ torusNormalScale ρ
  let torusOpenDom' : Fin g → Set Euc4 := fun j => torusThickOpenDom ∩ torusNormalScale ρ ⁻¹' S.torusOpenDom j
  have hΦ_cd : ContDiff ℝ ∞ (baseNormalScale4D lam) := contDiff_baseNormalScale4D hlam_cd
  have hbaseDom'_open : IsOpen baseOpenDom' := S.isOpen_baseOpenDom.preimage hΦ_cd.continuous
  have hbase_sub_dom' : handleToEuc4 '' puncturedDiscBase g hg ⊆ baseOpenDom' := by
    rintro _ ⟨p, hp, rfl⟩
    change baseNormalScale4D lam (handleToEuc4 p) ∈ S.baseOpenDom
    rw [← handleToEuc4_scaleStandardHandle hlam_nn hlam_hi p]
    exact S.base_subset_dom ⟨scaleStandardHandle hlam_nn hlam_hi p, hp, rfl⟩
  have hbase_img_sub : baseMap' '' (handleToEuc4 '' puncturedDiscBase g hg) ⊆
      S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg) := by
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine ⟨handleToEuc4 (scaleStandardHandle hlam_nn hlam_hi p),
      ⟨scaleStandardHandle hlam_nn hlam_hi p, hp, rfl⟩, ?_⟩
    exact congrArg S.baseMap (handleToEuc4_scaleStandardHandle hlam_nn hlam_hi p)
  have htor_img_sub (j : Fin g) : torusMap' j '' modelPuncturedTorus4D ⊆
      S.torusMap j '' modelPuncturedTorus4D := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨torusNormalScale ρ z, torusNormalScale_mem_torus hρ0 hρ1 hz, rfl⟩
  have htorDom'_open (j : Fin g) : IsOpen (torusOpenDom' j) :=
    (contDiffOn_torusNormalScale ρ).continuousOn.isOpen_inter_preimage
      isOpen_torusThickOpenDom (S.isOpen_torusOpenDom j)
  have htor_sub_dom' (j : Fin g) : modelPuncturedTorus4D ⊆ torusOpenDom' j := fun z hz =>
    ⟨modelPuncturedTorus4D_subset_openDom hz,
      S.torus_subset_dom j (torusNormalScale_mem_torus hρ0 hρ1 hz)⟩
  have hbase_cd' : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ baseMap' baseOpenDom' :=
    S.contMDiffOn_baseMap.comp hΦ_cd.contMDiff.contMDiffOn fun _ hz => hz
  have hbase_bij' : ∀ x ∈ baseOpenDom',
      Function.Bijective (fderiv ℝ (chartAt Euc4 (baseMap' x) ∘ baseMap') x) := by
    intro x hx
    let c := chartAt Euc4 (S.baseMap (baseNormalScale4D lam x))
    have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (S.baseMap (baseNormalScale4D lam x)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    have hcd : ContDiffAt ℝ ∞ (c ∘ S.baseMap) (baseNormalScale4D lam x) :=
      contMDiffAt_iff_contDiffAt.mp (hc.comp _ (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hx)))
    change Function.Bijective (fderiv ℝ ((c ∘ S.baseMap) ∘ baseNormalScale4D lam) x)
    rw [fderiv_comp x (hcd.differentiableAt (by simp)) (hΦ_cd.differentiable (by simp) x)]
    exact (S.bij_fderiv_baseMap _ hx).comp (baseNormalScale4D_bijective_fderiv hlam_cd hlam_pos x)
  have hbase_inj' : Set.InjOn baseMap' (handleToEuc4 '' puncturedDiscBase g hg) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hEq
    have h1 : baseNormalScale4D lam (handleToEuc4 p₁) ∈ handleToEuc4 '' puncturedDiscBase g hg := by
      rw [← handleToEuc4_scaleStandardHandle hlam_nn hlam_hi p₁]
      exact ⟨scaleStandardHandle hlam_nn hlam_hi p₁, hp₁, rfl⟩
    have h2 : baseNormalScale4D lam (handleToEuc4 p₂) ∈ handleToEuc4 '' puncturedDiscBase g hg := by
      rw [← handleToEuc4_scaleStandardHandle hlam_nn hlam_hi p₂]
      exact ⟨scaleStandardHandle hlam_nn hlam_hi p₂, hp₂, rfl⟩
    exact baseNormalScale4D_injective hlam_pos (S.injOn_base h1 h2 hEq)
  have hagrees_b' : ∀ p : attachingRegion, baseMap' (handleToEuc4 p.1) = b.map p := fun p => by
    change S.baseMap (baseNormalScale4D lam (handleToEuc4 p.1)) = b.map p
    have hlam1 : lam p.1.1.1 = 1 := hlam_bdy p.1.1.1 p.2
    have hΦp : baseNormalScale4D lam (handleToEuc4 p.1) = handleToEuc4 p.1 := by
      simp [baseNormalScale4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hlam1]
    rw [hΦp]; exact S.agrees_b p
  have htor_cd' (j : Fin g) : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap' j) (torusOpenDom' j) :=
    (S.contMDiffOn_torusMap j).comp
      ((contDiffOn_torusNormalScale ρ).contMDiffOn.mono inter_subset_left) fun _ hz => hz.2
  have htor_bij' (j : Fin g) : ∀ x ∈ torusOpenDom' j,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap' j x) ∘ torusMap' j) x) := by
    intro x hx
    let c := chartAt Euc4 (S.torusMap j (torusNormalScale ρ x))
    have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (S.torusMap j (torusNormalScale ρ x)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    have hcd : ContDiffAt ℝ ∞ (c ∘ S.torusMap j) (torusNormalScale ρ x) :=
      contMDiffAt_iff_contDiffAt.mp
        (hc.comp _ ((S.contMDiffOn_torusMap j).contMDiffAt ((S.isOpen_torusOpenDom j).mem_nhds hx.2)))
    have hΨcd : ContDiffAt ℝ ∞ (torusNormalScale ρ) x :=
      (contDiffOn_torusNormalScale ρ).contDiffAt (isOpen_torusThickOpenDom.mem_nhds hx.1)
    change Function.Bijective (fderiv ℝ ((c ∘ S.torusMap j) ∘ torusNormalScale ρ) x)
    rw [fderiv_comp x (hcd.differentiableAt (by simp)) (hΨcd.differentiableAt (by simp))]
    exact (S.bij_fderiv_torusMap j _ hx.2).comp (torusNormalScale_bijective_fderiv hρ0 hρ1 hx.1)
  have htor_inj' (j : Fin g) : Set.InjOn (torusMap' j) modelPuncturedTorus4D := by
    intro x hx y hy hEq
    exact torusNormalScale_injOn hρ0 hρ1 (modelPuncturedTorus4D_subset_openDom hx)
      (modelPuncturedTorus4D_subset_openDom hy)
      (S.injOn_torus j (torusNormalScale_mem_torus hρ0 hρ1 hx)
        (torusNormalScale_mem_torus hρ0 hρ1 hy) hEq)
  have htor_pw' : Pairwise fun j₁ j₂ : Fin g =>
      Disjoint (torusMap' j₁ '' modelPuncturedTorus4D) (torusMap' j₂ '' modelPuncturedTorus4D) :=
    fun _ _ hne => (S.torus_pw_disjoint hne).mono (htor_img_sub _) (htor_img_sub _)
  have hseam_glue' : ∀ (j : Fin g) (p : attachingRegion),
      baseMap' (handleToEuc4 (punctureSeamMap g hg j p)) =
        torusMap' j (torusThickMap
          (S.seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
          (S.seamParam j ⟨p.1.1.1, p.2⟩).1.2.1
          p.1.2.1) := by
    intro j p
    have hnorm_seam : ‖(punctureSeamMap g hg j p).1.1 - punctureCenter g j‖ = punctureRadius g := by
      change ‖(punctureCenter g j + punctureRadius g • (p.1.1 : Euc2)) - punctureCenter g j‖ = punctureRadius g
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg),
        mem_sphere_zero_iff_norm.mp p.2, mul_one]
    have hlam_eq : lam (punctureSeamMap g hg j p).1.1 = ρ := hlam_seam j _ hnorm_seam
    let vρ : ClosedD2 := ⟨ρ • p.1.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
      nlinarith [mem_closedBall_zero_iff.mp p.1.2.2, norm_nonneg p.1.2.1]⟩
    let pρ : attachingRegion := ⟨(p.1.1, vρ), p.2⟩
    have hΦ_eq : baseNormalScale4D lam (handleToEuc4 (punctureSeamMap g hg j p)) =
        handleToEuc4 (punctureSeamMap g hg j pρ) := by
      unfold baseNormalScale4D handleToEuc4
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hlam_eq]
      rfl
    change S.baseMap (baseNormalScale4D lam (handleToEuc4 (punctureSeamMap g hg j p))) =
      S.torusMap j (torusNormalScale ρ (torusThickMap _ _ _))
    rw [hΦ_eq, S.seam_glue j pρ]
    congr 1
    rw [torusNormalScale_torusThickMap
      (mem_sphere_zero_iff_norm.mp (S.seamParam j ⟨p.1.1.1, p.2⟩).1.1.2)
      (mem_sphere_zero_iff_norm.mp (S.seamParam j ⟨p.1.1.1, p.2⟩).1.2.2)
      (mem_closedBall_zero_iff.mp p.1.2.2)]
  have hbase_inter_torus' : ∀ j : Fin g,
      (baseMap' '' (handleToEuc4 '' puncturedDiscBase g hg)) ∩
        (torusMap' j '' modelPuncturedTorus4D) =
        baseMap' '' (handleToEuc4 '' punctureSeam g j) := by
    intro j
    apply Subset.antisymm
    · rintro x ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, ⟨z, hz, hzEq⟩⟩
      have hmem : S.baseMap (handleToEuc4 (scaleStandardHandle hlam_nn hlam_hi p)) ∈
          (S.baseMap '' (handleToEuc4 '' puncturedDiscBase g hg)) ∩
            (S.torusMap j '' modelPuncturedTorus4D) := by
        refine ⟨⟨_, ⟨scaleStandardHandle hlam_nn hlam_hi p, hp, rfl⟩, rfl⟩, ?_⟩
        rw [handleToEuc4_scaleStandardHandle hlam_nn hlam_hi p]
        exact ⟨torusNormalScale ρ z, torusNormalScale_mem_torus hρ0 hρ1 hz, hzEq⟩
      rw [S.base_inter_torus j] at hmem
      rcases hmem with ⟨_, ⟨q, hq, rfl⟩, hEq⟩
      have hqp : q = scaleStandardHandle hlam_nn hlam_hi p := isEmbedding_handleToEuc4.injective
        (S.injOn_base ⟨q, punctureSeam_subset_puncturedDiscBase hg j hq, rfl⟩
          ⟨scaleStandardHandle hlam_nn hlam_hi p, hp, rfl⟩ hEq)
      have hp_seam : p ∈ punctureSeam g j := by
        have h1 : (scaleStandardHandle hlam_nn hlam_hi p).1.1 = q.1.1 :=
          congrArg (fun r : StandardHandle => (r.1 : Euc2)) hqp.symm
        change ‖(p.1 : Euc2) - punctureCenter g j‖ = punctureRadius g
        change (p.1 : Euc2) = q.1.1 at h1
        rw [h1]; exact hq
      exact ⟨handleToEuc4 p, ⟨p, hp_seam, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨⟨handleToEuc4 p, ⟨p, punctureSeam_subset_puncturedDiscBase hg j hp, rfl⟩, rfl⟩, ?_⟩
      let u0 : Euc2 := (punctureRadius g)⁻¹ • ((p.1 : Euc2) - punctureCenter g j)
      have hu0 : ‖u0‖ = 1 := by
        dsimp [u0]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos hg), hp,
          inv_mul_cancel₀ (punctureRadius_pos hg).ne']
      let q : attachingRegion := ⟨(⟨u0, mem_closedBall_zero_iff.mpr hu0.le⟩, p.2),
        mem_sphere_zero_iff_norm.mpr hu0⟩
      have hqp : punctureSeamMap g hg j q = p := by
        apply Prod.ext
        · apply Subtype.ext
          change punctureCenter g j + punctureRadius g • ((punctureRadius g)⁻¹ • ((p.1 : Euc2) - punctureCenter g j)) = p.1.1
          rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg).ne', one_smul, add_sub_cancel]
        · rfl
      rw [← hqp, hseam_glue' j q]
      exact ⟨_, ⟨((S.seamParam j ⟨q.1.1.1, q.2⟩).1, q.1.2),
        ⟨le_of_eq (S.seamParam j ⟨q.1.1.1, q.2⟩).2.symm, mem_univ _⟩, rfl⟩, rfl⟩
  let thick' : Set M :=
    baseMap' '' (handleToEuc4 '' puncturedDiscBase g hg) ∪
      ⋃ j : Fin g, torusMap' j '' modelPuncturedTorus4D
  have hthick'_sub : thick' ⊆ S.toThickened.thickening := by
    rw [S.thickening_eq]
    exact union_subset_union hbase_img_sub (iUnion_mono htor_img_sub)
  have hthick'_cpt : IsCompact thick' := by
    refine (((isCompact_puncturedDiscBase g hg).image isEmbedding_handleToEuc4.continuous).image_of_continuousOn
      (hbase_cd'.continuousOn.mono hbase_sub_dom')).union ?_
    exact isCompact_iUnion fun j =>
      isCompact_modelPuncturedTorus4D_tb.image_of_continuousOn
        ((htor_cd' j).continuousOn.mono (htor_sub_dom' j))
  let int' : Set M :=
    baseMap' '' (handleToEuc4 '' (handleInterior ∩
      {p : StandardHandle | ∀ j : Fin g, punctureRadius g < ‖(p.1 : Euc2) - punctureCenter g j‖})) ∪
    (⋃ j : Fin g, torusMap' j '' modelPuncturedTorus4DInt) ∪
    (⋃ j : Fin g, baseMap' '' (handleToEuc4 ''
      (punctureSeam g j ∩ {p : StandardHandle | (p.2 : Euc2) ∈ OpenD2})))
  have hint'_sub : int' ⊆ thick' := by
    refine union_subset (union_subset ?_ ?_) ?_
    · exact (image_mono (image_mono fun p hp => fun j => (hp.2 j).le)).trans subset_union_left
    · refine (iUnion_mono fun j => image_mono ?_).trans subset_union_right
      rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨h1, _⟩, rfl⟩
      exact ⟨((θ, φ), v), ⟨show (1 / 16 : ℝ) ≤ _ from le_of_lt h1, mem_univ _⟩, rfl⟩
    · refine iUnion_subset fun j => ?_
      exact (image_mono (image_mono (inter_subset_left.trans (fun q hq => punctureSeam_subset_puncturedDiscBase hg j hq)))).trans
        subset_union_left
  have hint'_open : IsOpen int' := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rcases hx with (hBase | hTor) | hSeam
    · let A : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 ∧
        ∀ j : Fin g, punctureRadius g < ‖(euc4ToEuc2Prod z).1 - punctureCenter g j‖}
      have hA_open : IsOpen A := by
        have h1 : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1} :=
          isOpen_lt euc4FstCLM.continuous.norm continuous_const
        have h2 : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 1} :=
          isOpen_lt euc4SndCLM.continuous.norm continuous_const
        have h3 : IsOpen (⋂ j : Fin g, {z : Euc4 | punctureRadius g < ‖(euc4ToEuc2Prod z).1 - punctureCenter g j‖}) :=
          isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm
        have hEq : A = {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1} ∩
            ({z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 1} ∩
              ⋂ j : Fin g, {z : Euc4 | punctureRadius g < ‖(euc4ToEuc2Prod z).1 - punctureCenter g j‖}) := by
          ext z; simp [A]
        rw [hEq]; exact h1.inter (h2.inter h3)
      have hA_eq : A = handleToEuc4 '' (handleInterior ∩
          {p : StandardHandle | ∀ j : Fin g, punctureRadius g < ‖(p.1 : Euc2) - punctureCenter g j‖}) := by
        ext z; constructor
        · intro hz
          let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1.le⟩,
            ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.1.le⟩)
          exact ⟨p, ⟨⟨mem_ball_zero_iff.mpr hz.1, mem_ball_zero_iff.mpr hz.2.1⟩, hz.2.2⟩,
            euc2ProdToEuc4_euc4ToEuc2Prod z⟩
        · rintro ⟨p, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
          simp only [A, handleToEuc4, mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
          exact ⟨mem_ball_zero_iff.mp h1, mem_ball_zero_iff.mp h2, h3⟩
      have hA_sub : A ⊆ baseOpenDom' := by
        rw [hA_eq]
        exact (image_mono fun p hp => fun j => (hp.2 j).le).trans hbase_sub_dom'
      rw [← hA_eq] at hBase
      exact Filter.mem_of_superset ((isOpen_image_of_immersion_tb hbaseDom'_open hbase_cd' hbase_bij' hA_open hA_sub).mem_nhds hBase)
        (by rw [hA_eq]; exact subset_union_left.trans subset_union_left)
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hTor
      have hTorInt_sub : modelPuncturedTorus4DInt ⊆ torusOpenDom' j := by
        rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨h1, _⟩, rfl⟩
        exact htor_sub_dom' j ⟨((θ, φ), v), ⟨show (1 / 16 : ℝ) ≤ _ from le_of_lt h1, mem_univ _⟩, rfl⟩
      exact Filter.mem_of_superset
        ((isOpen_image_of_immersion_tb (htorDom'_open j) (htor_cd' j) (htor_bij' j)
          isOpen_modelPuncturedTorus4DInt_tb hTorInt_sub).mem_nhds hj)
        ((subset_iUnion (fun l => torusMap' l '' modelPuncturedTorus4DInt) j).trans
          (subset_union_right.trans subset_union_left))
    · obtain ⟨j, _, ⟨p, ⟨hp_seam, hp_v⟩, rfl⟩, rfl⟩ := mem_iUnion.mp hSeam
      have hlam_eq : lam p.1.1 = ρ := hlam_seam j p.1.1 hp_seam
      let p' : StandardHandle := scaleStandardHandle hlam_nn hlam_hi p
      have hp'_seam : p' ∈ punctureSeam g j := hp_seam
      have hp'_vnorm : ‖(p'.2 : Euc2)‖ < ρ := by
        change ‖lam p.1.1 • p.2.1‖ < ρ
        rw [hlam_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
        nlinarith [mem_ball_zero_iff.mp hp_v]
      have hp'_vopen : (p'.2 : Euc2) ∈ OpenD2 := mem_ball_zero_iff.mpr (lt_of_lt_of_le hp'_vnorm hρ1)
      have hx_eq : baseMap' (handleToEuc4 p) = S.baseMap (handleToEuc4 p') := by
        change S.baseMap (baseNormalScale4D lam (handleToEuc4 p)) = _
        rw [handleToEuc4_scaleStandardHandle hlam_nn hlam_hi p]
      have hx_Sint : S.baseMap (handleToEuc4 p') ∈ S.toThickened.intSet := by
        rw [S.intSet_eq]
        exact Or.inr (mem_iUnion.mpr ⟨j, handleToEuc4 p', ⟨p', ⟨hp'_seam, hp'_vopen⟩, rfl⟩, rfl⟩)
      let A_b : Set Euc4 := S.baseOpenDom ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧
        ‖(euc4ToEuc2Prod z).2‖ < lam (euc4ToEuc2Prod z).1}
      have hAb_open : IsOpen A_b :=
        S.isOpen_baseOpenDom.inter ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
          (isOpen_lt euc4SndCLM.continuous.norm (hlam_cd.continuous.comp euc4FstCLM.continuous)))
      have hp'_Ab : handleToEuc4 p' ∈ A_b := by
        refine ⟨S.base_subset_dom ⟨p', punctureSeam_subset_puncturedDiscBase hg j hp'_seam, rfl⟩, ?_, ?_⟩
        · simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
          have hq := punctureBall_norm_lt_quarter hg j (le_of_eq hp'_seam)
          linarith
        · simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
          change ‖(p'.2 : Euc2)‖ < lam p.1.1
          rw [hlam_eq]; exact hp'_vnorm
      let u0 : Euc2 := (punctureRadius g)⁻¹ • ((p.1 : Euc2) - punctureCenter g j)
      have hu0 : ‖u0‖ = 1 := by
        dsimp [u0]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos hg), hp_seam,
          inv_mul_cancel₀ (punctureRadius_pos hg).ne']
      let q_att : attachingRegion := ⟨(⟨u0, mem_closedBall_zero_iff.mpr hu0.le⟩, p'.2),
        mem_sphere_zero_iff_norm.mpr hu0⟩
      have hq_att : punctureSeamMap g hg j q_att = p' := by
        apply Prod.ext
        · apply Subtype.ext
          change punctureCenter g j + punctureRadius g • ((punctureRadius g)⁻¹ • ((p.1 : Euc2) - punctureCenter g j)) = p.1.1
          rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg).ne', one_smul, add_sub_cancel]
        · rfl
      let z_t : Euc4 := torusThickMap (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1.1.1
        (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1.2.1 p'.2.1
      have hzt_eq : S.torusMap j z_t = S.baseMap (handleToEuc4 p') := by
        rw [← hq_att, S.seam_glue j q_att]
      let A_t : Set Euc4 := (S.torusOpenDom j ∩ torusThickOpenDom) ∩ {z : Euc4 | ‖torusThickInvV z‖ < ρ}
      have hAt_open : IsOpen A_t :=
        ((continuous_snd.comp continuous_snd).comp_continuousOn
          (contDiffOn_torusThickInv.continuousOn.mono inter_subset_right)).norm.isOpen_inter_preimage
          ((S.isOpen_torusOpenDom j).inter isOpen_torusThickOpenDom) isOpen_Iio
      have hzt_At : z_t ∈ A_t := by
        have hθ1 := mem_sphere_zero_iff_norm.mp (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1.1.2
        have hφ1 := mem_sphere_zero_iff_norm.mp (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1.2.2
        have hv1 := mem_closedBall_zero_iff.mp p'.2.2
        refine ⟨⟨S.torus_subset_dom j ⟨((S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1, p'.2),
          ⟨le_of_eq (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).2.symm, mem_univ _⟩, rfl⟩,
          torusThickMap_mem_openDom hθ1 hφ1 hv1⟩, ?_⟩
        change ‖torusThickInvV z_t‖ < ρ
        rw [(torusThickInv_leftInverse hθ1 hφ1 hv1).2.2]
        exact hp'_vnorm
      let OtherT : Set M := ⋃ l : {l : Fin g // l ≠ j}, S.torusMap l.1 '' modelPuncturedTorus4D
      have hOtherT_cl : IsClosed OtherT := isClosed_iUnion_of_finite fun l =>
        (isCompact_modelPuncturedTorus4D_tb.image_of_continuousOn
          ((S.contMDiffOn_torusMap l.1).continuousOn.mono (S.torus_subset_dom l.1))).isClosed
      have hx_not_OtherT : S.baseMap (handleToEuc4 p') ∉ OtherT := by
        intro hmem
        obtain ⟨l, hl⟩ := mem_iUnion.mp hmem
        exact Set.disjoint_left.mp (S.torus_pw_disjoint l.2) hl
          ⟨z_t, ⟨((S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1, p'.2),
            ⟨le_of_eq (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).2.symm, mem_univ _⟩, rfl⟩, hzt_eq⟩
      let Out_b : Set M := S.baseMap '' ((handleToEuc4 '' puncturedDiscBase g hg) \ A_b)
      have hOut_b_cl : IsClosed Out_b :=
        ((((isCompact_puncturedDiscBase g hg).image isEmbedding_handleToEuc4.continuous).diff hAb_open).image_of_continuousOn
          (S.contMDiffOn_baseMap.continuousOn.mono (sdiff_subset.trans S.base_subset_dom))).isClosed
      have hx_not_Out_b : S.baseMap (handleToEuc4 p') ∉ Out_b := by
        rintro ⟨w, ⟨hwP, hwNot⟩, hEq⟩
        have hEqW := S.injOn_base hwP ⟨p', punctureSeam_subset_puncturedDiscBase hg j hp'_seam, rfl⟩ hEq
        exact hwNot (hEqW ▸ hp'_Ab)
      let Out_t : Set M := S.torusMap j '' (modelPuncturedTorus4D \ A_t)
      have hOut_t_cl : IsClosed Out_t :=
        ((isCompact_modelPuncturedTorus4D_tb.diff hAt_open).image_of_continuousOn
          ((S.contMDiffOn_torusMap j).continuousOn.mono (sdiff_subset.trans (S.torus_subset_dom j)))).isClosed
      have hx_not_Out_t : S.baseMap (handleToEuc4 p') ∉ Out_t := by
        rintro ⟨w, ⟨hwT, hwNot⟩, hEq⟩
        have hEqW := S.injOn_torus j hwT
          ⟨((S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1, p'.2),
            ⟨le_of_eq (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).2.symm, mem_univ _⟩, rfl⟩
          (hEq.trans hzt_eq.symm)
        exact hwNot (hEqW ▸ hzt_At)
      let N_x' : Set M := S.toThickened.intSet \ (OtherT ∪ (Out_b ∪ Out_t))
      have hNx'_open : IsOpen N_x' :=
        S.toThickened.isOpen_intSet.sdiff (hOtherT_cl.union (hOut_b_cl.union hOut_t_cl))
      have hx_Nx' : baseMap' (handleToEuc4 p) ∈ N_x' := by
        rw [hx_eq]
        exact ⟨hx_Sint, fun h => h.elim hx_not_OtherT fun h2 => h2.elim hx_not_Out_b hx_not_Out_t⟩
      refine Filter.mem_of_superset (hNx'_open.mem_nhds hx_Nx') ?_
      intro y hy
      have hy_Sint : y ∈ S.toThickened.intSet := hy.1
      rw [S.intSet_eq] at hy_Sint
      rcases hy_Sint with (hyB | hyT) | hyS
      · rcases hyB with ⟨_, ⟨q, ⟨⟨hq1, hq2⟩, hqP⟩, rfl⟩, rfl⟩
        have hqAb : handleToEuc4 q ∈ A_b := by
          by_contra hnot
          exact hy.2 (Or.inr (Or.inl ⟨handleToEuc4 q, ⟨⟨q, fun l => (hqP l).le, rfl⟩, hnot⟩, rfl⟩))
        have hqv_lt : ‖(q.2 : Euc2)‖ < lam q.1.1 := by
          simpa [A_b, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hqAb.2.2
        have hv_lt1 : ‖(lam q.1.1)⁻¹ • q.2.1‖ < 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hlam_pos q.1.1), inv_mul_lt_iff₀ (hlam_pos q.1.1)]
          linarith
        let q0 : StandardHandle := (q.1, ⟨(lam q.1.1)⁻¹ • q.2.1, mem_closedBall_zero_iff.mpr hv_lt1.le⟩)
        left; left
        refine ⟨handleToEuc4 q0, ⟨q0, ⟨⟨hq1, mem_ball_zero_iff.mpr hv_lt1⟩, hqP⟩, rfl⟩, ?_⟩
        change S.baseMap (baseNormalScale4D lam (handleToEuc4 q0)) = S.baseMap (handleToEuc4 q)
        congr 1
        simp [baseNormalScale4D, handleToEuc4, q0, euc4ToEuc2Prod_euc2ProdToEuc4,
          smul_smul, mul_inv_cancel₀ (hlam_pos q.1.1).ne']
      · obtain ⟨l, w, hw, rfl⟩ := mem_iUnion.mp hyT
        have hwT : w ∈ modelPuncturedTorus4D := by
          rcases hw with ⟨⟨⟨θ, φ⟩, v⟩, ⟨h1, _⟩, rfl⟩
          exact ⟨((θ, φ), v), ⟨show (1 / 16 : ℝ) ≤ _ from le_of_lt h1, mem_univ _⟩, rfl⟩
        have hlj : l = j := by
          by_contra hne
          exact hy.2 (Or.inl (mem_iUnion.mpr ⟨⟨l, hne⟩, ⟨w, hwT, rfl⟩⟩))
        subst l
        have hwAt : w ∈ A_t := by
          by_contra hnot
          exact hy.2 (Or.inr (Or.inr ⟨w, ⟨hwT, hnot⟩, rfl⟩))
        rcases hw with ⟨⟨⟨θ, φ⟩, v⟩, ⟨h1, _⟩, rfl⟩
        have hv_lt : ‖v.1‖ < ρ := by
          have h := hwAt.2
          change ‖torusThickInvV (torusThickMap θ.1 φ.1 v.1)‖ < ρ at h
          rwa [(torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
            (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)).2.2] at h
        have hv'_lt : ‖ρ⁻¹ • v.1‖ < 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ0, inv_mul_lt_iff₀ hρ0]; linarith
        let w0 : Euc4 := torusThickMap θ.1 φ.1 (ρ⁻¹ • v.1)
        left; right
        refine mem_iUnion.mpr ⟨j, w0, ⟨((θ, φ), ⟨ρ⁻¹ • v.1, mem_closedBall_zero_iff.mpr hv'_lt.le⟩),
          ⟨h1, mem_ball_zero_iff.mpr hv'_lt⟩, rfl⟩, ?_⟩
        change S.torusMap j (torusNormalScale ρ w0) = S.torusMap j (torusThickMap θ.1 φ.1 v.1)
        congr 1
        dsimp [w0]
        rw [torusNormalScale_torusThickMap (mem_sphere_zero_iff_norm.mp θ.2)
          (mem_sphere_zero_iff_norm.mp φ.2) hv'_lt.le, smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul]
      · obtain ⟨l, _, ⟨q, ⟨hqS, _⟩, rfl⟩, rfl⟩ := mem_iUnion.mp hyS
        have hqAb : handleToEuc4 q ∈ A_b := by
          by_contra hnot
          exact hy.2 (Or.inr (Or.inl ⟨handleToEuc4 q, ⟨⟨q, punctureSeam_subset_puncturedDiscBase hg l hqS, rfl⟩, hnot⟩, rfl⟩))
        have hqv_lt : ‖(q.2 : Euc2)‖ < lam q.1.1 := by
          simpa [A_b, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hqAb.2.2
        have hv_lt1 : ‖(lam q.1.1)⁻¹ • q.2.1‖ < 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hlam_pos q.1.1), inv_mul_lt_iff₀ (hlam_pos q.1.1)]
          linarith
        let q0 : StandardHandle := (q.1, ⟨(lam q.1.1)⁻¹ • q.2.1, mem_closedBall_zero_iff.mpr hv_lt1.le⟩)
        right
        refine mem_iUnion.mpr ⟨l, handleToEuc4 q0, ⟨q0, ⟨hqS, mem_ball_zero_iff.mpr hv_lt1⟩, rfl⟩, ?_⟩
        change S.baseMap (baseNormalScale4D lam (handleToEuc4 q0)) = S.baseMap (handleToEuc4 q)
        congr 1
        simp [baseNormalScale4D, handleToEuc4, q0, euc4ToEuc2Prod_euc2ProdToEuc4,
          smul_smul, mul_inv_cancel₀ (hlam_pos q.1.1).ne']
  have hcore_eq :
      baseMap' '' (handleToEuc4 '' (puncturedDiscBase g hg ∩ {p : StandardHandle | (p.2 : Euc2) = 0})) ∪
        ⋃ j : Fin g, torusMap' j '' modelPuncturedTorusCore = S.toThickened.coreSurface := by
    rw [S.coreSurface_eq]
    congr 1
    · ext x; constructor
      · rintro ⟨_, ⟨p, ⟨hp, hv0⟩, rfl⟩, rfl⟩
        have hv0' : (p.2 : Euc2) = 0 := hv0
        refine ⟨handleToEuc4 p, ⟨p, ⟨hp, hv0⟩, rfl⟩, ?_⟩
        change S.baseMap (handleToEuc4 p) = S.baseMap (baseNormalScale4D lam (handleToEuc4 p))
        congr 1; simp [baseNormalScale4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hv0']
      · rintro ⟨_, ⟨p, ⟨hp, hv0⟩, rfl⟩, rfl⟩
        have hv0' : (p.2 : Euc2) = 0 := hv0
        refine ⟨handleToEuc4 p, ⟨p, ⟨hp, hv0⟩, rfl⟩, ?_⟩
        change S.baseMap (baseNormalScale4D lam (handleToEuc4 p)) = S.baseMap (handleToEuc4 p)
        congr 1; simp [baseNormalScale4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hv0']
    · apply iUnion_congr; intro j
      change (S.torusMap j ∘ torusNormalScale ρ) '' modelPuncturedTorusCore = _
      rw [image_comp, torusNormalScale_core_image]
  have hAttCpt : CompactSpace attachingRegion := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact isCompact_iff_compactSpace.mp
      ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  have hBasisA_inj : Function.Injective torusBasisAMap := fun p q hEq => by
    have h2 : (S.toThickened.basisA ⟨0, hg⟩).map p = (S.toThickened.basisA ⟨0, hg⟩).map q := by
      rw [S.basisA_eq, S.basisA_eq, hEq]
    exact (S.toThickened.basisA ⟨0, hg⟩).isEmbedding.injective h2
  have hBasisB_inj : Function.Injective torusBasisBMap := fun p q hEq => by
    have h2 : (S.toThickened.basisB ⟨0, hg⟩).map p = (S.toThickened.basisB ⟨0, hg⟩).map q := by
      rw [S.basisB_eq, S.basisB_eq, hEq]
    exact (S.toThickened.basisB ⟨0, hg⟩).isEmbedding.injective h2
  let basisA' : Fin g → FramedDiskBoundary M K := fun j =>
    { map := fun p => torusMap' j (torusBasisAMap p)
      isEmbedding := by
        have hcont : Continuous (fun p : attachingRegion => torusMap' j (torusBasisAMap p)) :=
          (htor_cd' j).continuousOn.comp_continuous continuous_torusBasisAMap_tb fun p =>
            htor_sub_dom' j (torusBasisAMap_mem_torus_tb p)
        have hinj : Injective (fun p : attachingRegion => torusMap' j (torusBasisAMap p)) := fun p q h =>
          hBasisA_inj (htor_inj' j (torusBasisAMap_mem_torus_tb p) (torusBasisAMap_mem_torus_tb q) h)
        exact (hcont.isClosedEmbedding hinj).isEmbedding
      disjoint_obstacle := by
        have hsub : range (fun p => torusMap' j (torusBasisAMap p)) ⊆ thick' := by
          rintro _ ⟨p, rfl⟩
          exact Or.inr (mem_iUnion.mpr ⟨j, torusBasisAMap p, torusBasisAMap_mem_torus_tb p, rfl⟩)
        exact S.toThickened.disjoint_K.mono_left (hsub.trans hthick'_sub) }
  let basisB' : Fin g → FramedDiskBoundary M K := fun j =>
    { map := fun p => torusMap' j (torusBasisBMap p)
      isEmbedding := by
        have hcont : Continuous (fun p : attachingRegion => torusMap' j (torusBasisBMap p)) :=
          (htor_cd' j).continuousOn.comp_continuous continuous_torusBasisBMap_tb fun p =>
            htor_sub_dom' j (torusBasisBMap_mem_torus_tb p)
        have hinj : Injective (fun p : attachingRegion => torusMap' j (torusBasisBMap p)) := fun p q h =>
          hBasisB_inj (htor_inj' j (torusBasisBMap_mem_torus_tb p) (torusBasisBMap_mem_torus_tb q) h)
        exact (hcont.isClosedEmbedding hinj).isEmbedding
      disjoint_obstacle := by
        have hsub : range (fun p => torusMap' j (torusBasisBMap p)) ⊆ thick' := by
          rintro _ ⟨p, rfl⟩
          exact Or.inr (mem_iUnion.mpr ⟨j, torusBasisBMap p, torusBasisBMap_mem_torus_tb p, rfl⟩)
        exact S.toThickened.disjoint_K.mono_left (hsub.trans hthick'_sub) }
  have hAB_disj (j : Fin g) : Disjoint (range (basisA' j).map) (range (basisB' j).map) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hEq⟩
    have hEq' : torusBasisAMap p = torusBasisBMap q :=
      (htor_inj' j (torusBasisBMap_mem_torus_tb q) (torusBasisAMap_mem_torus_tb p) hEq).symm
    exact Set.disjoint_left.mp torusBasisAB_disjoint_tb ⟨p, rfl⟩ ⟨q, hEq'.symm⟩
  have hnot_int_of_normV_one : ∀ (j : Fin g) (z : Euc4), z ∈ modelPuncturedTorus4D →
      ‖torusThickInvV z‖ = 1 → torusMap' j z ∉ int' := by
    intro j z hz hvnorm hint
    rcases hint with (hB | hT) | hS
    · have hmem : torusMap' j z ∈
          (baseMap' '' (handleToEuc4 '' puncturedDiscBase g hg)) ∩
            (torusMap' j '' modelPuncturedTorus4D) :=
        ⟨image_mono (image_mono fun q hq => fun l => (hq.2 l).le) hB, ⟨z, hz, rfl⟩⟩
      rw [hbase_inter_torus' j] at hmem
      rcases hB with ⟨_, ⟨q1, hq1, rfl⟩, hEq1⟩
      rcases hmem with ⟨_, ⟨q2, hq2, rfl⟩, hEq2⟩
      have hqq := isEmbedding_handleToEuc4.injective
        (hbase_inj' ⟨q1, fun l => (hq1.2 l).le, rfl⟩
          ⟨q2, punctureSeam_subset_puncturedDiscBase hg j hq2, rfl⟩ (hEq1.trans hEq2.symm))
      have hlt := hq1.2 j
      rw [hqq] at hlt
      exact (ne_of_lt hlt) hq2.symm
    · obtain ⟨l, w, hw, hEq⟩ := mem_iUnion.mp hT
      rcases hw with ⟨⟨⟨θ, φ⟩, v⟩, ⟨h1, hv⟩, rfl⟩
      have hwT : torusThickMap θ.1 φ.1 v.1 ∈ modelPuncturedTorus4D :=
        ⟨((θ, φ), v), ⟨show (1 / 16 : ℝ) ≤ _ from le_of_lt h1, mem_univ _⟩, rfl⟩
      have hlj : l = j := by
        by_contra hne
        exact Set.disjoint_left.mp (htor_pw' hne) ⟨_, hwT, hEq⟩ ⟨z, hz, rfl⟩
      subst l
      have hEqW : torusThickMap θ.1 φ.1 v.1 = z := htor_inj' j hwT hz hEq
      have hv_lt : ‖torusThickInvV (torusThickMap θ.1 φ.1 v.1)‖ < 1 := by
        rw [(torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
          (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)).2.2]
        exact mem_ball_zero_iff.mp hv
      rw [hEqW, hvnorm] at hv_lt; exact lt_irrefl 1 hv_lt
    · obtain ⟨l, _, ⟨q, ⟨hqS, hqv⟩, rfl⟩, hEq⟩ := mem_iUnion.mp hS
      let u0 : Euc2 := (punctureRadius g)⁻¹ • ((q.1 : Euc2) - punctureCenter g l)
      have hu0 : ‖u0‖ = 1 := by
        dsimp [u0]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos hg), hqS,
          inv_mul_cancel₀ (punctureRadius_pos hg).ne']
      let qa : attachingRegion := ⟨(⟨u0, mem_closedBall_zero_iff.mpr hu0.le⟩, q.2),
        mem_sphere_zero_iff_norm.mpr hu0⟩
      have hqa : punctureSeamMap g hg l qa = q := by
        apply Prod.ext
        · apply Subtype.ext
          change punctureCenter g l + punctureRadius g • ((punctureRadius g)⁻¹ • ((q.1 : Euc2) - punctureCenter g l)) = q.1.1
          rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg).ne', one_smul, add_sub_cancel]
        · rfl
      rw [← hqa, hseam_glue' l qa] at hEq
      have hlj : l = j := by
        by_contra hne
        exact Set.disjoint_left.mp (htor_pw' hne)
          ⟨_, ⟨((S.seamParam l ⟨qa.1.1.1, qa.2⟩).1, qa.1.2),
            ⟨le_of_eq (S.seamParam l ⟨qa.1.1.1, qa.2⟩).2.symm, mem_univ _⟩, rfl⟩, hEq⟩
          ⟨z, hz, rfl⟩
      subst l
      have hEqW := htor_inj' j
        ⟨((S.seamParam j ⟨qa.1.1.1, qa.2⟩).1, qa.1.2),
          ⟨le_of_eq (S.seamParam j ⟨qa.1.1.1, qa.2⟩).2.symm, mem_univ _⟩, rfl⟩
        hz hEq
      have hv_lt : ‖torusThickInvV z‖ < 1 := by
        rw [← hEqW, (torusThickInv_leftInverse
          (mem_sphere_zero_iff_norm.mp (S.seamParam j ⟨qa.1.1.1, qa.2⟩).1.1.2)
          (mem_sphere_zero_iff_norm.mp (S.seamParam j ⟨qa.1.1.1, qa.2⟩).1.2.2)
          (mem_closedBall_zero_iff.mp qa.1.2.2)).2.2]
        exact mem_ball_zero_iff.mp hqv
      rw [hvnorm] at hv_lt; exact lt_irrefl 1 hv_lt
  have hbasisA_sub_bdry (j : Fin g) :
      range (basisA' j).map ⊆ torusMap' j '' modelPuncturedTorus4D \ int' := by
    rintro _ ⟨p, rfl⟩
    refine ⟨⟨torusBasisAMap p, torusBasisAMap_mem_torus_tb p, rfl⟩,
      hnot_int_of_normV_one j (torusBasisAMap p) (torusBasisAMap_mem_torus_tb p) ?_⟩
    rw [torusBasisAMap_invV_tb p, norm_rotAngle2D, norm_torusBaseE0]
  have hbasisB_sub_bdry (j : Fin g) :
      range (basisB' j).map ⊆ torusMap' j '' modelPuncturedTorus4D \ int' := by
    rintro _ ⟨p, rfl⟩
    refine ⟨⟨torusBasisBMap p, torusBasisBMap_mem_torus_tb p, rfl⟩,
      hnot_int_of_normV_one j (torusBasisBMap p) (torusBasisBMap_mem_torus_tb p) ?_⟩
    rw [torusBasisBMap_invV_tb p, norm_rotAngle2D, norm_torusAntiE0]
  let T' : ThickenedSurface4D b :=
    { genus := g
      thickening := thick'
      isCompact_thickening := hthick'_cpt
      disjoint_K := S.toThickened.disjoint_K.mono_left hthick'_sub
      bdry_subset := by
        rintro _ ⟨p, rfl⟩
        left
        refine ⟨handleToEuc4 p.1, ⟨p.1, outerAnnulus_subset_puncturedDiscBase g hg (by
          change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num), rfl⟩,
          hagrees_b' p⟩
      intSet := int'
      isOpen_intSet := hint'_open
      intSet_subset := hint'_sub
      coreSurface := S.toThickened.coreSurface
      isCompact_coreSurface := S.toThickened.isCompact_coreSurface
      coreSurface_subset := by
        rw [← hcore_eq]
        refine union_subset ((image_mono (image_mono inter_subset_left)).trans subset_union_left) ?_
        refine (iUnion_mono fun j => image_mono ?_).trans subset_union_right
        rintro _ ⟨q, hq, rfl⟩
        exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, mem_univ _⟩, rfl⟩
      isSmooth2DTrace_core := S.toThickened.isSmooth2DTrace_core
      core_bdry_subset := S.toThickened.core_bdry_subset
      basisA := basisA'
      basisB := basisB'
      basisA_subset := fun j => ((hbasisA_sub_bdry j).trans sdiff_subset).trans
        ((subset_iUnion (fun l => torusMap' l '' modelPuncturedTorus4D) j).trans subset_union_right)
      basisB_subset := fun j => ((hbasisB_sub_bdry j).trans sdiff_subset).trans
        ((subset_iUnion (fun l => torusMap' l '' modelPuncturedTorus4D) j).trans subset_union_right)
      basis_pairwiseDisjoint := by
        intro x y hxy
        cases x with
        | inl j₁ =>
          cases y with
          | inl j₂ =>
            have hne : j₁ ≠ j₂ := fun h => hxy (congrArg Sum.inl h)
            exact (htor_pw' hne).mono ((hbasisA_sub_bdry j₁).trans sdiff_subset)
              ((hbasisA_sub_bdry j₂).trans sdiff_subset)
          | inr j₂ =>
            by_cases he : j₁ = j₂
            · subst he; exact hAB_disj j₁
            · exact (htor_pw' he).mono ((hbasisA_sub_bdry j₁).trans sdiff_subset)
                ((hbasisB_sub_bdry j₂).trans sdiff_subset)
        | inr j₁ =>
          cases y with
          | inl j₂ =>
            by_cases he : j₁ = j₂
            · subst he; exact (hAB_disj j₁).symm
            · exact (htor_pw' he).mono ((hbasisB_sub_bdry j₁).trans sdiff_subset)
                ((hbasisA_sub_bdry j₂).trans sdiff_subset)
          | inr j₂ =>
            have hne : j₁ ≠ j₂ := fun h => hxy (congrArg Sum.inr h)
            exact (htor_pw' hne).mono ((hbasisB_sub_bdry j₁).trans sdiff_subset)
              ((hbasisB_sub_bdry j₂).trans sdiff_subset) }
  exact
    { toThickened := T'
      genus_pos := hg
      baseMap := baseMap'
      baseOpenDom := baseOpenDom'
      isOpen_baseOpenDom := hbaseDom'_open
      contMDiffOn_baseMap := hbase_cd'
      bij_fderiv_baseMap := hbase_bij'
      base_subset_dom := hbase_sub_dom'
      injOn_base := hbase_inj'
      agrees_b := hagrees_b'
      torusMap := torusMap'
      torusOpenDom := torusOpenDom'
      isOpen_torusOpenDom := htorDom'_open
      contMDiffOn_torusMap := htor_cd'
      bij_fderiv_torusMap := htor_bij'
      torus_subset_dom := htor_sub_dom'
      injOn_torus := htor_inj'
      torus_pw_disjoint := htor_pw'
      seamParam := S.seamParam
      seam_glue := hseam_glue'
      base_inter_torus := hbase_inter_torus'
      thickening_eq := rfl
      intSet_eq := rfl
      coreSurface_eq := hcore_eq.symm
      basisA_subset_bdry := hbasisA_sub_bdry
      basisB_subset_bdry := hbasisB_sub_bdry
      basisA_eq := fun _ _ => rfl
      basisB_eq := fun _ _ => rfl }

lemma SmoothModelSurfaceStage4D.thinNormal_thickening_subset
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (lam : Euc2 → ℝ) (hlam_cd : ContDiff ℝ ∞ lam)
    (hlam_lo : ∀ u, ρ ≤ lam u) (hlam_hi : ∀ u, lam u ≤ 1)
    (hlam_bdy : ∀ u ∈ BoundaryS1, lam u = 1)
    (hlam_seam : ∀ j : Fin S.toThickened.genus, ∀ u : Euc2,
      ‖u - punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus → lam u = ρ) :
    (S.thinNormal ρ hρ0 hρ1 lam hlam_cd hlam_lo hlam_hi hlam_bdy hlam_seam).toThickened.thickening ⊆
      S.toThickened.thickening := by
  let S' := S.thinNormal ρ hρ0 hρ1 lam hlam_cd hlam_lo hlam_hi hlam_bdy hlam_seam
  rw [S'.thickening_eq, S.thickening_eq]
  apply union_subset_union
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hnn : ∀ u, 0 ≤ lam u := fun u => (lt_of_lt_of_le hρ0 (hlam_lo u)).le
    refine ⟨handleToEuc4 (scaleStandardHandle hnn hlam_hi p),
      ⟨scaleStandardHandle hnn hlam_hi p, hp, rfl⟩, ?_⟩
    exact congrArg S.baseMap (handleToEuc4_scaleStandardHandle hnn hlam_hi p)
  · exact iUnion_mono fun j => by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨torusNormalScale ρ z, torusNormalScale_mem_torus hρ0 hρ1 hz, rfl⟩

lemma SmoothModelSurfaceStage4D.thinNormal_baseMap_eq_of_one
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (lam : Euc2 → ℝ) (hlam_cd : ContDiff ℝ ∞ lam)
    (hlam_lo : ∀ u, ρ ≤ lam u) (hlam_hi : ∀ u, lam u ≤ 1)
    (hlam_bdy : ∀ u ∈ BoundaryS1, lam u = 1)
    (hlam_seam : ∀ j : Fin S.toThickened.genus, ∀ u : Euc2,
      ‖u - punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus → lam u = ρ)
    {u v : Euc2} (hu : lam u = 1) :
    (S.thinNormal ρ hρ0 hρ1 lam hlam_cd hlam_lo hlam_hi hlam_bdy hlam_seam).baseMap
        (euc2ProdToEuc4 (u, v)) = S.baseMap (euc2ProdToEuc4 (u, v)) := by
  change S.baseMap (baseNormalScale4D lam (euc2ProdToEuc4 (u, v))) = _
  simp [baseNormalScale4D, euc4ToEuc2Prod_euc2ProdToEuc4, hu]

/-- **Exposed Normal Shell Clearance**: Every point `S.torusMap j (torusThickMap θ φ v)` with
`ρ < ‖v‖ ≤ 1` lies strictly outside `(S.thinNormal ...).toThickened.thickening`! -/
theorem SmoothModelSurfaceStage4D.thinNormal_exposedShell_notMem
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (lam : Euc2 → ℝ) (hlam_cd : ContDiff ℝ ∞ lam)
    (hlam_lo : ∀ u, ρ ≤ lam u) (hlam_hi : ∀ u, lam u ≤ 1)
    (hlam_bdy : ∀ u ∈ BoundaryS1, lam u = 1)
    (hlam_seam : ∀ j : Fin S.toThickened.genus, ∀ u : Euc2,
      ‖u - punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus → lam u = ρ)
    (j : Fin S.toThickened.genus) {θ φ : BoundaryS1} {v : Euc2}
    (hpunc : (θ, φ) ∈ torusPunctured2D) (hv_gt : ρ < ‖v‖) (hv_le : ‖v‖ ≤ 1) :
    S.torusMap j (torusThickMap θ.1 φ.1 v) ∉
      (S.thinNormal ρ hρ0 hρ1 lam hlam_cd hlam_lo hlam_hi hlam_bdy hlam_seam).toThickened.thickening := by
  let S' := S.thinNormal ρ hρ0 hρ1 lam hlam_cd hlam_lo hlam_hi hlam_bdy hlam_seam
  have hz_mem : torusThickMap θ.1 φ.1 v ∈ modelPuncturedTorus4D :=
    ⟨((θ, φ), ⟨v, mem_closedBall_zero_iff.mpr hv_le⟩), ⟨hpunc, mem_univ _⟩, rfl⟩
  intro hmem
  rw [S'.thickening_eq] at hmem
  rcases hmem with hBase | hTor
  · rcases hBase with ⟨_, ⟨p, hp, rfl⟩, hEq⟩
    have hnn : ∀ u, 0 ≤ lam u := fun u => (lt_of_lt_of_le hρ0 (hlam_lo u)).le
    have hmem_orig : S.baseMap (handleToEuc4 (scaleStandardHandle hnn hlam_hi p)) ∈
        (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
          (S.torusMap j '' modelPuncturedTorus4D) := by
      refine ⟨⟨_, ⟨scaleStandardHandle hnn hlam_hi p, hp, rfl⟩, rfl⟩, ?_⟩
      rw [handleToEuc4_scaleStandardHandle hnn hlam_hi p]
      exact ⟨torusThickMap θ.1 φ.1 v, hz_mem, hEq.symm⟩
    rw [S.base_inter_torus j] at hmem_orig
    rcases hmem_orig with ⟨_, ⟨q, hq, rfl⟩, hEqQ⟩
    have hqp : q = scaleStandardHandle hnn hlam_hi p := isEmbedding_handleToEuc4.injective
      (S.injOn_base ⟨q, punctureSeam_subset_puncturedDiscBase S.genus_pos j hq, rfl⟩
        ⟨scaleStandardHandle hnn hlam_hi p, hp, rfl⟩ hEqQ)
    have hp_seam : ‖(p.1 : Euc2) - punctureCenter S.toThickened.genus j‖ =
        punctureRadius S.toThickened.genus := by
      have h1 : (scaleStandardHandle hnn hlam_hi p).1.1 = q.1.1 :=
        congrArg (fun r : StandardHandle => (r.1 : Euc2)) hqp.symm
      change (p.1 : Euc2) = q.1.1 at h1
      rw [h1]; exact hq
    let u0 : Euc2 := (punctureRadius S.toThickened.genus)⁻¹ •
      ((p.1 : Euc2) - punctureCenter S.toThickened.genus j)
    have hu0 : ‖u0‖ = 1 := by
      dsimp [u0]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos S.genus_pos),
        hp_seam, inv_mul_cancel₀ (punctureRadius_pos S.genus_pos).ne']
    let qa : attachingRegion := ⟨(⟨u0, mem_closedBall_zero_iff.mpr hu0.le⟩, p.2),
      mem_sphere_zero_iff_norm.mpr hu0⟩
    have hqa : punctureSeamMap S.toThickened.genus S.genus_pos j qa = p := by
      apply Prod.ext
      · apply Subtype.ext
        change punctureCenter S.toThickened.genus j +
          punctureRadius S.toThickened.genus •
            ((punctureRadius S.toThickened.genus)⁻¹ •
              ((p.1 : Euc2) - punctureCenter S.toThickened.genus j)) = p.1.1
        rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos S.genus_pos).ne', one_smul, add_sub_cancel]
      · rfl
    have hEqT : S.torusMap j (torusNormalScale ρ (torusThickMap
        (S.seamParam j ⟨qa.1.1.1, qa.2⟩).1.1.1
        (S.seamParam j ⟨qa.1.1.1, qa.2⟩).1.2.1 qa.1.2.1)) =
        S.torusMap j (torusThickMap θ.1 φ.1 v) := by
      have hsg : S'.baseMap (handleToEuc4 (punctureSeamMap S.toThickened.genus S.genus_pos j qa)) =
          S.torusMap j (torusNormalScale ρ (torusThickMap
            (S.seamParam j ⟨qa.1.1.1, qa.2⟩).1.1.1
            (S.seamParam j ⟨qa.1.1.1, qa.2⟩).1.2.1 qa.1.2.1)) := S'.seam_glue j qa
      rw [hqa] at hsg
      exact hsg.symm.trans hEq
    have hEqW := S.injOn_torus j
      (torusNormalScale_mem_torus hρ0 hρ1
        ⟨((S.seamParam j ⟨qa.1.1.1, qa.2⟩).1, qa.1.2),
          ⟨le_of_eq (S.seamParam j ⟨qa.1.1.1, qa.2⟩).2.symm, mem_univ _⟩, rfl⟩)
      hz_mem hEqT
    exact torusNormalScale_exposedShell_notMem hρ0 hρ1
      (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv_gt hv_le
      ⟨_, ⟨((S.seamParam j ⟨qa.1.1.1, qa.2⟩).1, qa.1.2),
        ⟨le_of_eq (S.seamParam j ⟨qa.1.1.1, qa.2⟩).2.symm, mem_univ _⟩, rfl⟩, hEqW⟩
  · obtain ⟨l, w, hw, hEq⟩ := mem_iUnion.mp hTor
    have hlj : l = j := by
      by_contra hne
      exact Set.disjoint_left.mp (S.torus_pw_disjoint hne)
        ⟨torusNormalScale ρ w, torusNormalScale_mem_torus hρ0 hρ1 hw, hEq⟩
        ⟨torusThickMap θ.1 φ.1 v, hz_mem, rfl⟩
    subst l
    have hEqW := S.injOn_torus j (torusNormalScale_mem_torus hρ0 hρ1 hw) hz_mem hEq
    exact torusNormalScale_exposedShell_notMem hρ0 hρ1
      (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv_gt hv_le
      ⟨w, hw, hEqW⟩

/-- Original `basisA j` (`‖v‖ = 1`) is 100% disjoint from `S.thinNormal` whenever `ρ < 1`. -/
theorem SmoothModelSurfaceStage4D.thinNormal_origBasisA_disjoint
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (lam : Euc2 → ℝ) (hlam_cd : ContDiff ℝ ∞ lam)
    (hlam_lo : ∀ u, ρ ≤ lam u) (hlam_hi : ∀ u, lam u ≤ 1)
    (hlam_bdy : ∀ u ∈ BoundaryS1, lam u = 1)
    (hlam_seam : ∀ j : Fin S.toThickened.genus, ∀ u : Euc2,
      ‖u - punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus → lam u = ρ)
    (j : Fin S.toThickened.genus) :
    Disjoint (range (S.toThickened.basisA j).map)
      (S.thinNormal ρ hρ0 hρ1.le lam hlam_cd hlam_lo hlam_hi hlam_bdy hlam_seam).toThickened.thickening := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ hmem
  rw [S.basisA_eq j p] at hmem
  rcases torusBasisAMap_mem_torus_tb p with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpunc, _⟩, hEq⟩
  dsimp only at hEq
  have hv1 : ‖v.1‖ = 1 := by
    have h2 := (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)).2.2
    rw [← h2, hEq, torusBasisAMap_invV_tb p, norm_rotAngle2D, norm_torusBaseE0]
  rw [← hEq] at hmem
  exact S.thinNormal_exposedShell_notMem ρ hρ0 hρ1.le lam hlam_cd hlam_lo hlam_hi hlam_bdy hlam_seam j
    hpunc (by rw [hv1]; exact hρ1) (by rw [hv1]) hmem

/-- Original `basisB j` (`‖v‖ = 1`) is 100% disjoint from `S.thinNormal` whenever `ρ < 1`. -/
theorem SmoothModelSurfaceStage4D.thinNormal_origBasisB_disjoint
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (lam : Euc2 → ℝ) (hlam_cd : ContDiff ℝ ∞ lam)
    (hlam_lo : ∀ u, ρ ≤ lam u) (hlam_hi : ∀ u, lam u ≤ 1)
    (hlam_bdy : ∀ u ∈ BoundaryS1, lam u = 1)
    (hlam_seam : ∀ j : Fin S.toThickened.genus, ∀ u : Euc2,
      ‖u - punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus → lam u = ρ)
    (j : Fin S.toThickened.genus) :
    Disjoint (range (S.toThickened.basisB j).map)
      (S.thinNormal ρ hρ0 hρ1.le lam hlam_cd hlam_lo hlam_hi hlam_bdy hlam_seam).toThickened.thickening := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ hmem
  rw [S.basisB_eq j p] at hmem
  rcases torusBasisBMap_mem_torus_tb p with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpunc, _⟩, hEq⟩
  dsimp only at hEq
  have hv1 : ‖v.1‖ = 1 := by
    have h2 := (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)).2.2
    rw [← h2, hEq, torusBasisBMap_invV_tb p, norm_rotAngle2D, norm_torusAntiE0]
  rw [← hEq] at hmem
  exact S.thinNormal_exposedShell_notMem ρ hρ0 hρ1.le lam hlam_cd hlam_lo hlam_hi hlam_bdy hlam_seam j
    hpunc (by rw [hv1]; exact hρ1) (by rw [hv1]) hmem

/-- **Linking-Annulus & Factory Meridional Guide Clearance**: for `ρ ≤ 1/2`, the entire
`modelLinkingAnnulus4D α ρ'` image (including `linkAnnMeridCap` and `linkAnnMeridBdry`)
lies in `{‖v‖ ≥ 5/8}`, hence is 100% disjoint from `S.thinNormal`! -/
theorem SmoothModelSurfaceStage4D.thinNormal_linkAnn_disjoint
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ_half : ρ ≤ 1 / 2)
    (lam : Euc2 → ℝ) (hlam_cd : ContDiff ℝ ∞ lam)
    (hlam_lo : ∀ u, ρ ≤ lam u) (hlam_hi : ∀ u, lam u ≤ 1)
    (hlam_bdy : ∀ u ∈ BoundaryS1, lam u = 1)
    (hlam_seam : ∀ j : Fin S.toThickened.genus, ∀ u : Euc2,
      ‖u - punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus → lam u = ρ)
    (j : Fin S.toThickened.genus) {α ρ' : ℝ} (hα : |α| ≤ 1 / 16) (hρ'0 : 0 < ρ') (hρ'32 : ρ' ≤ 1 / 32) :
    Disjoint
      (S.torusMap j '' (modelLinkingAnnulus4D α ρ' ''
        {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
      (S.thinNormal ρ hρ0 (hρ_half.trans (by norm_num)) lam hlam_cd hlam_lo hlam_hi hlam_bdy hlam_seam).toThickened.thickening := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨z, ⟨hu1, hu2, hv⟩, rfl⟩, rfl⟩ hmem
  have htor := modelLinkingAnnulus4D_mem_torus hα hρ'0 hρ'32 hu1 hu2 hv
  have hge := modelLinkingAnnulus4D_normV_ge (α := α) hρ'0 hρ'32 hu1 hu2 hv
  rcases htor with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpunc, _⟩, hEq⟩
  rw [← hEq] at hge hmem
  rw [(torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
    (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)).2.2] at hge
  exact S.thinNormal_exposedShell_notMem ρ hρ0 (hρ_half.trans (by norm_num)) lam hlam_cd
    hlam_lo hlam_hi hlam_bdy hlam_seam j hpunc (by linarith) (mem_closedBall_zero_iff.mp v.2) hmem

end StageThinNormal

/-! ## Part 3 — Smooth Radial Collar Model (`radExpand2D`, `thinCollarModel4D`) -/

section RadialCollarModel

/-- Global `C^∞` radial diffeomorphism of `Euc2` equal to `id` on `{‖u‖ ≤ 1/2}`
and `(5/4) • u` on `{7/8 ≤ ‖u‖ ≤ 1}`, mapping `ClosedD2` onto `closedBall 0 (5/4)`. -/
def radExpand2D (u : Euc2) : Euc2 :=
  (1 + (1 / 4 : ℝ) * Real.smoothTransition (2 * (‖u‖ ^ 2 - 1 / 4))) • u

lemma contDiff_radExpand2D : ContDiff ℝ ∞ radExpand2D := by
  unfold radExpand2D
  have hsq : ContDiff ℝ ∞ (fun u : Euc2 => ‖u‖ ^ 2) := by
    have hEq : (fun u : Euc2 => ‖u‖ ^ 2) = fun u => u 0 ^ 2 + u 1 ^ 2 := funext euc2_norm_sq_expand
    rw [hEq]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
  exact (contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (hsq.sub contDiff_const))))).smul contDiff_id

lemma radExpand2D_eq_self {u : Euc2} (hu : ‖u‖ ≤ 1 / 2) : radExpand2D u = u := by
  have hle : 2 * (‖u‖ ^ 2 - 1 / 4) ≤ 0 := by nlinarith [norm_nonneg u]
  unfold radExpand2D
  rw [Real.smoothTransition.zero_of_nonpos hle]; simp

lemma radExpand2D_eq_five_fourths {u : Euc2} (hu : 7 / 8 ≤ ‖u‖) :
    radExpand2D u = (5 / 4 : ℝ) • u := by
  have hge : 1 ≤ 2 * (‖u‖ ^ 2 - 1 / 4) := by nlinarith [norm_nonneg u]
  unfold radExpand2D
  rw [Real.smoothTransition.one_of_one_le hge]
  norm_num

lemma norm_radExpand2D (u : Euc2) :
    ‖radExpand2D u‖ = (1 + (1 / 4 : ℝ) * Real.smoothTransition (2 * (‖u‖ ^ 2 - 1 / 4))) * ‖u‖ := by
  unfold radExpand2D
  have hpos : 0 < 1 + (1 / 4 : ℝ) * Real.smoothTransition (2 * (‖u‖ ^ 2 - 1 / 4)) := by
    linarith [Real.smoothTransition.nonneg (2 * (‖u‖ ^ 2 - 1 / 4))]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]

lemma radExpand2D_norm_le {u : Euc2} (hu : ‖u‖ ≤ 1) : ‖radExpand2D u‖ ≤ 5 / 4 := by
  rw [norm_radExpand2D]
  have h1 := Real.smoothTransition.le_one (2 * (‖u‖ ^ 2 - 1 / 4))
  have h0 := Real.smoothTransition.nonneg (2 * (‖u‖ ^ 2 - 1 / 4))
  nlinarith [norm_nonneg u]

lemma radExpand2D_norm_lt {u : Euc2} (hu : ‖u‖ < 1) : ‖radExpand2D u‖ < 5 / 4 := by
  rw [norm_radExpand2D]
  have h1 := Real.smoothTransition.le_one (2 * (‖u‖ ^ 2 - 1 / 4))
  have h0 := Real.smoothTransition.nonneg (2 * (‖u‖ ^ 2 - 1 / 4))
  nlinarith [norm_nonneg u]

private lemma radExpand_radial_strictMonoOn :
    StrictMonoOn (fun t : ℝ => (1 + (1 / 4 : ℝ) * Real.smoothTransition (2 * (t ^ 2 - 1 / 4))) * t) (Ici 0) := by
  intro a ha b hb hab
  have ha0 : 0 ≤ a := ha
  have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith
  have hst : Real.smoothTransition (2 * (a ^ 2 - 1 / 4)) ≤
      Real.smoothTransition (2 * (b ^ 2 - 1 / 4)) :=
    Real.smoothTransition.monotone (by linarith)
  have h0a := Real.smoothTransition.nonneg (2 * (a ^ 2 - 1 / 4))
  have h0b := Real.smoothTransition.nonneg (2 * (b ^ 2 - 1 / 4))
  nlinarith

lemma radExpand2D_injective : Function.Injective radExpand2D := by
  intro u v hEq
  have hnorm : ‖radExpand2D u‖ = ‖radExpand2D v‖ := congrArg norm hEq
  rw [norm_radExpand2D, norm_radExpand2D] at hnorm
  have hnu : ‖u‖ = ‖v‖ :=
    radExpand_radial_strictMonoOn.injOn (norm_nonneg u) (norm_nonneg v) hnorm
  have hpos : (1 + (1 / 4 : ℝ) * Real.smoothTransition (2 * (‖u‖ ^ 2 - 1 / 4))) ≠ 0 := by
    linarith [Real.smoothTransition.nonneg (2 * (‖u‖ ^ 2 - 1 / 4))]
  unfold radExpand2D at hEq
  rw [← hnu] at hEq
  exact smul_right_injective Euc2 hpos hEq

private lemma deriv_smoothTransition_nonneg' (t : ℝ) : 0 ≤ deriv Real.smoothTransition t := by
  have hd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
    ((Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).differentiable (by simp) t).hasDerivAt
  have hlim : Tendsto (slope Real.smoothTransition t) (𝓝[>] t) (𝓝 (deriv Real.smoothTransition t)) := by
    have h1 : Tendsto (fun s : ℝ => s - t) (𝓝[>] t) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => mem_Ioi.mpr (sub_pos.mpr hs)⟩
      have hc : ContinuousAt (fun s : ℝ => s - t) t := (continuous_id.sub continuous_const).continuousAt
      have ht : Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 0) := by
        simpa only [ContinuousAt, sub_self] using hc
      exact ht.mono_left nhdsWithin_le_nhds
    exact (hd.tendsto_slope_zero_right.comp h1).congr fun s => by
      change (s - t)⁻¹ • (Real.smoothTransition (t + (s - t)) - Real.smoothTransition t) =
        slope Real.smoothTransition t s
      rw [add_sub_cancel, slope_def_module]
  have hnn : ∀ᶠ s in 𝓝[>] t, 0 ≤ slope Real.smoothTransition t s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (Real.smoothTransition.monotone (le_of_lt hs))) (sub_pos.mpr hs).le
  exact ge_of_tendsto hlim hnn

lemma radExpand2D_bijective_fderiv (u : Euc2) :
    Function.Bijective (fderiv ℝ radExpand2D u) := by
  let α : ℝ := 1 + (1 / 4 : ℝ) * Real.smoothTransition (2 * (‖u‖ ^ 2 - 1 / 4))
  let β : ℝ := (1 / 2 : ℝ) * deriv Real.smoothTransition (2 * (‖u‖ ^ 2 - 1 / 4))
  have hα : 1 ≤ α := by dsimp [α]; linarith [Real.smoothTransition.nonneg (2 * (‖u‖ ^ 2 - 1 / 4))]
  have hβ : 0 ≤ β := mul_nonneg (by norm_num) (deriv_smoothTransition_nonneg' _)
  have hsq_fd : HasFDerivAt (fun x : Euc2 => ‖x‖ ^ 2) ((2 : ℝ) • (innerSL ℝ u)) u := by
    have h := (hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)
    have h' : HasFDerivAt (fun x : Euc2 => ‖x‖ ^ 2)
        (fderivInnerCLM ℝ (u, u) ∘L (ContinuousLinearMap.id ℝ Euc2).prod (ContinuousLinearMap.id ℝ Euc2)) u := by
      simpa only [id_eq, real_inner_self_eq_norm_sq] using h
    refine h'.congr_fderiv ?_
    ext h'; simp [fderivInnerCLM_apply, real_inner_comm]; ring
  have harg_fd : HasFDerivAt (fun x : Euc2 => 2 * (‖x‖ ^ 2 - 1 / 4))
      ((4 : ℝ) • (innerSL ℝ u)) u := by
    have h1 := (hsq_fd.sub_const (1 / 4 : ℝ)).const_mul (2 : ℝ)
    refine h1.congr_fderiv ?_
    ext h'; simp; ring
  have hst_d : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (2 * (‖u‖ ^ 2 - 1 / 4))) (2 * (‖u‖ ^ 2 - 1 / 4)) :=
    ((Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).differentiable (by simp) _).hasDerivAt
  have hlam_fd : HasFDerivAt
      (fun x : Euc2 => 1 + (1 / 4 : ℝ) * Real.smoothTransition (2 * (‖x‖ ^ 2 - 1 / 4)))
      ((2 * β) • (innerSL ℝ u)) u := by
    have h1 := ((hst_d.comp_hasFDerivAt u harg_fd).const_mul (1 / 4 : ℝ)).const_add (1 : ℝ)
    refine h1.congr_fderiv ?_
    ext h'; dsimp [β]; simp; ring
  have hfd : HasFDerivAt radExpand2D
      (α • ContinuousLinearMap.id ℝ Euc2 + ((2 * β) • innerSL ℝ u).smulRight u) u := by
    have h := hlam_fd.smul (hasFDerivAt_id u)
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun h' => ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, id_eq, α]
  rw [hfd.fderiv]
  have hinj : Function.Injective (α • ContinuousLinearMap.id ℝ Euc2 + ((2 * β) • innerSL ℝ u).smulRight u) := by
    intro h₁ h₂ hEq
    have hsub : (α • ContinuousLinearMap.id ℝ Euc2 + ((2 * β) • innerSL ℝ u).smulRight u) (h₁ - h₂) = 0 := by
      rw [map_sub, hEq, sub_self]
    let h := h₁ - h₂
    have hinner : inner ℝ ((α • ContinuousLinearMap.id ℝ Euc2 + ((2 * β) • innerSL ℝ u).smulRight u) h) h = 0 := by
      rw [hsub, inner_zero_left]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      smul_eq_mul] at hinner
    have hge : ‖h‖ ^ 2 ≤ 0 := by
      nlinarith [sq_nonneg (inner ℝ u h), sq_nonneg ‖h‖, hα, hβ]
    have hh0 : h = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg h, hge])
    exact sub_eq_zero.mp hh0
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- 4D lift `(u, v) ↦ (radExpand2D u, v)`. -/
def radExpand4D (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (radExpand2D (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)

lemma contDiff_radExpand4D : ContDiff ℝ ∞ radExpand4D :=
  euc2ProdToEuc4CLM.contDiff.comp
    ((contDiff_radExpand2D.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)

lemma radExpand4D_injective : Function.Injective radExpand4D := by
  intro x y hEq
  have h1 := congrArg (fun w => (euc4ToEuc2Prod w).1) hEq
  have h2 := congrArg (fun w => (euc4ToEuc2Prod w).2) hEq
  simp only [radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
  have hu := radExpand2D_injective h1
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod x, ← euc2ProdToEuc4_euc4ToEuc2Prod y]
  exact congrArg euc2ProdToEuc4 (Prod.ext hu h2)

lemma radExpand4D_bijective_fderiv (z : Euc4) :
    Function.Bijective (fderiv ℝ radExpand4D z) := by
  let L1 : Euc2 →L[ℝ] Euc2 := fderiv ℝ radExpand2D (euc4ToEuc2Prod z).1
  have hL1 : HasFDerivAt radExpand2D L1 (euc4ToEuc2Prod z).1 :=
    (contDiff_radExpand2D.differentiable (by simp) _).hasFDerivAt
  have h1 : HasFDerivAt (radExpand2D ∘ euc4FstCLM) (L1.comp euc4FstCLM) z :=
    hL1.comp z euc4FstCLM.hasFDerivAt
  have hfd : HasFDerivAt radExpand4D
      (euc2ProdToEuc4CLM.comp ((L1.comp euc4FstCLM).prod euc4SndCLM)) z :=
    euc2ProdToEuc4CLM.hasFDerivAt.comp z (h1.prodMk euc4SndCLM.hasFDerivAt)
  rw [hfd.fderiv]
  have hinj : Function.Injective (euc2ProdToEuc4CLM.comp ((L1.comp euc4FstCLM).prod euc4SndCLM)) := by
    intro a b hab
    have h1' := congrArg (fun w => (euc4ToEuc2Prod w).1) hab
    have h2' := congrArg (fun w => (euc4ToEuc2Prod w).2) hab
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (L1 (euc4ToEuc2Prod a).1, (euc4ToEuc2Prod a).2))).1 =
      (euc4ToEuc2Prod (euc2ProdToEuc4 (L1 (euc4ToEuc2Prod b).1, (euc4ToEuc2Prod b).2))).1 at h1'
    change (euc4ToEuc2Prod (euc2ProdToEuc4 (L1 (euc4ToEuc2Prod a).1, (euc4ToEuc2Prod a).2))).2 =
      (euc4ToEuc2Prod (euc2ProdToEuc4 (L1 (euc4ToEuc2Prod b).1, (euc4ToEuc2Prod b).2))).2 at h2'
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1' h2'
    have ha1 : (euc4ToEuc2Prod a).1 = (euc4ToEuc2Prod b).1 := (radExpand2D_bijective_fderiv _).1 h1'
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod a, ← euc2ProdToEuc4_euc4ToEuc2Prod b]
    exact congrArg euc2ProdToEuc4 (Prod.ext ha1 h2')
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma radExpand2D_eq_five_fourths_of_ge {u : Euc2} (hu : 7 / 8 ≤ ‖u‖) :
    radExpand2D u = (5 / 4 : ℝ) • u :=
  radExpand2D_eq_five_fourths hu

lemma norm_le_norm_radExpand2D (u : Euc2) : ‖u‖ ≤ ‖radExpand2D u‖ := by
  rw [norm_radExpand2D]
  nlinarith [Real.smoothTransition.nonneg (2 * (‖u‖ ^ 2 - 1 / 4)), norm_nonneg u]

lemma norm_radExpand2D_le_five_fourths {u : Euc2} (hu : ‖u‖ ≤ 1) :
    ‖radExpand2D u‖ ≤ 5 / 4 :=
  radExpand2D_norm_le hu

lemma norm_radExpand2D_eq_five_fourths_iff {u : Euc2} (hu : ‖u‖ ≤ 1) :
    ‖radExpand2D u‖ = 5 / 4 ↔ ‖u‖ = 1 :=
  ⟨fun h => le_antisymm hu (by
      by_contra hlt; push Not at hlt
      exact ne_of_lt (radExpand2D_norm_lt hlt) h),
   fun h => by
      rw [radExpand2D_eq_five_fourths (by linarith), norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num), h, mul_one]⟩

lemma radExpand4D_eq_self_of_le_half {z : Euc4} (hz : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 2) :
    radExpand4D z = z := by
  unfold radExpand4D
  rw [radExpand2D_eq_self hz, euc2ProdToEuc4_euc4ToEuc2Prod]

/-- Explicit radial normal collar connecting `torusBasis{A,B}Map` (at `‖u‖ = 1`, `‖v‖ = 1`)
to `torusNormalScale ρ ∘ torusBasis{A,B}Map` (at `‖u‖ = 5/4`, `‖v‖ = ρ`), staying strictly in
the exposed shell `{ρ < ‖v‖ < 1}` for `1 < ‖u‖ < 5/4`! -/
def thinCollarModel4D (ρ : ℝ) (side : Bool) (z : Euc4) : Euc4 :=
  let u := (euc4ToEuc2Prod z).1
  let w := (euc4ToEuc2Prod z).2
  let r := 1 - 4 * (1 - ρ) * (‖u‖ - 1)
  let dir := ‖u‖⁻¹ • u
  let cross := rotAngle2D ((1 / 8 : ℝ) * w 0) torusAntiE0
  let v := r • rotAngle2D ((1 / 8 : ℝ) * w 1) (if side then torusAntiE0 else torusBaseE0)
  torusThickMap (if side then cross else dir) (if side then dir else cross) v

/-- Open regular domain of `thinCollarModel4D ρ side` (valid for all `ρ ∈ (0, 1)`). -/
def thinCollarDom (ρ : ℝ) : Set Euc4 :=
  {z : Euc4 | 3 / 4 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 1 + 1 / (4 * (1 - ρ)) ∧
    1 - 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z).1‖ - 1) < 3 / 2 ∧
    |(euc4ToEuc2Prod z).2 0| < 2 ∧ |(euc4ToEuc2Prod z).2 1| < 2}

/-- Explicit `C^∞` left inverse of `thinCollarModel4D ρ side` on its image in `torusThickOpenDom`. -/
def thinCollarModelInv4D (ρ : ℝ) (side : Bool) (y : Euc4) : Euc4 :=
  let dir := if side then torusThickInvPhi y else torusThickInvTheta y
  let cross := if side then torusThickInvTheta y else torusThickInvPhi y
  let v := torusThickInvV y
  let u_norm := 1 + (1 - ‖v‖) / (4 * (1 - ρ))
  euc2ProdToEuc4
    (u_norm • dir,
      WithLp.toLp 2 ![8 * Real.arctan (cross 1 / cross 0), 8 * Real.arctan (v 1 / v 0)])

lemma isOpen_thinCollarDom (ρ : ℝ) : IsOpen (thinCollarDom ρ) := by
  have h0 : Continuous (fun z : Euc4 => (euc4ToEuc2Prod z).2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp euc4SndCLM.continuous
  have h1 : Continuous (fun z : Euc4 => (euc4ToEuc2Prod z).2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp euc4SndCLM.continuous
  have hr : Continuous (fun z : Euc4 => 1 - 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z).1‖ - 1)) :=
    continuous_const.sub (continuous_const.mul (euc4FstCLM.continuous.norm.sub continuous_const))
  exact (isOpen_lt continuous_const euc4FstCLM.continuous.norm).inter
    ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      ((isOpen_lt hr continuous_const).inter
        ((isOpen_lt h0.abs continuous_const).inter (isOpen_lt h1.abs continuous_const))))

lemma thinCollarDom_of_band {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {z : Euc4}
    (hlo : 1 ≤ ‖(euc4ToEuc2Prod z).1‖) (hhi : ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4)
    (hw : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) : z ∈ thinCollarDom ρ := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hlt : (5 / 4 : ℝ) < 1 + 1 / (4 * (1 - ρ)) := by
    have : 1 / (4 : ℝ) < 1 / (4 * (1 - ρ)) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    linarith
  have hw0 : |(euc4ToEuc2Prod z).2 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (0 : Fin 2)).trans hw
  have hw1 : |(euc4ToEuc2Prod z).2 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2)).trans hw
  exact ⟨by linarith, by linarith, by nlinarith, by linarith, by linarith⟩

lemma thinCollarModel4D_at_one (ρ : ℝ) (side : Bool) (p : attachingRegion) :
    thinCollarModel4D ρ side (handleToEuc4 p.1) =
      if side then torusBasisBMap p else torusBasisAMap p := by
  unfold thinCollarModel4D
  have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hp1, sub_self, mul_zero, sub_zero,
    inv_one, one_smul]
  cases side <;> rfl

lemma thinCollarModel4D_at_five_fourths (ρ : ℝ) (side : Bool) (p : attachingRegion) :
    thinCollarModel4D ρ side (euc2ProdToEuc4 ((5 / 4 : ℝ) • p.1.1.1, p.1.2.1)) =
      torusNormalScale ρ (if side then torusBasisBMap p else torusBasisAMap p) := by
  unfold thinCollarModel4D
  have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hn : ‖(5 / 4 : ℝ) • (p.1.1 : Euc2)‖ = 5 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]
  have hr : 1 - 4 * (1 - ρ) * (5 / 4 - 1) = ρ := by ring
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4, hn, hr]
  rw [show (5 / 4 : ℝ)⁻¹ • ((5 / 4 : ℝ) • (p.1.1 : Euc2)) = p.1.1.1 from by rw [smul_smul]; norm_num]
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap]
    rw [torusNormalScale_torusThickMap hp1
      (by rw [norm_rotAngle2D, norm_torusAntiE0]) (by rw [norm_rotAngle2D, norm_torusBaseE0])]
  · simp only [↓reduceIte, torusBasisBMap]
    rw [torusNormalScale_torusThickMap (by rw [norm_rotAngle2D, norm_torusAntiE0])
      hp1 (by rw [norm_rotAngle2D, norm_torusAntiE0])]

lemma thinCollarModel4D_invCoords {ρ : ℝ} (hρ1 : ρ < 1) (side : Bool) {z : Euc4}
    (hz : z ∈ thinCollarDom ρ) :
    let u := (euc4ToEuc2Prod z).1
    let w := (euc4ToEuc2Prod z).2
    let r := 1 - 4 * (1 - ρ) * (‖u‖ - 1)
    let dir := ‖u‖⁻¹ • u
    let cross := rotAngle2D ((1 / 8 : ℝ) * w 0) torusAntiE0
    let v := r • rotAngle2D ((1 / 8 : ℝ) * w 1) (if side then torusAntiE0 else torusBaseE0)
    0 < r ∧ r < 3 / 2 ∧
    thinCollarModel4D ρ side z ∈ torusThickOpenDom ∧
    torusThickInvTheta (thinCollarModel4D ρ side z) = (if side then cross else dir) ∧
    torusThickInvPhi (thinCollarModel4D ρ side z) = (if side then dir else cross) ∧
    torusThickInvV (thinCollarModel4D ρ side z) = v := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  have hr_pos : 0 < 1 - 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z).1‖ - 1) := by
    have hlt : ‖(euc4ToEuc2Prod z).1‖ - 1 < 1 / (4 * (1 - ρ)) := by linarith [hz.2.1]
    have hmul : 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z).1‖ - 1) < 1 := by
      have := (lt_div_iff₀ (by positivity : 0 < 4 * (1 - ρ))).mp hlt
      linarith
    linarith
  have hr_lt : 1 - 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z).1‖ - 1) < 3 / 2 := hz.2.2.1
  have hdir : ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
  have hcross : ‖rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hrotv : ‖rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 1) (if side then torusAntiE0 else torusBaseE0)‖ = 1 := by
    cases side <;> simp [norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0]
  let r := 1 - 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z).1‖ - 1)
  let v := r • rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 1) (if side then torusAntiE0 else torusBaseE0)
  have hvn : ‖v‖ = r := by
    dsimp [v]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, hrotv, mul_one]
  have hv0 : |v 0| < 2 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans_eq hvn).trans_lt (by linarith)
  have hv1 : |v 1| < 2 :=
    ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans_eq hvn).trans_lt (by linarith)
  have hθ1 : ‖if side then rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0) torusAntiE0
      else ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 := by
    cases side
    · exact hdir
    · exact hcross
  have hφ1 : ‖if side then ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1
      else rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0) torusAntiE0‖ = 1 := by
    cases side
    · exact hcross
    · exact hdir
  have hwi := torusThickMap_wide_inv hθ1 hφ1 hv0 hv1
  exact ⟨hr_pos, hr_lt, hwi.1, hwi.2.1, hwi.2.2.1, hwi.2.2.2⟩

lemma thinCollarModel4D_leftInv {ρ : ℝ} (hρ1 : ρ < 1) (side : Bool) {z : Euc4}
    (hz : z ∈ thinCollarDom ρ) :
    thinCollarModelInv4D ρ side (thinCollarModel4D ρ side z) = z := by
  have hi := thinCollarModel4D_invCoords hρ1 side hz
  have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith [hz.1]
  have h1ρ : 0 < 1 - ρ := by linarith
  have hdir_eq : (if side then torusThickInvPhi (thinCollarModel4D ρ side z)
      else torusThickInvTheta (thinCollarModel4D ρ side z)) =
      ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1 := by
    cases side <;> simp [hi.2.2.2.1, hi.2.2.2.2.1]
  have hcross_eq : (if side then torusThickInvTheta (thinCollarModel4D ρ side z)
      else torusThickInvPhi (thinCollarModel4D ρ side z)) =
      rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0) torusAntiE0 := by
    cases side <;> simp [hi.2.2.2.1, hi.2.2.2.2.1]
  have hv_eq := hi.2.2.2.2.2
  have hrotv : ‖rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 1) (if side then torusAntiE0 else torusBaseE0)‖ = 1 := by
    cases side <;> simp [norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0]
  have hvn : ‖torusThickInvV (thinCollarModel4D ρ side z)‖ =
      1 - 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z).1‖ - 1) := by
    rw [hv_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hi.1, hrotv, mul_one]
  have hunorm : 1 + (1 - ‖torusThickInvV (thinCollarModel4D ρ side z)‖) / (4 * (1 - ρ)) =
      ‖(euc4ToEuc2Prod z).1‖ := by
    rw [hvn]; field_simp [h1ρ.ne']; ring
  have hw0_lt : |(1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0| < Real.pi / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    have := hz.2.2.2.1
    linarith [Real.two_le_pi]
  have hw1_lt : |(1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 1| < Real.pi / 2 := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    have := hz.2.2.2.2
    linarith [Real.two_le_pi]
  have harctan0 : 8 * Real.arctan ((rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0) torusAntiE0) 1 /
      (rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0) torusAntiE0) 0) = (euc4ToEuc2Prod z).2 0 := by
    rw [rotAngle2D_torusAntiE0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_div_neg_eq,
      ← Real.tan_eq_sin_div_cos, Real.arctan_tan (by linarith [(abs_lt.mp hw0_lt).1]) (abs_lt.mp hw0_lt).2]
    ring
  have harctan1 : 8 * Real.arctan (torusThickInvV (thinCollarModel4D ρ side z) 1 /
      torusThickInvV (thinCollarModel4D ρ side z) 0) = (euc4ToEuc2Prod z).2 1 := by
    rw [hv_eq]
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, rotAngle2D_torusBaseE0,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_div_mul_left _ _ hi.1.ne', ← Real.tan_eq_sin_div_cos,
        Real.arctan_tan (by linarith [(abs_lt.mp hw1_lt).1]) (abs_lt.mp hw1_lt).2]; ring
    · simp only [↓reduceIte, PiLp.smul_apply, smul_eq_mul, rotAngle2D_torusAntiE0,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_neg, neg_div_neg_eq]
      rw [mul_div_mul_left _ _ hi.1.ne', ← Real.tan_eq_sin_div_cos,
        Real.arctan_tan (by linarith [(abs_lt.mp hw1_lt).1]) (abs_lt.mp hw1_lt).2]; ring
  dsimp only [thinCollarModelInv4D]
  rw [hunorm, hdir_eq, hcross_eq, smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul, harctan0, harctan1]
  have hw_eta : WithLp.toLp 2 ![(euc4ToEuc2Prod z).2 0, (euc4ToEuc2Prod z).2 1] = (euc4ToEuc2Prod z).2 := by
    ext i; fin_cases i <;> simp
  rw [hw_eta, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]

lemma thinCollarModel4D_injOn {ρ : ℝ} (hρ1 : ρ < 1) (side : Bool) :
    Set.InjOn (thinCollarModel4D ρ side) (thinCollarDom ρ) := by
  intro x hx y hy hEq
  have := congrArg (thinCollarModelInv4D ρ side) hEq
  rwa [thinCollarModel4D_leftInv hρ1 side hx, thinCollarModel4D_leftInv hρ1 side hy] at this

lemma thinCollarModel4D_contDiffOn (ρ : ℝ) (side : Bool) :
    ContDiffOn ℝ ∞ (thinCollarModel4D ρ side) (thinCollarDom ρ) := by
  have hnu : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) (thinCollarDom ρ) := fun z hz => by
    have hne : (euc4ToEuc2Prod z).1 ≠ 0 := norm_ne_zero_iff.mp (by linarith [hz.1])
    exact ((contDiffAt_norm ℝ hne).comp z euc4FstCLM.contDiff.contDiffAt).contDiffWithinAt
  have hr : ContDiffOn ℝ ∞ (fun z : Euc4 => 1 - 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z).1‖ - 1)) (thinCollarDom ρ) :=
    contDiffOn_const.sub (contDiffOn_const.mul (hnu.sub contDiffOn_const))
  have hdir : ContDiffOn ℝ ∞ (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1) (thinCollarDom ρ) :=
    (hnu.inv fun z hz => (by linarith [hz.1] : ‖(euc4ToEuc2Prod z).1‖ ≠ 0)).smul euc4FstCLM.contDiff.contDiffOn
  have hw0 : ContDiffOn ℝ ∞ (fun z : Euc4 => (1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0) (thinCollarDom ρ) :=
    contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffOn
  have hw1 : ContDiffOn ℝ ∞ (fun z : Euc4 => (1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 1) (thinCollarDom ρ) :=
    contDiffOn_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp euc4SndCLM.contDiff).contDiffOn
  have hcross : ContDiffOn ℝ ∞ (fun z : Euc4 => rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0) torusAntiE0)
      (thinCollarDom ρ) := by
    simp only [rotAngle2D_torusAntiE0]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => by
      fin_cases i
      · exact (Real.contDiff_cos.comp_contDiffOn hw0).neg
      · exact (Real.contDiff_sin.comp_contDiffOn hw0).neg)
  have hrotv : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 1) (if side then torusAntiE0 else torusBaseE0))
      (thinCollarDom ρ) := by
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte, rotAngle2D_torusBaseE0]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => by
        fin_cases i
        · exact Real.contDiff_cos.comp_contDiffOn hw1
        · exact Real.contDiff_sin.comp_contDiffOn hw1)
    · simp only [↓reduceIte, rotAngle2D_torusAntiE0]
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => by
        fin_cases i
        · exact (Real.contDiff_cos.comp_contDiffOn hw1).neg
        · exact (Real.contDiff_sin.comp_contDiffOn hw1).neg)
  have hv : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      (1 - 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z).1‖ - 1)) •
        rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 1) (if side then torusAntiE0 else torusBaseE0))
      (thinCollarDom ρ) := hr.smul hrotv
  have hθ : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      if side then rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0) torusAntiE0
      else ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1) (thinCollarDom ρ) := by
    cases side
    · exact hdir
    · exact hcross
  have hφ : ContDiffOn ℝ ∞ (fun z : Euc4 =>
      if side then ‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1
      else rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0) torusAntiE0) (thinCollarDom ρ) := by
    cases side
    · exact hcross
    · exact hdir
  have hv0 : ContDiffOn ℝ ∞ (fun z : Euc4 => ((1 - 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z).1‖ - 1)) •
      rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 1) (if side then torusAntiE0 else torusBaseE0)) 0)
      (thinCollarDom ρ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp_contDiffOn hv
  have hv1 : ContDiffOn ℝ ∞ (fun z : Euc4 => ((1 - 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z).1‖ - 1)) •
      rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 1) (if side then torusAntiE0 else torusBaseE0)) 1)
      (thinCollarDom ρ) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hv
  exact contDiff_euc2ProdToEuc4.comp_contDiffOn
    (((contDiffOn_const.add (contDiffOn_const.mul hv0)).smul hθ).prodMk
      ((contDiffOn_const.add (contDiffOn_const.mul hv1)).smul hφ))

lemma thinCollarModel4D_bijective_fderiv {ρ : ℝ} (hρ1 : ρ < 1) (side : Bool)
    {z : Euc4} (hz : z ∈ thinCollarDom ρ) :
    Function.Bijective (fderiv ℝ (thinCollarModel4D ρ side) z) := by
  have hi := thinCollarModel4D_invCoords hρ1 side hz
  set y := thinCollarModel4D ρ side z
  have hy : y ∈ torusThickOpenDom := hi.2.2.1
  have hinv_at : ContDiffAt ℝ ∞ (fun w => (torusThickInvTheta w, torusThickInvPhi w, torusThickInvV w)) y :=
    contDiffOn_torusThickInv.contDiffAt (isOpen_torusThickOpenDom.mem_nhds hy)
  have hθ_at : ContDiffAt ℝ ∞ torusThickInvTheta y := contDiffAt_fst.comp y hinv_at
  have hφ_at : ContDiffAt ℝ ∞ torusThickInvPhi y := (contDiffAt_fst.comp _ contDiffAt_snd).comp y hinv_at
  have hv_at : ContDiffAt ℝ ∞ torusThickInvV y := (contDiffAt_snd.comp _ contDiffAt_snd).comp y hinv_at
  have hdir_at : ContDiffAt ℝ ∞ (fun w => if side then torusThickInvPhi w else torusThickInvTheta w) y := by
    cases side
    · simpa using hθ_at
    · simpa using hφ_at
  have hcross_at : ContDiffAt ℝ ∞ (fun w => if side then torusThickInvTheta w else torusThickInvPhi w) y := by
    cases side
    · simpa using hφ_at
    · simpa using hθ_at
  have hv_ne0 : torusThickInvV y ≠ 0 := by
    have hrotv : ‖rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 1) (if side then torusAntiE0 else torusBaseE0)‖ = 1 := by
      cases side <;> simp [norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0]
    have hvn : ‖torusThickInvV y‖ = 1 - 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z).1‖ - 1) := by
      rw [hi.2.2.2.2.2, norm_smul, Real.norm_eq_abs, abs_of_pos hi.1, hrotv, mul_one]
    exact norm_ne_zero_iff.mp (by rw [hvn]; exact hi.1.ne')
  have hcross0_ne0 : (if side then torusThickInvTheta y else torusThickInvPhi y) 0 ≠ 0 := by
    have hEq : (if side then torusThickInvTheta y else torusThickInvPhi y) =
        rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0) torusAntiE0 := by
      cases side <;> simp [y, hi.2.2.2.1, hi.2.2.2.2.1]
    rw [hEq, rotAngle2D_torusAntiE0]; simp only [Matrix.cons_val_zero]
    have hw0_lt : |(1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num)]; linarith [hz.2.2.2.1, Real.two_le_pi]
    have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hw0_lt).1], (abs_lt.mp hw0_lt).2⟩
    linarith
  have hv0_ne0 : torusThickInvV y 0 ≠ 0 := by
    rw [hi.2.2.2.2.2]
    have hw1_lt : |(1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 1| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos (by norm_num)]; linarith [hz.2.2.2.2, Real.two_le_pi]
    have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hw1_lt).1], (abs_lt.mp hw1_lt).2⟩
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, rotAngle2D_torusBaseE0,
        Matrix.cons_val_zero]
      exact mul_ne_zero hi.1.ne' hc.ne'
    · simp only [↓reduceIte, PiLp.smul_apply, smul_eq_mul, rotAngle2D_torusAntiE0,
        Matrix.cons_val_zero, mul_neg, neg_ne_zero]
      exact mul_ne_zero hi.1.ne' hc.ne'
  have hinv_cd : ContDiffAt ℝ ∞ (thinCollarModelInv4D ρ side) y := by
    unfold thinCollarModelInv4D
    have hnorm_v : ContDiffAt ℝ ∞ (fun w => ‖torusThickInvV w‖) y :=
      (contDiffAt_norm ℝ hv_ne0).comp y hv_at
    have hunorm : ContDiffAt ℝ ∞ (fun w => 1 + (1 - ‖torusThickInvV w‖) / (4 * (1 - ρ))) y :=
      contDiffAt_const.add ((contDiffAt_const.sub hnorm_v).div_const _)
    have hc0 : ContDiffAt ℝ ∞ (fun w => (if side then torusThickInvTheta w else torusThickInvPhi w) 0) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp y hcross_at
    have hc1 : ContDiffAt ℝ ∞ (fun w => (if side then torusThickInvTheta w else torusThickInvPhi w) 1) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp y hcross_at
    have hv0 : ContDiffAt ℝ ∞ (fun w => torusThickInvV w 0) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt.comp y hv_at
    have hv1 : ContDiffAt ℝ ∞ (fun w => torusThickInvV w 1) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt.comp y hv_at
    have ha0 : ContDiffAt ℝ ∞ (fun w => 8 * Real.arctan ((if side then torusThickInvTheta w else torusThickInvPhi w) 1 /
        (if side then torusThickInvTheta w else torusThickInvPhi w) 0)) y :=
      contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp y (hc1.div hc0 hcross0_ne0))
    have ha1 : ContDiffAt ℝ ∞ (fun w => 8 * Real.arctan (torusThickInvV w 1 / torusThickInvV w 0)) y :=
      contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp y (hv1.div hv0 hv0_ne0))
    have hpi : ContDiffAt ℝ ∞ (fun w : Euc4 => WithLp.toLp 2
        ![8 * Real.arctan ((if side then torusThickInvTheta w else torusThickInvPhi w) 1 /
            (if side then torusThickInvTheta w else torusThickInvPhi w) 0),
          8 * Real.arctan (torusThickInvV w 1 / torusThickInvV w 0)]) y := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp y (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact ha0
      · exact ha1
    exact euc2ProdToEuc4CLM.contDiff.contDiffAt.comp y ((hunorm.smul hdir_at).prodMk hpi)
  have h1 := ((thinCollarModel4D_contDiffOn ρ side).contDiffAt ((isOpen_thinCollarDom ρ).mem_nhds hz)).differentiableAt (by simp)
  have h2 := hinv_cd.differentiableAt (by simp)
  have hcomp : fderiv ℝ (thinCollarModelInv4D ρ side) y ∘L fderiv ℝ (thinCollarModel4D ρ side) z =
      ContinuousLinearMap.id ℝ Euc4 := by
    rw [← fderiv_comp z h2 h1]
    have hev : (thinCollarModelInv4D ρ side ∘ thinCollarModel4D ρ side) =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem ((isOpen_thinCollarDom ρ).mem_nhds hz) fun w hw =>
        thinCollarModel4D_leftInv hρ1 side hw
    rw [hev.fderiv_eq, fderiv_id]
  have hinj : Function.Injective (fderiv ℝ (thinCollarModel4D ρ side) z) := fun a b hab => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [← ha, hab, hb]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma thinCollarModel4D_mem_torus {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (side : Bool) {z : Euc4}
    (hlo : 1 ≤ ‖(euc4ToEuc2Prod z).1‖) (hhi : ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4)
    (hw : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    thinCollarModel4D ρ side z ∈ modelPuncturedTorus4D := by
  have hz := thinCollarDom_of_band hρ0 hρ1 hlo hhi hw
  have hi := thinCollarModel4D_invCoords hρ1 side hz
  have hu_pos : 0 < ‖(euc4ToEuc2Prod z).1‖ := by linarith
  have hdir1 : ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos, inv_mul_cancel₀ hu_pos.ne']
  have hcross1 : ‖rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hr_bounds : ρ ≤ 1 - 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z).1‖ - 1) ∧
      1 - 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z).1‖ - 1) ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hrotv : ‖rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 1) (if side then torusAntiE0 else torusBaseE0)‖ = 1 := by
    cases side <;> simp [norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0]
  have hvn : ‖(1 - 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z).1‖ - 1)) •
      rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 1) (if side then torusAntiE0 else torusBaseE0)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hi.1, hrotv, mul_one]; exact hr_bounds.2
  have hcos : (1 / 2 : ℝ) ≤ Real.cos ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0) := by
    have hw0 : |(1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num)]
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (0 : Fin 2)).trans hw
      linarith
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0)
    rw [← sq_abs] at h1; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0)]
  have hdist_cross : (1 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0) torusAntiE0 - torusBaseE0‖ := by
    have hc0 : (rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0) torusAntiE0 - torusBaseE0) 0 ≤ -(3 / 2) := by
      simp [rotAngle2D_torusAntiE0, torusBaseE0]; linarith
    have hn := PiLp.norm_apply_le (rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0) torusAntiE0 - torusBaseE0) (0 : Fin 2)
    rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)] at hn; linarith
  cases side
  · refine ⟨((⟨‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1, mem_sphere_zero_iff_norm.mpr hdir1⟩,
      ⟨rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0) torusAntiE0, mem_sphere_zero_iff_norm.mpr hcross1⟩),
      ⟨_, mem_closedBall_zero_iff.mpr hvn⟩), ⟨?_, mem_univ _⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ _ + _
    nlinarith [sq_nonneg ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1 - torusBaseE0‖, hdist_cross]
  · refine ⟨((⟨rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0) torusAntiE0, mem_sphere_zero_iff_norm.mpr hcross1⟩,
      ⟨‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1, mem_sphere_zero_iff_norm.mpr hdir1⟩),
      ⟨_, mem_closedBall_zero_iff.mpr hvn⟩), ⟨?_, mem_univ _⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ _ + _
    nlinarith [sq_nonneg ‖‖(euc4ToEuc2Prod z).1‖⁻¹ • (euc4ToEuc2Prod z).1 - torusBaseE0‖, hdist_cross]

lemma thinCollarModel4D_normV_gt_of_lt {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (side : Bool) {z : Euc4}
    (hlo : 1 ≤ ‖(euc4ToEuc2Prod z).1‖) (hhi : ‖(euc4ToEuc2Prod z).1‖ < 5 / 4)
    (hw : ‖(euc4ToEuc2Prod z).2‖ ≤ 1) :
    ρ < ‖torusThickInvV (thinCollarModel4D ρ side z)‖ := by
  have hz := thinCollarDom_of_band hρ0 hρ1 hlo hhi.le hw
  have hi := thinCollarModel4D_invCoords hρ1 side hz
  have hrotv : ‖rotAngle2D ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 1) (if side then torusAntiE0 else torusBaseE0)‖ = 1 := by
    cases side <;> simp [norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0]
  rw [hi.2.2.2.2.2, norm_smul, Real.norm_eq_abs, abs_of_pos hi.1, hrotv, mul_one]
  nlinarith

/-- The `A`-side and `B`-side radial collars are strictly disjoint because their normal fibers
lie in antipodal cones around `+e₀` and `-e₀`! -/
lemma thinCollarModel4D_AB_disjoint {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Disjoint
      (thinCollarModel4D ρ false '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
      (thinCollarModel4D ρ true '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
  rw [Set.disjoint_left]
  rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
  have h1 := thinCollarModel4D_invCoords hρ1 false (thinCollarDom_of_band hρ0 hρ1 hz₁.1 hz₁.2.1 hz₁.2.2)
  have h2 := thinCollarModel4D_invCoords hρ1 true (thinCollarDom_of_band hρ0 hρ1 hz₂.1 hz₂.2.1 hz₂.2.2)
  have hvEq := congrArg (fun w => (torusThickInvV w) 0) hEq
  rw [h1.2.2.2.2.2, h2.2.2.2.2.2] at hvEq
  simp only [Bool.false_eq_true, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
    rotAngle2D_torusBaseE0, rotAngle2D_torusAntiE0, Matrix.cons_val_zero] at hvEq
  have hcos1 : 0 < Real.cos ((1 / 8 : ℝ) * (euc4ToEuc2Prod z₁).2 1) := by
    have hw : |(1 / 8 : ℝ) * (euc4ToEuc2Prod z₁).2 1| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num)]
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z₁).2 (1 : Fin 2)).trans hz₁.2.2
      linarith
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hw).1, Real.two_le_pi],
      by linarith [(abs_le.mp hw).2, Real.two_le_pi]⟩
  have hcos2 : 0 < Real.cos ((1 / 8 : ℝ) * (euc4ToEuc2Prod z₂).2 1) := by
    have hw : |(1 / 8 : ℝ) * (euc4ToEuc2Prod z₂).2 1| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (by norm_num)]
      have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z₂).2 (1 : Fin 2)).trans hz₂.2.2
      linarith
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hw).1, Real.two_le_pi],
      by linarith [(abs_le.mp hw).2, Real.two_le_pi]⟩
  have hp1 : 0 < (1 - 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z₁).1‖ - 1)) *
      Real.cos ((1 / 8 : ℝ) * (euc4ToEuc2Prod z₁).2 1) := mul_pos h1.1 hcos1
  have hp2 : 0 < (1 - 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z₂).1‖ - 1)) *
      Real.cos ((1 / 8 : ℝ) * (euc4ToEuc2Prod z₂).2 1) := mul_pos h2.1 hcos2
  linarith

/-- The closed radial collar band `{1 ≤ ‖u‖ ≤ 5/4, ‖w‖ ≤ 1}` in `Euc4`. -/
def thinCollarBand : Set Euc4 :=
  {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 4 ∧
    ‖(euc4ToEuc2Prod z).2‖ ≤ 1}

lemma isCompact_thinCollarBand : IsCompact thinCollarBand := by
  have hcl : IsClosed thinCollarBand :=
    (isClosed_le continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
      ((isClosed_le (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
        (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
  have hbd : Bornology.IsBounded thinCollarBand :=
    (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 3)).subset fun z hz => by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
      nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2,
        hz.2.1, hz.2.2]
  exact Metric.isCompact_of_isClosed_isBounded hcl hbd

/-- Compact uniform linking-annulus shell inside `modelPuncturedTorus4D` that contains
`modelLinkingAnnulus4D α ρ' (mobiusPants4D (handleToEuc4 p.1))` for ALL valid `(α, ρ', p)`
and is strictly disjoint from BOTH `A`-side and `B`-side radial collars for ALL `ρ ∈ (0, 1)`. -/
def modelLinkAnnShell4D : Set Euc4 :=
  {w ∈ modelPuncturedTorus4D |
    5 / 8 ≤ ‖torusThickInvV w‖ ∧
    (torusThickInvV w) 0 ≤ (1 / 4 : ℝ) * ‖torusThickInvV w‖ ∧
    (13 / 100 ≤ |(torusThickInvTheta w) 1| ∨
      (1 / 4 : ℝ) * ‖torusThickInvV w‖ ≤ |(torusThickInvV w) 1|)}

lemma isCompact_modelLinkAnnShell4D : IsCompact modelLinkAnnShell4D := by
  have hsub_dom : modelPuncturedTorus4D ⊆ torusThickOpenDom := modelPuncturedTorus4D_subset_openDom
  have hcV : ContinuousOn torusThickInvV modelPuncturedTorus4D :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.mono hsub_dom
  have hcT : ContinuousOn torusThickInvTheta modelPuncturedTorus4D :=
    (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn.mono hsub_dom
  have hcV0 : ContinuousOn (fun w => (torusThickInvV w) 0) modelPuncturedTorus4D :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hcV
  have hcV1 : ContinuousOn (fun w => |(torusThickInvV w) 1|) modelPuncturedTorus4D :=
    continuous_abs.comp_continuousOn
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hcV)
  have hcT1 : ContinuousOn (fun w => |(torusThickInvTheta w) 1|) modelPuncturedTorus4D :=
    continuous_abs.comp_continuousOn
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hcT)
  have hcVn : ContinuousOn (fun w => ‖torusThickInvV w‖) modelPuncturedTorus4D :=
    continuous_norm.comp_continuousOn hcV
  have hcl_T : IsClosed modelPuncturedTorus4D := isCompact_modelPuncturedTorus4D_tb.isClosed
  have hcl_sub : IsClosed modelLinkAnnShell4D := by
    have h1 : IsClosed (modelPuncturedTorus4D ∩ (fun w => ‖torusThickInvV w‖) ⁻¹' Ici (5 / 8 : ℝ)) :=
      hcVn.preimage_isClosed_of_isClosed hcl_T isClosed_Ici
    have h2 : IsClosed (modelPuncturedTorus4D ∩
        (fun w => (torusThickInvV w) 0 - (1 / 4 : ℝ) * ‖torusThickInvV w‖) ⁻¹' Iic (0 : ℝ)) :=
      (hcV0.sub (continuousOn_const.mul hcVn)).preimage_isClosed_of_isClosed hcl_T isClosed_Iic
    have h3a : IsClosed (modelPuncturedTorus4D ∩
        (fun w => |(torusThickInvTheta w) 1|) ⁻¹' Ici (13 / 100 : ℝ)) :=
      hcT1.preimage_isClosed_of_isClosed hcl_T isClosed_Ici
    have h3b : IsClosed (modelPuncturedTorus4D ∩
        (fun w => (1 / 4 : ℝ) * ‖torusThickInvV w‖ - |(torusThickInvV w) 1|) ⁻¹' Iic (0 : ℝ)) :=
      ((continuousOn_const.mul hcVn).sub hcV1).preimage_isClosed_of_isClosed hcl_T isClosed_Iic
    have hEq : modelLinkAnnShell4D =
        (modelPuncturedTorus4D ∩ (fun w => ‖torusThickInvV w‖) ⁻¹' Ici (5 / 8 : ℝ)) ∩
        (modelPuncturedTorus4D ∩ (fun w => (torusThickInvV w) 0 - (1 / 4 : ℝ) * ‖torusThickInvV w‖) ⁻¹' Iic (0 : ℝ)) ∩
        ((modelPuncturedTorus4D ∩ (fun w => |(torusThickInvTheta w) 1|) ⁻¹' Ici (13 / 100 : ℝ)) ∪
          (modelPuncturedTorus4D ∩ (fun w => (1 / 4 : ℝ) * ‖torusThickInvV w‖ - |(torusThickInvV w) 1|) ⁻¹' Iic (0 : ℝ))) := by
      ext w; simp only [modelLinkAnnShell4D, mem_ofPred_eq, mem_inter_iff, mem_union,
        mem_preimage, mem_Ici, mem_Iic, sub_nonpos]
      tauto
    rw [hEq]
    exact (h1.inter h2).inter (h3a.union h3b)
  exact isCompact_modelPuncturedTorus4D_tb.of_isClosed_subset hcl_sub fun _ hw => hw.1

lemma modelLinkAnnShell4D_disjoint_thinCollarModel4D {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (side : Bool) :
    Disjoint modelLinkAnnShell4D (thinCollarModel4D ρ side '' thinCollarBand) := by
  rw [Set.disjoint_left]
  rintro _ hw ⟨z, hz, rfl⟩
  have hdom := thinCollarDom_of_band hρ0 hρ1 hz.1 hz.2.1 hz.2.2
  have hi := thinCollarModel4D_invCoords hρ1 side hdom
  have hw0 : |(1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 0| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (0 : Fin 2)).trans hz.2.2
    linarith
  have hw1 : |(1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 1| ≤ 1 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod z).2 (1 : Fin 2)).trans hz.2.2
    linarith
  have hrpos : 0 < 1 - 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z).1‖ - 1) := hi.1
  have hvnorm : ‖torusThickInvV (thinCollarModel4D ρ side z)‖ =
      1 - 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z).1‖ - 1) := by
    rw [hi.2.2.2.2.2, norm_smul, Real.norm_eq_abs, abs_of_pos hrpos]
    cases side <;> simp [norm_rotAngle2D, norm_torusBaseE0, norm_torusAntiE0]
  cases side
  · have hv0 : (torusThickInvV (thinCollarModel4D ρ false z)) 0 =
        (1 - 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z).1‖ - 1)) *
          Real.cos ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 1) := by
      rw [hi.2.2.2.2.2]; simp [rotAngle2D_torusBaseE0]
    have hcos : (1 / 2 : ℝ) ≤ Real.cos ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 1) := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 1)
      rw [← sq_abs] at h1; nlinarith [abs_nonneg ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 1)]
    have hbd := hw.2.2.1
    rw [hv0, hvnorm] at hbd
    nlinarith
  · have hθ1 : |(torusThickInvTheta (thinCollarModel4D ρ true z)) 1| ≤ 1 / 8 := by
      rw [hi.2.2.2.1]
      simp only [↓reduceIte, rotAngle2D_torusAntiE0, Matrix.cons_val_one, Matrix.cons_val_zero,
        abs_neg]
      exact (Real.abs_sin_le_abs).trans hw0
    have hv1 : |(torusThickInvV (thinCollarModel4D ρ true z)) 1| ≤
        (1 / 8 : ℝ) * (1 - 4 * (1 - ρ) * (‖(euc4ToEuc2Prod z).1‖ - 1)) := by
      rw [hi.2.2.2.2.2]
      simp only [↓reduceIte, PiLp.smul_apply, smul_eq_mul, rotAngle2D_torusAntiE0,
        Matrix.cons_val_one, Matrix.cons_val_zero, abs_mul, abs_neg, abs_of_pos hrpos]
      have hsin : |Real.sin ((1 / 8 : ℝ) * (euc4ToEuc2Prod z).2 1)| ≤ 1 / 8 :=
        (Real.abs_sin_le_abs).trans hw1
      nlinarith
    rcases hw.2.2.2 with hT | hV
    · linarith
    · rw [hvnorm] at hV; nlinarith

set_option maxHeartbeats 600000 in
lemma modelLinkingAnnulus4D_mobius_mem_shell
    {α ρ' : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 16) (hρ'0 : 0 < ρ') (hρ' : ρ' ≤ Real.sin α / 4)
    (p : attachingRegion) :
    modelLinkingAnnulus4D α ρ' (mobiusPants4D (handleToEuc4 p.1)) ∈ modelLinkAnnShell4D := by
  have hsin_le : Real.sin α ≤ 1 / 16 := (Real.sin_le hα0.le).trans hα
  have hρ32 : ρ' ≤ 1 / 32 := by linarith
  have hαabs : |α| ≤ 1 / 16 := by rwa [abs_of_pos hα0]
  have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hv1 : ‖(p.1.2 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
  have hmp : mobiusPants2D p.1.1.1 = torusAntiE0 + (1 / 4 : ℝ) • flipV2 p.1.1.1 :=
    mobiusPants2D_on_unit_circle hp1
  let u : Euc2 := mobiusPants2D p.1.1.1
  let v : Euc2 := p.1.2.1
  have hu_coord : u 0 = -1 + (1 / 4 : ℝ) * p.1.1.1 0 ∧ u 1 = -((1 / 4 : ℝ) * p.1.1.1 1) := by
    constructor <;> (dsimp [u]; rw [hmp]; simp [torusAntiE0, flipV2])
  have hxy_sq : (p.1.1.1 0) ^ 2 + (p.1.1.1 1) ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) hp1
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hu_sq : ‖u‖ ^ 2 = 17 / 16 - (1 / 2 : ℝ) * p.1.1.1 0 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, hu_coord.1, hu_coord.2]
    nlinarith [hxy_sq]
  have hu_bounds : 3 / 4 ≤ ‖u‖ ∧ ‖u‖ ≤ 5 / 4 := by
    have hx : -1 ≤ p.1.1.1 0 ∧ p.1.1.1 0 ≤ 1 :=
      abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.1.1 (0 : Fin 2)).trans hp1.le)
    constructor <;> nlinarith [norm_nonneg u, hu_sq, hx.1, hx.2]
  have hmem_z : 1 / 2 ≤ ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p.1))).1‖ ∧
      ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p.1))).1‖ ≤ 3 / 2 ∧
      ‖(euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p.1))).2‖ ≤ 1 := by
    simp only [mobiusPants4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨by linarith [hu_bounds.1], by linarith [hu_bounds.2], hv1⟩
  have htor : modelLinkingAnnulus4D α ρ' (mobiusPants4D (handleToEuc4 p.1)) ∈ modelPuncturedTorus4D :=
    modelLinkingAnnulus4D_mem_torus hαabs hρ'0 hρ32 hmem_z.1 hmem_z.2.1 hmem_z.2.2
  have hru_pos : 0 < ‖u‖ := by linarith [hu_bounds.1]
  let s : ℝ := 2 * (‖u‖ - 1)
  have hs : -1 / 2 ≤ s ∧ s ≤ 1 / 2 := ⟨by dsimp [s]; linarith [hu_bounds.1], by dsimp [s]; linarith [hu_bounds.2]⟩
  have hv0_abs : |v 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans hv1
  have hv1_abs : |v 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans hv1
  let rad : ℝ := 1 - (1 / 4 : ℝ) * (1 - s ^ 2) * (1 + (1 / 2 : ℝ) * ρ' * v 1)
  have hrad_ge : 5 / 8 ≤ rad := by
    have h1a : 0 ≤ 1 - s ^ 2 := by nlinarith only [hs.1, hs.2]
    have h1b : 1 - s ^ 2 ≤ 1 := by nlinarith only [sq_nonneg s]
    have hrv : |ρ' * v 1| ≤ 1 / 32 := by
      rw [abs_mul, abs_of_pos hρ'0]; nlinarith only [hρ'0, hρ32, hv1_abs, abs_nonneg (v 1)]
    have hfac : 1 + (1 / 2 : ℝ) * ρ' * v 1 ≤ 3 / 2 := by linarith only [(abs_le.mp hrv).2]
    have hprod : (1 - s ^ 2) * (1 + (1 / 2 : ℝ) * ρ' * v 1) ≤ 3 / 2 := by nlinarith only [h1a, h1b, hfac]
    change 5 / 8 ≤ 1 - (1 / 4 : ℝ) * (1 - s ^ 2) * (1 + (1 / 2 : ℝ) * ρ' * v 1)
    linarith only [hprod]
  have hrad_le : rad ≤ 1 := by
    have h1a : 0 ≤ 1 - s ^ 2 := by nlinarith only [hs.1, hs.2]
    have hrv : |ρ' * v 1| ≤ 1 / 32 := by
      rw [abs_mul, abs_of_pos hρ'0]; nlinarith only [hρ'0, hρ32, hv1_abs, abs_nonneg (v 1)]
    have hfac : 0 ≤ 1 + (1 / 2 : ℝ) * ρ' * v 1 := by linarith only [(abs_le.mp hrv).1]
    have hprod : 0 ≤ (1 - s ^ 2) * (1 + (1 / 2 : ℝ) * ρ' * v 1) := mul_nonneg h1a hfac
    change 1 - (1 / 4 : ℝ) * (1 - s ^ 2) * (1 + (1 / 2 : ℝ) * ρ' * v 1) ≤ 1
    linarith only [hprod]
  let ψ : ℝ := Real.pi * (1 - s) - (1 / 8 : ℝ) * ρ' * v 0
  have hinv := torusThickInv_leftInverse
    (θ := ‖u‖⁻¹ • u) (φ := rotAngle2D ((1 / 8 : ℝ) * s * (Real.sin α + ρ' * v 1)) torusAntiE0)
    (v := rad • rotAngle2D ψ torusBaseE0)
    (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hru_pos, inv_mul_cancel₀ hru_pos.ne'])
    (by rw [norm_rotAngle2D, norm_torusAntiE0])
    (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), norm_rotAngle2D, norm_torusBaseE0, mul_one]; exact hrad_le)
  have hEqM : modelLinkingAnnulus4D α ρ' (mobiusPants4D (handleToEuc4 p.1)) =
      torusThickMap (‖u‖⁻¹ • u) (rotAngle2D ((1 / 8 : ℝ) * s * (Real.sin α + ρ' * v 1)) torusAntiE0)
        (rad • rotAngle2D ψ torusBaseE0) := by
    unfold modelLinkingAnnulus4D
    have h1 : (euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p.1))).1 = u := by
      simp [mobiusPants4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, u]
    have h2 : (euc4ToEuc2Prod (mobiusPants4D (handleToEuc4 p.1))).2 = v := by
      simp [mobiusPants4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v]
    dsimp only; rw [h1, h2]
  have hInvT : torusThickInvTheta (modelLinkingAnnulus4D α ρ' (mobiusPants4D (handleToEuc4 p.1))) = ‖u‖⁻¹ • u := by
    rw [hEqM]; exact hinv.1
  have hInvV : torusThickInvV (modelLinkingAnnulus4D α ρ' (mobiusPants4D (handleToEuc4 p.1))) =
      rad • rotAngle2D ψ torusBaseE0 := by
    rw [hEqM]; exact hinv.2.2
  have hVnorm : ‖torusThickInvV (modelLinkingAnnulus4D α ρ' (mobiusPants4D (handleToEuc4 p.1)))‖ = rad := by
    rw [hInvV, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), norm_rotAngle2D, norm_torusBaseE0, mul_one]
  have herr_abs : |(1 / 8 : ℝ) * ρ' * v 0| ≤ 1 / 256 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos hρ'0]
    nlinarith [abs_nonneg (v 0)]
  refine ⟨htor, by rw [hVnorm]; exact hrad_ge, ?_, ?_⟩
  · -- `v_0 ≤ (1/4) * ‖v‖`, i.e. `cos ψ ≤ 1/4`
    rw [hVnorm, hInvV]
    simp only [PiLp.smul_apply, smul_eq_mul, rotAngle2D_torusBaseE0, Matrix.cons_val_zero]
    have hcos_le : Real.cos ψ ≤ 1 / 4 := by
      let δ : ℝ := Real.pi * s + (1 / 8 : ℝ) * ρ' * v 0
      have hψ_eq : ψ = Real.pi - δ := by dsimp [ψ, δ]; ring
      rw [hψ_eq, Real.cos_pi_sub]
      have hδ_le : |δ| ≤ Real.pi / 2 + 1 / 256 := by
        have h1 : |Real.pi * s| ≤ Real.pi / 2 := by
          rw [abs_mul, abs_of_pos Real.pi_pos]
          have : |s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [hs.1], hs.2⟩
          nlinarith only [Real.pi_pos, this]
        exact (abs_add_le _ _).trans (by linarith)
      by_cases hδ_in : |δ| ≤ Real.pi / 2
      · have hnn : 0 ≤ Real.cos δ := Real.cos_nonneg_of_mem_Icc (abs_le.mp hδ_in)
        linarith
      · push Not at hδ_in
        have hdiff : |δ| - Real.pi / 2 ≤ 1 / 256 := by linarith
        have hcos_eq : Real.cos δ = -Real.sin (|δ| - Real.pi / 2) := by
          rw [← Real.cos_abs δ, Real.sin_sub_pi_div_two |δ|, neg_neg]
        rw [hcos_eq, neg_neg]
        have hsin_le' : Real.sin (|δ| - Real.pi / 2) ≤ 1 / 256 :=
          (Real.sin_le (by linarith)).trans hdiff
        linarith
    nlinarith
  · -- Either `|θ_1| ≥ 13/100` or `|v_1| ≥ (1/4) * ‖v‖`
    by_cases hy : 2 / 3 ≤ |p.1.1.1 1|
    · left
      rw [hInvT]
      simp only [PiLp.smul_apply, smul_eq_mul, hu_coord.2, abs_mul, abs_neg,
        abs_inv, abs_of_pos hru_pos, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      have hinv_ge : (4 / 5 : ℝ) ≤ ‖u‖⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) hru_pos]; linarith [hu_bounds.2]
      nlinarith only [hy, hinv_ge]
    · right
      push Not at hy
      have hrad_pos : 0 < rad := by linarith only [hrad_ge]
      rw [hVnorm, hInvV]
      simp only [PiLp.smul_apply, smul_eq_mul, rotAngle2D_torusBaseE0, Matrix.cons_val_one,
        Matrix.cons_val_zero, abs_mul, abs_of_pos hrad_pos]
      have hx_gt : 7 / 10 < |p.1.1.1 0| := by
        have hy2 : (p.1.1.1 1) ^ 2 < 4 / 9 := by nlinarith only [hy, sq_abs (p.1.1.1 1), abs_nonneg (p.1.1.1 1)]
        have hx2 : 49 / 100 < (p.1.1.1 0) ^ 2 := by linarith only [hxy_sq, hy2]
        nlinarith only [hx2, sq_abs (p.1.1.1 0), abs_nonneg (p.1.1.1 0)]
      have hs_gt : 1 / 4 < |s| := by
        rcases le_or_gt 0 (p.1.1.1 0) with hx0 | hx0
        · rw [abs_of_nonneg hx0] at hx_gt
          have hu2_lt : ‖u‖ ^ 2 < (7 / 8 : ℝ) ^ 2 := by rw [hu_sq]; linarith only [hx_gt]
          have hu_lt : ‖u‖ < 7 / 8 := by nlinarith only [norm_nonneg u, hu2_lt]
          have hs_lt : s < -(1 / 4 : ℝ) := by change 2 * (‖u‖ - 1) < -(1 / 4 : ℝ); linarith only [hu_lt]
          rw [abs_of_neg (by linarith only [hs_lt])]; linarith only [hs_lt]
        · rw [abs_of_neg hx0] at hx_gt
          have hu2_gt : (9 / 8 : ℝ) ^ 2 < ‖u‖ ^ 2 := by rw [hu_sq]; linarith only [hx_gt]
          have hu_gt : 9 / 8 < ‖u‖ := by nlinarith only [norm_nonneg u, hu2_gt]
          have hs_gt' : 1 / 4 < s := by change (1 / 4 : ℝ) < 2 * (‖u‖ - 1); linarith only [hu_gt]
          rw [abs_of_pos (by linarith only [hs_gt'])]; linarith only [hs_gt']
      let δ : ℝ := Real.pi * s + (1 / 8 : ℝ) * ρ' * v 0
      have hψ_eq : ψ = Real.pi - δ := by dsimp [ψ, δ]; ring
      have hsin_eq : |Real.sin ψ| = Real.sin |δ| := by
        rw [hψ_eq, Real.sin_pi_sub]
        rcases le_or_gt 0 δ with hδ0 | hδ0
        · rw [abs_of_nonneg hδ0, abs_of_nonneg]
          apply Real.sin_nonneg_of_nonneg_of_le_pi hδ0
          have h1 : Real.pi * s ≤ Real.pi / 2 := by nlinarith only [Real.pi_pos, hs.2]
          change Real.pi * s + (1 / 8 : ℝ) * ρ' * v 0 ≤ Real.pi
          linarith only [h1, (abs_le.mp herr_abs).2, Real.two_le_pi]
        · rw [abs_of_neg hδ0, Real.sin_neg, abs_of_nonpos]
          have h1 : -(Real.pi / 2) ≤ Real.pi * s := by nlinarith only [Real.pi_pos, hs.1]
          have h2 : -δ ≤ Real.pi := by
            change -(Real.pi * s + (1 / 8 : ℝ) * ρ' * v 0) ≤ Real.pi
            linarith only [h1, (abs_le.mp herr_abs).1, Real.two_le_pi]
          have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [hδ0] : 0 ≤ -δ) h2
          rw [Real.sin_neg] at hnn; linarith only [hnn]
      have hδ_lo : Real.pi / 6 ≤ |δ| := by
        have h1 : Real.pi / 4 < |Real.pi * s| := by
          rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith only [Real.pi_pos, hs_gt]
        have htri := abs_sub_abs_le_abs_sub (Real.pi * s) (-((1 / 8 : ℝ) * ρ' * v 0))
        rw [sub_neg_eq_add, abs_neg] at htri
        change Real.pi / 6 ≤ |Real.pi * s + (1 / 8 : ℝ) * ρ' * v 0|
        linarith only [h1, htri, herr_abs, Real.two_le_pi]
      have hδ_hi : |δ| ≤ 5 * Real.pi / 6 := by
        have h1 : |Real.pi * s| ≤ Real.pi / 2 := by
          rw [abs_mul, abs_of_pos Real.pi_pos]
          have : |s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [hs.1], hs.2⟩
          nlinarith only [Real.pi_pos, this]
        have htri := abs_add_le (Real.pi * s) ((1 / 8 : ℝ) * ρ' * v 0)
        change |Real.pi * s + (1 / 8 : ℝ) * ρ' * v 0| ≤ 5 * Real.pi / 6
        linarith only [h1, htri, herr_abs, Real.two_le_pi]
      have hsin_ge : 1 / 2 ≤ Real.sin |δ| := by
        by_cases hhalf : |δ| ≤ Real.pi / 2
        · rw [← Real.sin_pi_div_six]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [Real.pi_pos]) hhalf hδ_lo
        · push Not at hhalf
          rw [← Real.sin_pi_sub |δ|, ← Real.sin_pi_div_six]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [Real.pi_pos])
            (by linarith only [hhalf]) (by linarith only [hδ_hi])
      rw [hsin_eq]; nlinarith only [hrad_pos, hsin_ge]

/-! ## Part 3b — Radial Stretch Diffeomorphism & Collar Extension for Stages and Caps -/

section RadialStretch

/-- Global `C^∞` radial diffeomorphism `u ↦ (√(1+A) / √(1 + A‖u‖²)) • u` on `Euc2` (`A > 0`),
fixing `S¹` pointwise and stretching `{1/2 ≤ ‖u‖ ≤ 1}` into `{r₀ ≤ ‖u‖ ≤ 1}`. -/
def radStretch2D (A : ℝ) (u : Euc2) : Euc2 :=
  (Real.sqrt (1 + A) / Real.sqrt (1 + A * ‖u‖ ^ 2)) • u

lemma contDiff_radStretch2D {A : ℝ} (hA : 0 < A) : ContDiff ℝ ∞ (radStretch2D A) := by
  have hden : ContDiff ℝ ∞ (fun u : Euc2 => 1 + A * ‖u‖ ^ 2) :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.norm_sq ℝ))
  have hne : ∀ u : Euc2, 1 + A * ‖u‖ ^ 2 ≠ 0 := fun u => by nlinarith [sq_nonneg ‖u‖]
  have hsqrt : ContDiff ℝ ∞ (fun u : Euc2 => Real.sqrt (1 + A * ‖u‖ ^ 2)) :=
    hden.sqrt hne
  have hne_s : ∀ u : Euc2, Real.sqrt (1 + A * ‖u‖ ^ 2) ≠ 0 := fun u =>
    (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg ‖u‖])).ne'
  exact (contDiff_const.div hsqrt hne_s).smul contDiff_id

lemma radStretch2D_norm_sq {A : ℝ} (hA : 0 < A) (u : Euc2) :
    ‖radStretch2D A u‖ ^ 2 = (1 + A) * ‖u‖ ^ 2 / (1 + A * ‖u‖ ^ 2) := by
  have hpos1 : 0 < 1 + A := by linarith
  have hpos2 : 0 < 1 + A * ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖u‖]
  have hq_nn : 0 ≤ Real.sqrt (1 + A) / Real.sqrt (1 + A * ‖u‖ ^ 2) :=
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [radStretch2D, norm_smul, Real.norm_eq_abs, abs_of_nonneg hq_nn, mul_pow, div_pow,
    Real.sq_sqrt hpos1.le, Real.sq_sqrt hpos2.le, div_mul_eq_mul_div]

lemma radStretch2D_eq_self_of_norm_eq_one {A : ℝ} (hA : 0 < A) {u : Euc2} (hu : ‖u‖ = 1) :
    radStretch2D A u = u := by
  have hne : Real.sqrt (1 + A) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  simp [radStretch2D, hu, div_self hne]

lemma radStretch2D_norm_lt_one_iff {A : ℝ} (hA : 0 < A) (u : Euc2) :
    ‖radStretch2D A u‖ < 1 ↔ ‖u‖ < 1 := by
  have hpos2 : 0 < 1 + A * ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖u‖]
  constructor
  · intro h
    have hsq : ‖radStretch2D A u‖ ^ 2 < 1 := by nlinarith [norm_nonneg (radStretch2D A u)]
    rw [radStretch2D_norm_sq hA, div_lt_one hpos2] at hsq
    nlinarith [norm_nonneg u]
  · intro h
    have hu2 : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
    have hsq : ‖radStretch2D A u‖ ^ 2 < 1 := by
      rw [radStretch2D_norm_sq hA, div_lt_one hpos2]; nlinarith
    nlinarith [norm_nonneg (radStretch2D A u)]

lemma radStretch2D_norm_le_one_iff {A : ℝ} (hA : 0 < A) (u : Euc2) :
    ‖radStretch2D A u‖ ≤ 1 ↔ ‖u‖ ≤ 1 := by
  have hpos2 : 0 < 1 + A * ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖u‖]
  constructor
  · intro h
    have hsq : ‖radStretch2D A u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (radStretch2D A u)]
    rw [radStretch2D_norm_sq hA, div_le_one hpos2] at hsq
    nlinarith [norm_nonneg u]
  · intro h
    have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
    have hsq : ‖radStretch2D A u‖ ^ 2 ≤ 1 := by
      rw [radStretch2D_norm_sq hA, div_le_one hpos2]; nlinarith
    nlinarith [norm_nonneg (radStretch2D A u)]

lemma radStretch2D_norm_ge_of_ge_half {A : ℝ} (hA : 0 < A) {u : Euc2} (hu : 1 / 2 ≤ ‖u‖) :
    Real.sqrt ((1 + A) / (4 + A)) ≤ ‖radStretch2D A u‖ := by
  have hpos2 : 0 < 1 + A * ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖u‖]
  have hu2 : (1 / 4 : ℝ) ≤ ‖u‖ ^ 2 := by nlinarith
  have hsq : (1 + A) / (4 + A) ≤ ‖radStretch2D A u‖ ^ 2 := by
    rw [radStretch2D_norm_sq hA, div_le_div_iff₀ (by linarith) hpos2]
    nlinarith
  calc Real.sqrt ((1 + A) / (4 + A))
      ≤ Real.sqrt (‖radStretch2D A u‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖radStretch2D A u‖ := Real.sqrt_sq (norm_nonneg _)

lemma radStretch2D_norm_le_of_le_half {A : ℝ} (hA : 0 < A) {u : Euc2} (hu : ‖u‖ ≤ 1 / 2) :
    ‖radStretch2D A u‖ ≤ Real.sqrt ((1 + A) / (4 + A)) := by
  have hpos2 : 0 < 1 + A * ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖u‖]
  have hu2 : ‖u‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg u]
  have hsq : ‖radStretch2D A u‖ ^ 2 ≤ (1 + A) / (4 + A) := by
    rw [radStretch2D_norm_sq hA, div_le_div_iff₀ hpos2 (by linarith)]
    nlinarith
  calc ‖radStretch2D A u‖
      = Real.sqrt (‖radStretch2D A u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((1 + A) / (4 + A)) := Real.sqrt_le_sqrt hsq

lemma radStretch2D_injective {A : ℝ} (hA : 0 < A) : Function.Injective (radStretch2D A) := by
  intro u v hEq
  have hsq : ‖radStretch2D A u‖ ^ 2 = ‖radStretch2D A v‖ ^ 2 := by rw [hEq]
  rw [radStretch2D_norm_sq hA, radStretch2D_norm_sq hA] at hsq
  have hdu : 0 < 1 + A * ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖u‖]
  have hdv : 0 < 1 + A * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  have hcross : (1 + A) * ‖u‖ ^ 2 * (1 + A * ‖v‖ ^ 2) = (1 + A) * ‖v‖ ^ 2 * (1 + A * ‖u‖ ^ 2) :=
    (div_eq_div_iff hdu.ne' hdv.ne').mp hsq
  have hnu : ‖u‖ ^ 2 = ‖v‖ ^ 2 := by nlinarith
  have hpos : Real.sqrt (1 + A) / Real.sqrt (1 + A * ‖u‖ ^ 2) ≠ 0 :=
    div_ne_zero (Real.sqrt_pos.mpr (by linarith)).ne' (Real.sqrt_pos.mpr hdu).ne'
  unfold radStretch2D at hEq
  rw [← hnu] at hEq
  exact smul_right_injective Euc2 hpos hEq

lemma radStretch2D_bijective_fderiv {A : ℝ} (hA : 0 < A) (u : Euc2) :
    Function.Bijective (fderiv ℝ (radStretch2D A) u) := by
  let D : ℝ := 1 + A * ‖u‖ ^ 2
  have hD : 0 < D := by dsimp [D]; nlinarith [sq_nonneg ‖u‖]
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hsq_fd : HasFDerivAt (fun x : Euc2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
    have h := (hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)
    have h' : HasFDerivAt (fun x : Euc2 => ‖x‖ ^ 2)
        (fderivInnerCLM ℝ (u, u) ∘L (ContinuousLinearMap.id ℝ Euc2).prod (ContinuousLinearMap.id ℝ Euc2)) u := by
      simpa only [id_eq, real_inner_self_eq_norm_sq] using h
    refine h'.congr_fderiv ?_
    ext h'; simp [fderivInnerCLM_apply, real_inner_comm]; ring
  have hD_fd : HasFDerivAt (fun x : Euc2 => 1 + A * ‖x‖ ^ 2) ((2 * A) • innerSL ℝ u) u := by
    have h1 := (hsq_fd.const_mul A).const_add (1 : ℝ)
    refine h1.congr_fderiv ?_
    ext h'; simp; ring
  have hsD_fd : HasFDerivAt (fun x : Euc2 => Real.sqrt (1 + A * ‖x‖ ^ 2))
      ((A / Real.sqrt D) • innerSL ℝ u) u := by
    have h1 := (Real.hasDerivAt_sqrt hD.ne').comp_hasFDerivAt u hD_fd
    refine h1.congr_fderiv ?_
    ext h'; simp [D]; field_simp [hsD.ne']
  have hinv_fd : HasFDerivAt (fun x : Euc2 => (Real.sqrt (1 + A * ‖x‖ ^ 2))⁻¹)
      ((-(A / (D * Real.sqrt D))) • innerSL ℝ u) u := by
    have h1 := (hasDerivAt_inv hsD.ne').comp_hasFDerivAt u hsD_fd
    refine h1.congr_fderiv ?_
    ext h'
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
    field_simp [hsD.ne', hD.ne']
    rw [hsqD]; ring
  have hlam_fd : HasFDerivAt (fun x : Euc2 => Real.sqrt (1 + A) / Real.sqrt (1 + A * ‖x‖ ^ 2))
      ((-(Real.sqrt (1 + A) * A / (D * Real.sqrt D))) • innerSL ℝ u) u := by
    have h1 := hinv_fd.const_mul (Real.sqrt (1 + A))
    have hEq : (fun x : Euc2 => Real.sqrt (1 + A) * (Real.sqrt (1 + A * ‖x‖ ^ 2))⁻¹) =
        (fun x : Euc2 => Real.sqrt (1 + A) / Real.sqrt (1 + A * ‖x‖ ^ 2)) :=
      funext fun _ => (div_eq_mul_inv _ _).symm
    rw [hEq] at h1
    refine h1.congr_fderiv ?_
    ext h'; simp; ring
  let α : ℝ := Real.sqrt (1 + A) / Real.sqrt D
  let γ : ℝ := Real.sqrt (1 + A) * A / (D * Real.sqrt D)
  have hfd : HasFDerivAt (radStretch2D A)
      (α • ContinuousLinearMap.id ℝ Euc2 + ((-γ) • innerSL ℝ u).smulRight u) u := by
    have h := hlam_fd.smul (hasFDerivAt_id u)
    refine h.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun h' => ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, id_eq, α, γ]
    rw [add_comm]
  rw [hfd.fderiv]
  have hinj : Function.Injective
      (α • ContinuousLinearMap.id ℝ Euc2 + ((-γ) • innerSL ℝ u).smulRight u) := by
    intro h₁ h₂ hEq
    have hsub : (α • ContinuousLinearMap.id ℝ Euc2 + ((-γ) • innerSL ℝ u).smulRight u) (h₁ - h₂) = 0 := by
      rw [map_sub, hEq, sub_self]
    let h := h₁ - h₂
    have hinner : inner ℝ ((α • ContinuousLinearMap.id ℝ Euc2 + ((-γ) • innerSL ℝ u).smulRight u) h) h = 0 := by
      rw [hsub, inner_zero_left]
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      smul_eq_mul] at hinner
    have hcs : (inner ℝ u h) ^ 2 ≤ ‖u‖ ^ 2 * ‖h‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm u h
      have h2 := mul_self_le_mul_self (abs_nonneg _) h1
      simpa [sq, sq_abs, mul_mul_mul_comm] using h2
    have hc_pos : 0 < Real.sqrt (1 + A) / (D * Real.sqrt D) :=
      div_pos (Real.sqrt_pos.mpr (by linarith)) (mul_pos hD hsD)
    have hrewrite : α * ‖h‖ ^ 2 + -(γ * inner ℝ u h) * inner ℝ u h =
        (Real.sqrt (1 + A) / (D * Real.sqrt D)) *
          (‖h‖ ^ 2 + A * (‖u‖ ^ 2 * ‖h‖ ^ 2 - (inner ℝ u h) ^ 2)) := by
      dsimp [α, γ, D]
      field_simp [hD.ne', hsD.ne']
      ring
    have hge : ‖h‖ ^ 2 ≤ 0 := by
      have hnonneg : 0 ≤ A * (‖u‖ ^ 2 * ‖h‖ ^ 2 - (inner ℝ u h) ^ 2) :=
        mul_nonneg hA.le (by linarith)
      nlinarith
    have hh0 : h = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg h, hge])
    exact sub_eq_zero.mp hh0
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- 4D lift `(u, v) ↦ (radStretch2D A u, v)`. -/
def radStretch4D (A : ℝ) (z : Euc4) : Euc4 :=
  euc2ProdToEuc4 (radStretch2D A (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)

lemma contDiff_radStretch4D {A : ℝ} (hA : 0 < A) : ContDiff ℝ ∞ (radStretch4D A) :=
  euc2ProdToEuc4CLM.contDiff.comp
    (((contDiff_radStretch2D hA).comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)

lemma radStretch4D_injective {A : ℝ} (hA : 0 < A) : Function.Injective (radStretch4D A) := by
  intro x y hEq
  have h1 := congrArg (fun w => (euc4ToEuc2Prod w).1) hEq
  have h2 := congrArg (fun w => (euc4ToEuc2Prod w).2) hEq
  simp only [radStretch4D, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
  have hu := radStretch2D_injective hA h1
  calc x = euc2ProdToEuc4 (euc4ToEuc2Prod x) := (euc2ProdToEuc4_euc4ToEuc2Prod x).symm
    _ = euc2ProdToEuc4 (euc4ToEuc2Prod y) := by rw [Prod.ext hu h2]
    _ = y := euc2ProdToEuc4_euc4ToEuc2Prod y

lemma radStretch4D_bijective_fderiv {A : ℝ} (hA : 0 < A) (z : Euc4) :
    Function.Bijective (fderiv ℝ (radStretch4D A) z) := by
  let g1 : Euc4 → Euc2 := fun w => radStretch2D A (euc4ToEuc2Prod w).1
  have hg1 : HasFDerivAt g1 ((fderiv ℝ (radStretch2D A) (euc4ToEuc2Prod z).1).comp euc4FstCLM) z :=
    (((contDiff_radStretch2D hA).differentiable (by simp) _).hasFDerivAt).comp z euc4FstCLM.hasFDerivAt
  have hprod : HasFDerivAt (fun w => (g1 w, (euc4ToEuc2Prod w).2))
      (((fderiv ℝ (radStretch2D A) (euc4ToEuc2Prod z).1).comp euc4FstCLM).prod euc4SndCLM) z :=
    hg1.prodMk euc4SndCLM.hasFDerivAt
  have hfd : HasFDerivAt (radStretch4D A)
      (euc2ProdToEuc4CLM.comp (((fderiv ℝ (radStretch2D A) (euc4ToEuc2Prod z).1).comp euc4FstCLM).prod euc4SndCLM)) z :=
    euc2ProdToEuc4CLM.hasFDerivAt.comp z hprod
  rw [hfd.fderiv]
  have hinj : Function.Injective (euc2ProdToEuc4CLM.comp
      (((fderiv ℝ (radStretch2D A) (euc4ToEuc2Prod z).1).comp euc4FstCLM).prod euc4SndCLM)) := by
    intro h₁ h₂ hEq
    have h1 := congrArg (fun w => (euc4ToEuc2Prod w).1) hEq
    have h2 := congrArg (fun w => (euc4ToEuc2Prod w).2) hEq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, euc2ProdToEuc4CLM,
      euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
    have hu := (radStretch2D_bijective_fderiv hA (euc4ToEuc2Prod z).1).1 h1
    calc h₁ = euc2ProdToEuc4 (euc4ToEuc2Prod h₁) := (euc2ProdToEuc4_euc4ToEuc2Prod h₁).symm
      _ = euc2ProdToEuc4 (euc4ToEuc2Prod h₂) := by rw [Prod.ext hu h2]
      _ = h₂ := euc2ProdToEuc4_euc4ToEuc2Prod h₂
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

end RadialStretch

section CollarExtension

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma thinNormal_exposedShell_notMem_of_mem
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (lam : Euc2 → ℝ) (hlam_cd : ContDiff ℝ ∞ lam)
    (hlam_lo : ∀ u, ρ ≤ lam u) (hlam_hi : ∀ u, lam u ≤ 1)
    (hlam_bdy : ∀ u ∈ BoundaryS1, lam u = 1)
    (hlam_seam : ∀ j : Fin S.toThickened.genus, ∀ u : Euc2,
      ‖u - punctureCenter S.toThickened.genus j‖ = punctureRadius S.toThickened.genus → lam u = ρ)
    (j : Fin S.toThickened.genus) {w : Euc4} (hw : w ∈ modelPuncturedTorus4D)
    (hv_gt : ρ < ‖torusThickInvV w‖) :
    S.torusMap j w ∉
      (S.thinNormal ρ hρ0 hρ1 lam hlam_cd hlam_lo hlam_hi hlam_bdy hlam_seam).toThickened.thickening := by
  rcases hw with ⟨⟨⟨θ, φ⟩, v⟩, ⟨hpunc, -⟩, rfl⟩
  have hv_eq : torusThickInvV (torusThickMap θ.1 φ.1 v.1) = v.1 :=
    (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)).2.2
  rw [hv_eq] at hv_gt
  exact S.thinNormal_exposedShell_notMem ρ hρ0 hρ1 lam hlam_cd hlam_lo hlam_hi hlam_bdy hlam_seam
    j hpunc hv_gt (mem_closedBall_zero_iff.mp v.2)

set_option maxHeartbeats 800000 in
/-- **Radial Collar Extension for a Child Surface Stage**:
Extends `S2 : SmoothModelSurfaceStage4D (S.basis{A,B} j)` across the exposed radial collar
`thinCollarModel4D ρ side` to attach cleanly onto `(S.thinNormal ρ ...).basis{A,B} j`, keeping
`S2.torusMap` and `S2.toThickened.genus` unchanged! -/
theorem SmoothModelSurfaceStage4D.exists_extendByRadialCollar
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) (side : Bool)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (lam : Euc2 → ℝ) (hlam_cd : ContDiff ℝ ∞ lam)
    (hlam_lo : ∀ u, ρ ≤ lam u) (hlam_hi : ∀ u, lam u ≤ 1)
    (hlam_bdy : ∀ u ∈ BoundaryS1, lam u = 1)
    (hlam_seam : ∀ l : Fin S.toThickened.genus, ∀ u : Euc2,
      ‖u - punctureCenter S.toThickened.genus l‖ = punctureRadius S.toThickened.genus → lam u = ρ)
    (S2 : SmoothModelSurfaceStage4D (if side then S.toThickened.basisB j else S.toThickened.basisA j))
    (hS2_inter : S2.toThickened.thickening ∩ S.toThickened.thickening =
      range (if side then S.toThickened.basisB j else S.toThickened.basisA j).map)
    (V_seam : Set M) (hV_open : IsOpen V_seam) (hV_disjK : Disjoint V_seam K)
    (hSeam_V : range (if side then S.toThickened.basisB j else S.toThickened.basisA j).map ⊆ V_seam) :
    let S_thin := S.thinNormal ρ hρ0 hρ1.le lam hlam_cd hlam_lo hlam_hi hlam_bdy hlam_seam
    let b_thin := if side then S_thin.toThickened.basisB j else S_thin.toThickened.basisA j
    ∃ (S2_ext : SmoothModelSurfaceStage4D b_thin)
      (hgen : S2_ext.toThickened.genus = S2.toThickened.genus),
      (∀ l : Fin S2.toThickened.genus,
        S2_ext.torusMap (Fin.cast hgen.symm l) = S2.torusMap l) ∧
      S2_ext.toThickened.thickening ⊆
        S2.toThickened.thickening ∪
          (S.torusMap j '' (thinCollarModel4D ρ side '' thinCollarBand)) ∪ V_seam ∧
      S2_ext.toThickened.thickening ∩ S_thin.toThickened.thickening = range b_thin.map := by
  classical
  have hρ_lt1 : ρ < 1 := hρ1
  let S_thin := S.thinNormal ρ hρ0 hρ1.le lam hlam_cd hlam_lo hlam_hi hlam_bdy hlam_seam
  let b_orig := if side then S.toThickened.basisB j else S.toThickened.basisA j
  let b_thin := if side then S_thin.toThickened.basisB j else S_thin.toThickened.basisA j
  let g2 : ℕ := S2.toThickened.genus
  have hg2 : 0 < g2 := S2.genus_pos
  let F_out : Euc4 → M := S.torusMap j ∘ thinCollarModel4D ρ side
  let Uout : Set Euc4 := thinCollarDom ρ ∩ (thinCollarModel4D ρ side) ⁻¹' S.torusOpenDom j
  have hUout_open : IsOpen Uout :=
    (thinCollarModel4D_contDiffOn ρ side).continuousOn.isOpen_inter_preimage
      (isOpen_thinCollarDom ρ) (S.isOpen_torusOpenDom j)
  have hBand_dom : thinCollarBand ⊆ thinCollarDom ρ := fun z hz =>
    thinCollarDom_of_band hρ0 hρ_lt1 hz.1 hz.2.1 hz.2.2
  have hBand_tor : ∀ z ∈ thinCollarBand, thinCollarModel4D ρ side z ∈ modelPuncturedTorus4D :=
    fun z hz => thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hz.1 hz.2.1 hz.2.2
  have hBand_Uout : thinCollarBand ⊆ Uout := fun z hz =>
    ⟨hBand_dom hz, S.torus_subset_dom j (hBand_tor z hz)⟩
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out Uout :=
    (S.contMDiffOn_torusMap j).comp
      ((thinCollarModel4D_contDiffOn ρ side).contMDiffOn.mono inter_subset_left) fun _ hz => hz.2
  have hFout_bij : ∀ z ∈ Uout, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := by
    intro z hz
    let c := chartAt Euc4 (S.torusMap j (thinCollarModel4D ρ side z))
    have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (S.torusMap j (thinCollarModel4D ρ side z)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    have hTcd : ContDiffAt ℝ ∞ (c ∘ S.torusMap j) (thinCollarModel4D ρ side z) :=
      contMDiffAt_iff_contDiffAt.mp (hc.comp _ ((S.contMDiffOn_torusMap j).contMDiffAt
        ((S.isOpen_torusOpenDom j).mem_nhds hz.2)))
    have hMcd := (thinCollarModel4D_contDiffOn ρ side).contDiffAt ((isOpen_thinCollarDom ρ).mem_nhds hz.1)
    change Function.Bijective (fderiv ℝ ((c ∘ S.torusMap j) ∘ thinCollarModel4D ρ side) z)
    rw [fderiv_comp z (hTcd.differentiableAt (by simp)) (hMcd.differentiableAt (by simp))]
    exact (S.bij_fderiv_torusMap j _ hz.2).comp (thinCollarModel4D_bijective_fderiv hρ_lt1 side hz.1)
  have hFout_inj : Set.InjOn F_out thinCollarBand := fun z₁ hz₁ z₂ hz₂ hEq =>
    thinCollarModel4D_injOn hρ_lt1 side (hBand_dom hz₁) (hBand_dom hz₂)
      (S.injOn_torus j (hBand_tor z₁ hz₁) (hBand_tor z₂ hz₂) hEq)
  let K_in : Set Euc4 := handleToEuc4 '' puncturedDiscBase g2 hg2
  have hKin_cpt : IsCompact K_in := (isCompact_puncturedDiscBase g2 hg2).image isEmbedding_handleToEuc4.continuous
  have hKin_le1 : ∀ z ∈ K_in, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 := by
    rintro _ ⟨q, _, rfl⟩; rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp q.1.2
  have hKin_v : ∀ z ∈ K_in, ‖(euc4ToEuc2Prod z).2‖ ≤ 1 := by
    rintro _ ⟨q, _, rfl⟩; rw [euc4ToEuc2Prod_handleToEuc4]; exact mem_closedBall_zero_iff.mp q.2.2
  have hKin_collar : {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ K_in := by
    intro z hz
    let q : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.2.1⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.2⟩)
    refine ⟨q, outerAnnulus_subset_puncturedDiscBase g2 hg2 (by change (1 / 4 : ℝ) ≤ ‖(euc4ToEuc2Prod z).1‖; linarith [hz.1]),
      euc2ProdToEuc4_euc4ToEuc2Prod z⟩
  have hAgree : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      S2.baseMap z = F_out z := by
    intro z hu hv
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv⟩), mem_sphere_zero_iff_norm.mpr hu⟩
    have hp : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [← hp, S2.agrees_b p]
    change b_orig.map p = S.torusMap j (thinCollarModel4D ρ side (handleToEuc4 p.1))
    rw [thinCollarModel4D_at_one ρ side p]
    cases side <;> simp only [b_orig, Bool.false_eq_true, ↓reduceIte, S.basisA_eq, S.basisB_eq]
  have hDisj : Disjoint (S2.baseMap '' (K_in ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1}))
      (F_out '' thinCollarBand) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, ⟨hzK, hzlt⟩, rfl⟩ ⟨w, hwB, hEq⟩
    have hmem_S : S2.baseMap z ∈ S.toThickened.thickening := by
      rw [← hEq, S.thickening_eq]
      exact Or.inr (mem_iUnion.mpr ⟨j, thinCollarModel4D ρ side w, hBand_tor w hwB, rfl⟩)
    have hmem_S2 : S2.baseMap z ∈ S2.toThickened.thickening := by
      rw [S2.thickening_eq]; exact Or.inl ⟨z, hzK, rfl⟩
    have hmem_b : S2.baseMap z ∈ range b_orig.map := by
      rw [← hS2_inter]; exact ⟨hmem_S2, hmem_S⟩
    rcases hmem_b with ⟨p, hpEq⟩
    have hpK : handleToEuc4 p.1 ∈ K_in :=
      ⟨p.1, outerAnnulus_subset_puncturedDiscBase g2 hg2
        (by change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num), rfl⟩
    have hzEq : z = handleToEuc4 p.1 :=
      S2.injOn_base hzK hpK (by rw [S2.agrees_b p]; exact hpEq.symm)
    have h1 : ‖(euc4ToEuc2Prod z).1‖ = 1 := by
      rw [hzEq, euc4ToEuc2Prod_handleToEuc4]; exact mem_sphere_zero_iff_norm.mp p.2
    linarith [show ‖(euc4ToEuc2Prod z).1‖ < 1 from hzlt]
  -- Shrink `V_seam` to avoid `S_thin.toThickened.thickening` and `⋃ l, S2.torusMap l '' modelPuncturedTorus4D`:
  let S2_tori : Set M := ⋃ l : Fin g2, S2.torusMap l '' modelPuncturedTorus4D
  have hS2_tori_cl : IsClosed S2_tori :=
    (isCompact_iUnion fun l => isCompact_modelPuncturedTorus4D_tb.image_of_continuousOn
      ((S2.contMDiffOn_torusMap l).continuousOn.mono (S2.torus_subset_dom l))).isClosed
  let V' : Set M := V_seam \ (S_thin.toThickened.thickening ∪ S2_tori)
  have hV'_open : IsOpen V' :=
    hV_open.sdiff (S_thin.toThickened.isCompact_thickening.isClosed.union hS2_tori_cl)
  have hOrig_disj_Sthin : Disjoint (range b_orig.map) S_thin.toThickened.thickening := by
    cases side
    · exact S.thinNormal_origBasisA_disjoint ρ hρ0 hρ1 lam hlam_cd hlam_lo hlam_hi hlam_bdy hlam_seam j
    · exact S.thinNormal_origBasisB_disjoint ρ hρ0 hρ1 lam hlam_cd hlam_lo hlam_hi hlam_bdy hlam_seam j
  have hOrig_disj_S2tori : Disjoint (range b_orig.map) S2_tori := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ht
    obtain ⟨l, w, hw, hEq⟩ := mem_iUnion.mp ht
    have hmem : b_orig.map p ∈ (S2.baseMap '' K_in) ∩ (S2.torusMap l '' modelPuncturedTorus4D) := by
      refine ⟨⟨handleToEuc4 p.1, ⟨p.1, outerAnnulus_subset_puncturedDiscBase g2 hg2 (by
        change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num), rfl⟩,
        S2.agrees_b p⟩, ⟨w, hw, hEq⟩⟩
    rw [S2.base_inter_torus l] at hmem
    rcases hmem with ⟨_, ⟨q, hqS, rfl⟩, hEq2⟩
    have hpK : handleToEuc4 p.1 ∈ K_in :=
      ⟨p.1, outerAnnulus_subset_puncturedDiscBase g2 hg2 (by
        change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num), rfl⟩
    have hqK : handleToEuc4 q ∈ K_in := ⟨q, punctureSeam_subset_puncturedDiscBase hg2 l hqS, rfl⟩
    have hpq := isEmbedding_handleToEuc4.injective
      (S2.injOn_base hpK hqK ((S2.agrees_b p).trans hEq2.symm))
    have h1 : ‖(q.1 : Euc2)‖ = 1 := by rw [← hpq]; exact mem_sphere_zero_iff_norm.mp p.2
    have hlt : ‖(q.1 : Euc2)‖ < 1 / 4 := punctureBall_norm_lt_quarter hg2 l (le_of_eq hqS)
    linarith
  have hSeam_V' : F_out '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V' := by
    rintro _ ⟨z, ⟨hu, hv⟩, rfl⟩
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv⟩), mem_sphere_zero_iff_norm.mpr hu⟩
    have hEq : F_out z = b_orig.map p := by
      rw [← hAgree z hu hv, ← S2.agrees_b p]; congr 1
      exact (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
    rw [hEq]
    exact ⟨hSeam_V ⟨p, rfl⟩, fun h => h.elim
      (Set.disjoint_left.mp hOrig_disj_Sthin ⟨p, rfl⟩)
      (Set.disjoint_left.mp hOrig_disj_S2tori ⟨p, rfl⟩)⟩
  have hBand_eq : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + (1 / 4 : ℝ) ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} = thinCollarBand := by
    ext z; simp only [thinCollarBand, mem_ofPred_eq]; rw [show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num]
  obtain ⟨δ, W, F_glue, hδ0, hδ8, hW_open, hUin_W, hKinOut_W, hFg_cd, hFg_bij,
    hFg_in, hFg_out, hFg_seam, hFg_img, hFg_inj⟩ :=
    glueSmooth4DAlongSeamWithInner_injOn (r_in := 1 / 2) (ε₀ := 1 / 4) (ρ := 1)
      le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl
      hUout_open S2.isOpen_baseOpenDom hV'_open hKin_cpt S2.base_subset_dom
      hKin_le1 hKin_v hKin_collar
      (by rw [hBand_eq]; exact hBand_Uout)
      hFout_cd hFout_bij (by rw [hBand_eq]; exact hFout_inj)
      S2.contMDiffOn_baseMap S2.bij_fderiv_baseMap S2.injOn_base
      hAgree (by rw [hBand_eq]; exact hDisj) hSeam_V'
  -- Compose with `radExpand4D`:
  let baseMap' : Euc4 → M := F_glue ∘ radExpand4D
  let baseOpenDom' : Set Euc4 := radExpand4D ⁻¹' W
  have hbaseDom'_open : IsOpen baseOpenDom' := hW_open.preimage contDiff_radExpand4D.continuous
  have hrad_maps_Kin : ∀ z ∈ K_in, radExpand4D z ∈ K_in ∪ thinCollarBand := by
    rintro z ⟨q, hq, rfl⟩
    by_cases h1 : ‖(euc4ToEuc2Prod (radExpand4D (handleToEuc4 q))).1‖ ≤ 1
    · left
      by_cases hhalf : ‖(q.1 : Euc2)‖ ≤ 1 / 2
      · have hEq : radExpand4D (handleToEuc4 q) = handleToEuc4 q :=
          radExpand4D_eq_self_of_le_half (by rwa [euc4ToEuc2Prod_handleToEuc4])
        rw [hEq]; exact ⟨q, hq, rfl⟩
      · push Not at hhalf
        have hgt : 1 / 2 < ‖(euc4ToEuc2Prod (radExpand4D (handleToEuc4 q))).1‖ := by
          simp only [radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_handleToEuc4]
          calc (1 / 2 : ℝ) < ‖(q.1 : Euc2)‖ := hhalf
            _ ≤ ‖radExpand2D q.1.1‖ := norm_le_norm_radExpand2D q.1.1
        exact hKin_collar ⟨hgt.le, h1, by
          simp only [radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_handleToEuc4]
          exact mem_closedBall_zero_iff.mp q.2.2⟩
    · push Not at h1
      right
      simp only [radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_handleToEuc4] at h1
      simp only [thinCollarBand, mem_ofPred_eq, radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4,
        euc4ToEuc2Prod_handleToEuc4]
      exact ⟨h1.le, norm_radExpand2D_le_five_fourths (mem_closedBall_zero_iff.mp q.1.2),
        mem_closedBall_zero_iff.mp q.2.2⟩
  have hbase_sub_dom' : K_in ⊆ baseOpenDom' := fun z hz => by
    have h1 := hrad_maps_Kin z hz
    rw [← hBand_eq] at h1
    exact hKinOut_W h1
  have hbase_cd' : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ baseMap' baseOpenDom' :=
    hFg_cd.comp contDiff_radExpand4D.contMDiff.contMDiffOn fun _ hz => hz
  have hbase_bij' : ∀ z ∈ baseOpenDom',
      Function.Bijective (fderiv ℝ (chartAt Euc4 (baseMap' z) ∘ baseMap') z) := by
    intro z hz
    let c := chartAt Euc4 (F_glue (radExpand4D z))
    have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (F_glue (radExpand4D z)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    have hcd : ContDiffAt ℝ ∞ (c ∘ F_glue) (radExpand4D z) :=
      contMDiffAt_iff_contDiffAt.mp (hc.comp _ (hFg_cd.contMDiffAt (hW_open.mem_nhds hz)))
    change Function.Bijective (fderiv ℝ ((c ∘ F_glue) ∘ radExpand4D) z)
    rw [fderiv_comp z (hcd.differentiableAt (by simp)) (contDiff_radExpand4D.differentiable (by simp) z)]
    exact (hFg_bij _ hz).comp (radExpand4D_bijective_fderiv z)
  have hbase_inj' : Set.InjOn baseMap' K_in := fun z₁ hz₁ z₂ hz₂ hEq => by
    have h1 := hrad_maps_Kin z₁ hz₁; rw [← hBand_eq] at h1
    have h2 := hrad_maps_Kin z₂ hz₂; rw [← hBand_eq] at h2
    exact radExpand4D_injective (hFg_inj h1 h2 hEq)
  have hbase_eq_inner : ∀ z ∈ K_in, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 / 2 → baseMap' z = S2.baseMap z := by
    intro z hz hhalf
    have hrad : radExpand4D z = z := radExpand4D_eq_self_of_le_half hhalf
    change F_glue (radExpand4D z) = S2.baseMap z
    rw [hrad]
    exact hFg_in z (by rw [← hrad]; exact hbase_sub_dom' hz) (by linarith)
  have hagrees_b' : ∀ p : attachingRegion, baseMap' (handleToEuc4 p.1) = b_thin.map p := by
    intro p
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hrad : radExpand4D (handleToEuc4 p.1) = euc2ProdToEuc4 ((5 / 4 : ℝ) • p.1.1.1, p.1.2.1) := by
      simp [radExpand4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
        radExpand2D_eq_five_fourths_of_ge (by linarith : (7 / 8 : ℝ) ≤ ‖(p.1.1 : Euc2)‖)]
    have hpK : handleToEuc4 p.1 ∈ K_in :=
      ⟨p.1, outerAnnulus_subset_puncturedDiscBase g2 hg2
        (by change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖; rw [hp1]; norm_num), rfl⟩
    have hn54 : ‖(euc4ToEuc2Prod (radExpand4D (handleToEuc4 p.1))).1‖ = 5 / 4 := by
      rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]
    change F_glue (radExpand4D (handleToEuc4 p.1)) = b_thin.map p
    rw [hFg_out _ (hbase_sub_dom' hpK) (by rw [hn54]; norm_num), hrad]
    change S.torusMap j (thinCollarModel4D ρ side (euc2ProdToEuc4 ((5 / 4 : ℝ) • p.1.1.1, p.1.2.1))) = b_thin.map p
    rw [thinCollarModel4D_at_five_fourths ρ side p]
    cases side
    · simp only [b_thin, S_thin, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [b_thin, S_thin, ↓reduceIte]; rfl
  have hseam_glue' : ∀ (l : Fin g2) (p : attachingRegion),
      baseMap' (handleToEuc4 (punctureSeamMap g2 hg2 l p)) =
        S2.torusMap l (torusThickMap (S2.seamParam l ⟨p.1.1.1, p.2⟩).1.1.1
          (S2.seamParam l ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1) := by
    intro l p
    have hnorm_lt : ‖(euc4ToEuc2Prod (handleToEuc4 (punctureSeamMap g2 hg2 l p))).1‖ ≤ 1 / 2 := by
      rw [euc4ToEuc2Prod_handleToEuc4]
      have hlt : ‖(punctureSeamMap g2 hg2 l p).1.1‖ < 1 / 4 :=
        punctureBall_norm_lt_quarter hg2 l (by
          change ‖punctureCenter g2 l + punctureRadius g2 • p.1.1.1 - punctureCenter g2 l‖ ≤ punctureRadius g2
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg2),
            mem_sphere_zero_iff_norm.mp p.2, mul_one])
      linarith
    have hmemK : handleToEuc4 (punctureSeamMap g2 hg2 l p) ∈ K_in :=
      ⟨punctureSeamMap g2 hg2 l p, punctureSeam_subset_puncturedDiscBase hg2 l (by
        change ‖punctureCenter g2 l + punctureRadius g2 • p.1.1.1 - punctureCenter g2 l‖ = punctureRadius g2
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (punctureRadius_pos hg2),
          mem_sphere_zero_iff_norm.mp p.2, mul_one]), rfl⟩
    rw [hbase_eq_inner _ hmemK hnorm_lt, S2.seam_glue l p]
  have hbase_inter_torus' : ∀ l : Fin g2,
      (baseMap' '' K_in) ∩ (S2.torusMap l '' modelPuncturedTorus4D) =
        baseMap' '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc2) - punctureCenter g2 l‖ = punctureRadius g2}) := by
    intro l
    ext y; constructor
    · rintro ⟨⟨z, hzK, rfl⟩, ⟨w, hwT, hEq⟩⟩
      let rz := radExpand4D z
      have hrz_W : rz ∈ W := hbase_sub_dom' hzK
      have hrz_v : ‖(euc4ToEuc2Prod rz).2‖ ≤ 1 := by
        simp only [rz, radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hKin_v z hzK
      by_cases h1 : ‖(euc4ToEuc2Prod rz).1‖ ≤ 1 - δ
      · have hF : F_glue rz = S2.baseMap rz := hFg_in rz hrz_W h1
        have hrzK : rz ∈ K_in := by
          rcases hrad_maps_Kin z hzK with hK | hB
          · exact hK
          · linarith [hB.1]
        have hmem : S2.baseMap rz ∈ (S2.baseMap '' K_in) ∩ (S2.torusMap l '' modelPuncturedTorus4D) :=
          ⟨⟨rz, hrzK, rfl⟩, ⟨w, hwT, hEq.trans hF⟩⟩
        rw [S2.base_inter_torus l] at hmem
        rcases hmem with ⟨_, ⟨q, hqS, rfl⟩, hEq2⟩
        have hqK : handleToEuc4 q ∈ K_in := ⟨q, punctureSeam_subset_puncturedDiscBase hg2 l hqS, rfl⟩
        have hrz_eq : rz = handleToEuc4 q := S2.injOn_base hrzK hqK hEq2.symm
        have hq_norm : ‖(q.1 : Euc2)‖ ≤ 1 / 2 := by
          have hlt := punctureBall_norm_lt_quarter hg2 l (le_of_eq hqS)
          linarith
        have hq_rad : radExpand4D (handleToEuc4 q) = handleToEuc4 q :=
          radExpand4D_eq_self_of_le_half (by rwa [euc4ToEuc2Prod_handleToEuc4])
        have hz_eq : z = handleToEuc4 q := radExpand4D_injective (hrz_eq.trans hq_rad.symm)
        exact ⟨handleToEuc4 q, ⟨q, hqS, rfl⟩, by rw [hz_eq]⟩
      · push Not at h1
        by_cases h2 : ‖(euc4ToEuc2Prod rz).1‖ ≤ 1
        · have hV : F_glue rz ∈ V' := hFg_seam rz h1.le h2 hrz_v
          exact False.elim (hV.2 (Or.inr (mem_iUnion.mpr ⟨l, w, hwT, hEq⟩)))
        · push Not at h2
          have hrz_hi : ‖(euc4ToEuc2Prod rz).1‖ ≤ 5 / 4 := by
            simp only [rz, radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4]
            exact norm_radExpand2D_le_five_fourths (hKin_le1 z hzK)
          obtain ⟨w', hw', hEq'⟩ := hFg_img rz h2.le (by linarith) hrz_v
          rw [hBand_eq] at hw'
          have hmemS : S2.torusMap l w ∈ S.toThickened.thickening := by
            rw [hEq, show baseMap' z = F_glue rz from rfl, ← hEq', S.thickening_eq]
            exact Or.inr (mem_iUnion.mpr ⟨j, thinCollarModel4D ρ side w', hBand_tor w' hw', rfl⟩)
          have hmemS2 : S2.torusMap l w ∈ S2.toThickened.thickening := by
            rw [S2.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨l, w, hwT, rfl⟩)
          have hmem_b : S2.torusMap l w ∈ range b_orig.map := by
            rw [← hS2_inter]; exact ⟨hmemS2, hmemS⟩
          exact False.elim (Set.disjoint_left.mp hOrig_disj_S2tori hmem_b (mem_iUnion.mpr ⟨l, w, hwT, rfl⟩))
    · rintro ⟨_, ⟨q, hqS, rfl⟩, rfl⟩
      have hqK : handleToEuc4 q ∈ K_in := ⟨q, punctureSeam_subset_puncturedDiscBase hg2 l hqS, rfl⟩
      have hq_norm : ‖(q.1 : Euc2)‖ ≤ 1 / 2 := by
        have hlt := punctureBall_norm_lt_quarter hg2 l (le_of_eq hqS)
        linarith
      have hEq : baseMap' (handleToEuc4 q) = S2.baseMap (handleToEuc4 q) :=
        hbase_eq_inner _ hqK (by rwa [euc4ToEuc2Prod_handleToEuc4])
      refine ⟨⟨handleToEuc4 q, hqK, rfl⟩, ?_⟩
      rw [hEq]
      have hmem : S2.baseMap (handleToEuc4 q) ∈
          S2.baseMap '' (handleToEuc4 '' punctureSeam S2.toThickened.genus l) :=
        ⟨handleToEuc4 q, ⟨q, hqS, rfl⟩, rfl⟩
      rw [← S2.base_inter_torus l] at hmem
      exact hmem.2
  -- Thickening, interior, core surface:
  let thick' : Set M := (baseMap' '' K_in) ∪ S2_tori
  have hbase_sub_union : baseMap' '' K_in ⊆
      S2.toThickened.thickening ∪ (S.torusMap j '' (thinCollarModel4D ρ side '' thinCollarBand)) ∪ V_seam := by
    rintro _ ⟨z, hzK, rfl⟩
    let rz := radExpand4D z
    have hrz_v : ‖(euc4ToEuc2Prod rz).2‖ ≤ 1 := by
      simp only [rz, radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hKin_v z hzK
    by_cases h1 : ‖(euc4ToEuc2Prod rz).1‖ ≤ 1 - δ
    · left; left
      change F_glue rz ∈ S2.toThickened.thickening
      rw [hFg_in rz (hbase_sub_dom' hzK) h1, S2.thickening_eq]
      rcases hrad_maps_Kin z hzK with hK | hB
      · exact Or.inl ⟨rz, hK, rfl⟩
      · linarith [hB.1]
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod rz).1‖ ≤ 1
      · right; exact (hFg_seam rz h1.le h2 hrz_v).1
      · push Not at h2
        left; right
        have hrz_hi : ‖(euc4ToEuc2Prod rz).1‖ ≤ 5 / 4 := by
          simp only [rz, radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4]
          exact norm_radExpand2D_le_five_fourths (hKin_le1 z hzK)
        obtain ⟨w', hw', hEq'⟩ := hFg_img rz h2.le (by linarith) hrz_v
        rw [hBand_eq] at hw'
        change F_glue rz ∈ _
        rw [← hEq']
        exact ⟨thinCollarModel4D ρ side w', ⟨w', hw', rfl⟩, rfl⟩
  have hthick'_sub : thick' ⊆
      S2.toThickened.thickening ∪ (S.torusMap j '' (thinCollarModel4D ρ side '' thinCollarBand)) ∪ V_seam :=
    union_subset hbase_sub_union (by
      refine subset_trans ?_ (subset_union_left.trans subset_union_left)
      rw [S2.thickening_eq]; exact subset_union_right)
  have hthick'_cpt : IsCompact thick' :=
    (hKin_cpt.image_of_continuousOn (hbase_cd'.continuousOn.mono hbase_sub_dom')).union
      (isCompact_iUnion fun l => isCompact_modelPuncturedTorus4D_tb.image_of_continuousOn
        ((S2.contMDiffOn_torusMap l).continuousOn.mono (S2.torus_subset_dom l)))
  have hthick'_disjK : Disjoint thick' K := by
    refine Disjoint.mono_left hthick'_sub ?_
    refine (Disjoint.union_left ?_ ?_).union_left hV_disjK
    · exact S2.toThickened.disjoint_K
    · refine S.toThickened.disjoint_K.mono_left ?_
      rintro _ ⟨_, ⟨w, hwB, rfl⟩, rfl⟩
      rw [S.thickening_eq]
      exact Or.inr (mem_iUnion.mpr ⟨j, thinCollarModel4D ρ side w, hBand_tor w hwB, rfl⟩)
  -- Interior openness (`int'`):
  let baseInt' : Set StandardHandle :=
    handleInterior ∩ {p : StandardHandle | ∀ l : Fin g2, punctureRadius g2 < ‖(p.1 : Euc2) - punctureCenter g2 l‖}
  let int' : Set M :=
    (baseMap' '' (handleToEuc4 '' baseInt')) ∪
    (⋃ l : Fin g2, S2.torusMap l '' modelPuncturedTorus4DInt) ∪
    (⋃ l : Fin g2, baseMap' '' (handleToEuc4 '' (punctureSeam g2 l ∩ {p : StandardHandle | (p.2 : Euc2) ∈ OpenD2})))
  have hbaseInt'_sub : baseInt' ⊆ puncturedDiscBase g2 hg2 := fun _ hq l => (hq.2 l).le
  have hint'_sub : int' ⊆ thick' := by
    refine union_subset (union_subset ?_ ?_) ?_
    · exact (image_mono (image_mono hbaseInt'_sub)).trans subset_union_left
    · refine (iUnion_mono fun l => image_mono ?_).trans subset_union_right
      rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨h1, _⟩, rfl⟩
      exact ⟨((θ, φ), v), ⟨show (1 / 16 : ℝ) ≤ _ from le_of_lt h1, mem_univ _⟩, rfl⟩
    · refine (iUnion_subset fun l => image_mono (image_mono (by
      exact fun q hq =>
        punctureSeam_subset_puncturedDiscBase hg2 l (by exact hq.1)))).trans subset_union_left
  have hint'_open : IsOpen int' := by
    let A_int : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1 ∧
      ∀ l : Fin g2, punctureRadius g2 < ‖(euc4ToEuc2Prod z).1 - punctureCenter g2 l‖}
    have hAint_open : IsOpen A_int := by
      have h1 : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1} :=
        isOpen_lt euc4FstCLM.continuous.norm continuous_const
      have h2 : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 1} :=
        isOpen_lt euc4SndCLM.continuous.norm continuous_const
      have h3 : IsOpen (⋂ l : Fin g2, {z : Euc4 | punctureRadius g2 < ‖(euc4ToEuc2Prod z).1 - punctureCenter g2 l‖}) :=
        isOpen_iInter_of_finite fun l => isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm
      have hEq : A_int = {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1} ∩
          ({z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 1} ∩
            ⋂ l : Fin g2, {z : Euc4 | punctureRadius g2 < ‖(euc4ToEuc2Prod z).1 - punctureCenter g2 l‖}) := by
        ext z; simp [A_int]
      rw [hEq]; exact h1.inter (h2.inter h3)
    have hAint_eq : A_int = handleToEuc4 '' baseInt' := by
      ext z; constructor
      · intro hz
        let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1.le⟩,
          ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.1.le⟩)
        exact ⟨p, ⟨⟨mem_ball_zero_iff.mpr hz.1, mem_ball_zero_iff.mpr hz.2.1⟩, hz.2.2⟩,
          euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      · rintro ⟨p, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
        simp only [A_int, handleToEuc4, mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
        exact ⟨mem_ball_zero_iff.mp h1, mem_ball_zero_iff.mp h2, h3⟩
    have hB_open : IsOpen (baseMap' '' (handleToEuc4 '' baseInt')) := by
      rw [← hAint_eq]
      exact isOpen_image_of_immersion_tb hbaseDom'_open hbase_cd' hbase_bij' hAint_open
        (by rw [hAint_eq]; exact (image_mono hbaseInt'_sub).trans hbase_sub_dom')
    have hT_open : IsOpen (⋃ l : Fin g2, S2.torusMap l '' modelPuncturedTorus4DInt) :=
      isOpen_iUnion fun l => isOpen_image_of_immersion_tb (S2.isOpen_torusOpenDom l)
        (S2.contMDiffOn_torusMap l) (S2.bij_fderiv_torusMap l) isOpen_modelPuncturedTorus4DInt_tb
        (by
          rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨h1, _⟩, rfl⟩
          exact S2.torus_subset_dom l ⟨((θ, φ), v), ⟨show (1 / 16 : ℝ) ≤ _ from le_of_lt h1, mem_univ _⟩, rfl⟩)
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rcases hx with (hxB | hxT) | hxS
    · exact Filter.mem_of_superset (hB_open.mem_nhds hxB) (subset_union_left.trans subset_union_left)
    · exact Filter.mem_of_superset (hT_open.mem_nhds hxT) (subset_union_right.trans subset_union_left)
    · obtain ⟨l, _, ⟨p, ⟨hpS, hpv⟩, rfl⟩, rfl⟩ := mem_iUnion.mp hxS
      have hp_norm : ‖(p.1 : Euc2)‖ < 1 / 4 := punctureBall_norm_lt_quarter hg2 l (le_of_eq hpS)
      have hpK : handleToEuc4 p ∈ K_in := ⟨p, punctureSeam_subset_puncturedDiscBase hg2 l hpS, rfl⟩
      have hx_eq : baseMap' (handleToEuc4 p) = S2.baseMap (handleToEuc4 p) :=
        hbase_eq_inner _ hpK (by rw [euc4ToEuc2Prod_handleToEuc4]; linarith)
      have hx_S2int : S2.baseMap (handleToEuc4 p) ∈ S2.toThickened.intSet := by
        rw [S2.intSet_eq]; exact Or.inr (mem_iUnion.mpr ⟨l, handleToEuc4 p, ⟨p, ⟨hpS, hpv⟩, rfl⟩, rfl⟩)
      let K_far : Set M := S2.baseMap '' (K_in ∩ {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖})
      have hKfar_cl : IsClosed K_far :=
        ((hKin_cpt.inter_right (isClosed_le continuous_const (continuous_norm.comp euc4FstCLM.continuous))).image_of_continuousOn
          (S2.contMDiffOn_baseMap.continuousOn.mono (inter_subset_left.trans S2.base_subset_dom))).isClosed
      have hx_not_Kfar : S2.baseMap (handleToEuc4 p) ∉ K_far := by
        rintro ⟨z, ⟨hzK, hzge⟩, hEq⟩
        have hzEq := S2.injOn_base hzK hpK hEq
        change 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ at hzge
        rw [hzEq, euc4ToEuc2Prod_handleToEuc4] at hzge
        linarith
      let Ux : Set M := S2.toThickened.intSet \ K_far
      have hUx_open : IsOpen Ux := S2.toThickened.isOpen_intSet.sdiff hKfar_cl
      have hx_Ux : baseMap' (handleToEuc4 p) ∈ Ux := by rw [hx_eq]; exact ⟨hx_S2int, hx_not_Kfar⟩
      refine Filter.mem_of_superset (hUx_open.mem_nhds hx_Ux) ?_
      intro y hy
      have hy_int := hy.1; rw [S2.intSet_eq] at hy_int
      rcases hy_int with (hyB | hyT) | hyS
      · rcases hyB with ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        have hqK : handleToEuc4 q ∈ K_in := ⟨q, fun i => (hq.2 i).le, rfl⟩
        have hq_lt : ‖(euc4ToEuc2Prod (handleToEuc4 q)).1‖ < 1 / 2 := by
          by_contra hge; push Not at hge
          exact hy.2 ⟨handleToEuc4 q, ⟨hqK, hge⟩, rfl⟩
        left; left
        exact ⟨handleToEuc4 q, ⟨q, hq, rfl⟩, hbase_eq_inner _ hqK hq_lt.le⟩
      · exact Or.inl (Or.inr hyT)
      · obtain ⟨l', _, ⟨q, ⟨hqS, hqv⟩, rfl⟩, rfl⟩ := mem_iUnion.mp hyS
        have hqK : handleToEuc4 q ∈ K_in := ⟨q, punctureSeam_subset_puncturedDiscBase hg2 l' hqS, rfl⟩
        have hq_norm : ‖(euc4ToEuc2Prod (handleToEuc4 q)).1‖ ≤ 1 / 2 := by
          rw [euc4ToEuc2Prod_handleToEuc4]
          have hlt := punctureBall_norm_lt_quarter hg2 l' (le_of_eq hqS)
          linarith
        right
        exact mem_iUnion.mpr ⟨l', handleToEuc4 q, ⟨q, ⟨hqS, hqv⟩, rfl⟩, hbase_eq_inner _ hqK hq_norm⟩
  -- Core surface:
  let core' : Set M :=
    (baseMap' '' (handleToEuc4 '' (puncturedDiscBase g2 hg2 ∩ {p : StandardHandle | (p.2 : Euc2) = 0}))) ∪
    (⋃ l : Fin g2, S2.torusMap l '' modelPuncturedTorusCore)
  have hcore'_cpt : IsCompact core' := by
    have hcl0 : IsClosed {p : StandardHandle | (p.2 : Euc2) = 0} :=
      isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const
    have h1 : IsCompact (baseMap' '' (handleToEuc4 '' (puncturedDiscBase g2 hg2 ∩
        {p : StandardHandle | (p.2 : Euc2) = 0}))) :=
      (((isCompact_puncturedDiscBase g2 hg2).inter_right hcl0).image isEmbedding_handleToEuc4.continuous).image_of_continuousOn
        (hbase_cd'.continuousOn.mono ((image_mono inter_subset_left).trans hbase_sub_dom'))
    have h2 : IsCompact (⋃ l : Fin g2, S2.torusMap l '' modelPuncturedTorusCore) := by
      have hcore_cl : IsCompact modelPuncturedTorusCore := by
        have hEq : modelPuncturedTorusCore = (fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) ''
            {q : BoundaryS1 × BoundaryS1 | (1 / 16 : ℝ) ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} := rfl
        rw [hEq]
        have hS1_cpt : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
        have hcl : IsClosed {q : BoundaryS1 × BoundaryS1 |
            (1 / 16 : ℝ) ≤ ‖q.1.1 - torusBaseE0‖ ^ 2 + ‖q.2.1 - torusBaseE0‖ ^ 2} :=
          isClosed_le continuous_const
            (((continuous_norm.comp ((continuous_subtype_val.comp continuous_fst).sub continuous_const)).pow 2).add
              ((continuous_norm.comp ((continuous_subtype_val.comp continuous_snd).sub continuous_const)).pow 2))
        exact hcl.isCompact.image (by
          have hc : Continuous (fun q : BoundaryS1 × BoundaryS1 => euc2ProdToEuc4 (q.1.1, q.2.1)) :=
            contDiff_euc2ProdToEuc4.continuous.comp
              ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
          convert hc using 1
          ext q; simp [torusThickMap])
      refine isCompact_iUnion fun l => hcore_cl.image_of_continuousOn
        ((S2.contMDiffOn_torusMap l).continuousOn.mono ?_)
      rintro _ ⟨q, hq, rfl⟩
      exact S2.torus_subset_dom l ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, mem_univ _⟩, rfl⟩
    exact h1.union h2
  have hcore'_trace : IsSmooth2DTrace core' := by
    have h1 : IsSmooth2DTrace (baseMap' '' (handleToEuc4 ''
        (puncturedDiscBase g2 hg2 ∩ {p : StandardHandle | (p.2 : Euc2) = 0}))) := by
      let emb0 : Euc2 → Euc4 := fun x => euc2ProdToEuc4 (x, 0)
      have hemb0_cd : ContDiff ℝ ∞ emb0 := contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)
      let Ab : Set Euc2 := {x : Euc2 | ‖x‖ ≤ 1 ∧ ∀ l : Fin g2, punctureRadius g2 ≤ ‖x - punctureCenter g2 l‖}
      have hAb_eq : baseMap' '' (handleToEuc4 '' (puncturedDiscBase g2 hg2 ∩
          {p : StandardHandle | (p.2 : Euc2) = 0})) = (baseMap' ∘ emb0) '' Ab := by
        ext y; constructor
        · rintro ⟨_, ⟨q, ⟨hqp, hqv⟩, rfl⟩, rfl⟩
          refine ⟨q.1.1, ⟨mem_closedBall_zero_iff.mp q.1.2, hqp⟩, ?_⟩
          change baseMap' (euc2ProdToEuc4 (q.1.1, 0)) = baseMap' (handleToEuc4 q)
          unfold handleToEuc4; rw [show (q.2 : Euc2) = 0 from hqv]
        · rintro ⟨x, ⟨hx1, hxp⟩, rfl⟩
          let q : StandardHandle := (⟨x, mem_closedBall_zero_iff.mpr hx1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
          exact ⟨handleToEuc4 q, ⟨q, ⟨hxp, rfl⟩, rfl⟩, rfl⟩
      have hAb_sub : Ab ⊆ emb0 ⁻¹' baseOpenDom' := fun x hx =>
        hbase_sub_dom' ⟨(⟨x, mem_closedBall_zero_iff.mpr hx.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩), hx.2, rfl⟩
      rw [hAb_eq]
      exact isSmooth2DTrace_of_contMDiffOn_euc2 (hbaseDom'_open.preimage hemb0_cd.continuous) hAb_sub
        (hbase_cd'.comp hemb0_cd.contMDiff.contMDiffOn fun _ hz => hz)
    have h2 : IsSmooth2DTrace (⋃ l : Fin g2, S2.torusMap l '' modelPuncturedTorusCore) :=
      isSmooth2DTrace_mono (by rw [S2.coreSurface_eq]; exact subset_union_right)
        S2.toThickened.isSmooth2DTrace_core
    exact isSmooth2DTrace_union h1 h2
  -- Basis circles of `S2_ext` are identical to those of `S2` (since `torusMap` is unchanged):
  have hnot_int_of_normV_one : ∀ (l : Fin g2) (z : Euc4), z ∈ modelPuncturedTorus4D →
      ‖torusThickInvV z‖ = 1 → S2.torusMap l z ∉ int' := by
    intro l z hz hvnorm hint
    rcases hint with (hB | hT) | hS
    · have hmem : S2.torusMap l z ∈ (baseMap' '' K_in) ∩ (S2.torusMap l '' modelPuncturedTorus4D) :=
        ⟨image_mono (image_mono hbaseInt'_sub) hB, ⟨z, hz, rfl⟩⟩
      rw [hbase_inter_torus' l] at hmem
      rcases hB with ⟨_, ⟨q1, hq1, rfl⟩, hEq1⟩
      rcases hmem with ⟨_, ⟨q2, hq2, rfl⟩, hEq2⟩
      have hqq := isEmbedding_handleToEuc4.injective
        (hbase_inj' ⟨q1, fun i => (hq1.2 i).le, rfl⟩
          ⟨q2, punctureSeam_subset_puncturedDiscBase hg2 l hq2, rfl⟩ (hEq1.trans hEq2.symm))
      have hlt := hq1.2 l
      rw [hqq] at hlt
      exact (ne_of_lt hlt) hq2.symm
    · obtain ⟨l', w, hw, hEq⟩ := mem_iUnion.mp hT
      rcases hw with ⟨⟨⟨θ, φ⟩, v⟩, ⟨h1, hv⟩, rfl⟩
      have hwT : torusThickMap θ.1 φ.1 v.1 ∈ modelPuncturedTorus4D :=
        ⟨((θ, φ), v), ⟨show (1 / 16 : ℝ) ≤ _ from le_of_lt h1, mem_univ _⟩, rfl⟩
      have hlj : l' = l := by
        by_contra hne
        exact Set.disjoint_left.mp (S2.torus_pw_disjoint hne) ⟨_, hwT, hEq⟩ ⟨z, hz, rfl⟩
      subst l'
      have hEqW : torusThickMap θ.1 φ.1 v.1 = z := S2.injOn_torus l hwT hz hEq
      have hv_lt : ‖torusThickInvV (torusThickMap θ.1 φ.1 v.1)‖ < 1 := by
        rw [(torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
          (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)).2.2]
        exact mem_ball_zero_iff.mp hv
      rw [hEqW, hvnorm] at hv_lt; exact lt_irrefl 1 hv_lt
    · obtain ⟨l', _, ⟨q, ⟨hqS, hqv⟩, rfl⟩, hEq⟩ := mem_iUnion.mp hS
      let u0 : Euc2 := (punctureRadius g2)⁻¹ • ((q.1 : Euc2) - punctureCenter g2 l')
      have hu0 : ‖u0‖ = 1 := by
        dsimp [u0]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (punctureRadius_pos hg2), hqS,
          inv_mul_cancel₀ (punctureRadius_pos hg2).ne']
      let qa : attachingRegion := ⟨(⟨u0, mem_closedBall_zero_iff.mpr hu0.le⟩, q.2),
        mem_sphere_zero_iff_norm.mpr hu0⟩
      have hqa : punctureSeamMap g2 hg2 l' qa = q := by
        apply Prod.ext
        · apply Subtype.ext
          change punctureCenter g2 l' + punctureRadius g2 • ((punctureRadius g2)⁻¹ • ((q.1 : Euc2) - punctureCenter g2 l')) = q.1.1
          rw [smul_smul, mul_inv_cancel₀ (punctureRadius_pos hg2).ne', one_smul, add_sub_cancel]
        · rfl
      rw [← hqa, hseam_glue' l' qa] at hEq
      have hlj : l' = l := by
        by_contra hne
        exact Set.disjoint_left.mp (S2.torus_pw_disjoint hne)
          ⟨_, ⟨((S2.seamParam l' ⟨qa.1.1.1, qa.2⟩).1, qa.1.2),
            ⟨le_of_eq (S2.seamParam l' ⟨qa.1.1.1, qa.2⟩).2.symm, mem_univ _⟩, rfl⟩, hEq⟩
          ⟨z, hz, rfl⟩
      subst l'
      have hEqW := S2.injOn_torus l
        ⟨((S2.seamParam l ⟨qa.1.1.1, qa.2⟩).1, qa.1.2),
          ⟨le_of_eq (S2.seamParam l ⟨qa.1.1.1, qa.2⟩).2.symm, mem_univ _⟩, rfl⟩
        hz hEq
      have hv_lt : ‖torusThickInvV z‖ < 1 := by
        rw [← hEqW, (torusThickInv_leftInverse
          (mem_sphere_zero_iff_norm.mp (S2.seamParam l ⟨qa.1.1.1, qa.2⟩).1.1.2)
          (mem_sphere_zero_iff_norm.mp (S2.seamParam l ⟨qa.1.1.1, qa.2⟩).1.2.2)
          (mem_closedBall_zero_iff.mp qa.1.2.2)).2.2]
        exact mem_ball_zero_iff.mp hqv
      rw [hvnorm] at hv_lt; exact lt_irrefl 1 hv_lt
  have hbasisA_sub_bdry (l : Fin g2) :
      range (S2.toThickened.basisA l).map ⊆ S2.torusMap l '' modelPuncturedTorus4D \ int' := by
    rintro _ ⟨p, rfl⟩
    rw [S2.basisA_eq l p]
    refine ⟨⟨torusBasisAMap p, torusBasisAMap_mem_torus_tb p, rfl⟩,
      hnot_int_of_normV_one l (torusBasisAMap p) (torusBasisAMap_mem_torus_tb p) ?_⟩
    rw [torusBasisAMap_invV_tb p, norm_rotAngle2D, norm_torusBaseE0]
  have hbasisB_sub_bdry (l : Fin g2) :
      range (S2.toThickened.basisB l).map ⊆ S2.torusMap l '' modelPuncturedTorus4D \ int' := by
    rintro _ ⟨p, rfl⟩
    rw [S2.basisB_eq l p]
    refine ⟨⟨torusBasisBMap p, torusBasisBMap_mem_torus_tb p, rfl⟩,
      hnot_int_of_normV_one l (torusBasisBMap p) (torusBasisBMap_mem_torus_tb p) ?_⟩
    rw [torusBasisBMap_invV_tb p, norm_rotAngle2D, norm_torusAntiE0]
  let T' : ThickenedSurface4D b_thin :=
    { genus := g2
      thickening := thick'
      isCompact_thickening := hthick'_cpt
      disjoint_K := hthick'_disjK
      bdry_subset := by
        rintro _ ⟨p, rfl⟩
        left
        refine ⟨handleToEuc4 p.1, ⟨p.1, outerAnnulus_subset_puncturedDiscBase g2 hg2 (by
          change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num), rfl⟩,
          hagrees_b' p⟩
      intSet := int'
      isOpen_intSet := hint'_open
      intSet_subset := hint'_sub
      coreSurface := core'
      isCompact_coreSurface := hcore'_cpt
      coreSurface_subset := union_subset
        ((image_mono (image_mono inter_subset_left)).trans subset_union_left)
        ((iUnion_mono fun l => image_mono (f := S2.torusMap l) (by
          rintro _ ⟨q, hq, rfl⟩
          exact ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, mem_univ _⟩, rfl⟩)).trans subset_union_right)
      isSmooth2DTrace_core := hcore'_trace
      core_bdry_subset := by
        rintro _ ⟨θ, -, rfl⟩
        let p : attachingRegion := ⟨(boundaryS1ToD2 θ, ⟨0, mem_closedBall_self zero_le_one⟩), θ.2⟩
        left
        refine ⟨handleToEuc4 p.1, ⟨p.1, ⟨outerAnnulus_subset_puncturedDiscBase g2 hg2 (by
          change (1 / 4 : ℝ) ≤ ‖(θ : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp θ.2]; norm_num), rfl⟩, rfl⟩,
          hagrees_b' p⟩
      basisA := S2.toThickened.basisA
      basisB := S2.toThickened.basisB
      basisA_subset := fun l => ((hbasisA_sub_bdry l).trans sdiff_subset).trans
        ((subset_iUnion (fun i => S2.torusMap i '' modelPuncturedTorus4D) l).trans subset_union_right)
      basisB_subset := fun l => ((hbasisB_sub_bdry l).trans sdiff_subset).trans
        ((subset_iUnion (fun i => S2.torusMap i '' modelPuncturedTorus4D) l).trans subset_union_right)
      basis_pairwiseDisjoint := S2.toThickened.basis_pairwiseDisjoint }
  let S2_ext : SmoothModelSurfaceStage4D b_thin :=
    { toThickened := T'
      genus_pos := hg2
      baseMap := baseMap'
      baseOpenDom := baseOpenDom'
      isOpen_baseOpenDom := hbaseDom'_open
      contMDiffOn_baseMap := hbase_cd'
      bij_fderiv_baseMap := hbase_bij'
      base_subset_dom := hbase_sub_dom'
      injOn_base := hbase_inj'
      agrees_b := hagrees_b'
      torusMap := S2.torusMap
      torusOpenDom := S2.torusOpenDom
      isOpen_torusOpenDom := S2.isOpen_torusOpenDom
      contMDiffOn_torusMap := S2.contMDiffOn_torusMap
      bij_fderiv_torusMap := S2.bij_fderiv_torusMap
      torus_subset_dom := S2.torus_subset_dom
      injOn_torus := S2.injOn_torus
      torus_pw_disjoint := S2.torus_pw_disjoint
      seamParam := S2.seamParam
      seam_glue := hseam_glue'
      base_inter_torus := hbase_inter_torus'
      thickening_eq := rfl
      intSet_eq := rfl
      coreSurface_eq := rfl
      basisA_subset_bdry := hbasisA_sub_bdry
      basisB_subset_bdry := hbasisB_sub_bdry
      basisA_eq := S2.basisA_eq
      basisB_eq := S2.basisB_eq }
  -- Prove `S2_ext.thickening ∩ S_thin.thickening = range b_thin.map`:
  have hinter : thick' ∩ S_thin.toThickened.thickening = range b_thin.map := by
    apply Subset.antisymm
    · rintro y ⟨hy1, hy2⟩
      rcases hy1 with ⟨z, hzK, rfl⟩ | hT
      · let rz := radExpand4D z
        have hrz_v : ‖(euc4ToEuc2Prod rz).2‖ ≤ 1 := by
          simp only [rz, radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hKin_v z hzK
        by_cases h1 : ‖(euc4ToEuc2Prod rz).1‖ ≤ 1 - δ
        · have hF : F_glue rz = S2.baseMap rz := hFg_in rz (hbase_sub_dom' hzK) h1
          have hrzK : rz ∈ K_in := by
            rcases hrad_maps_Kin z hzK with hK | hB
            · exact hK
            · linarith [hB.1]
          have hS2 : S2.baseMap rz ∈ S2.toThickened.thickening := by
            rw [S2.thickening_eq]; exact Or.inl ⟨rz, hrzK, rfl⟩
          have hS : S2.baseMap rz ∈ S.toThickened.thickening :=
            S.thinNormal_thickening_subset ρ hρ0 hρ1.le lam hlam_cd hlam_lo hlam_hi hlam_bdy hlam_seam (by rwa [← hF])
          have hb : S2.baseMap rz ∈ range b_orig.map := by rw [← hS2_inter]; exact ⟨hS2, hS⟩
          exact False.elim (Set.disjoint_left.mp hOrig_disj_Sthin hb (by rwa [← hF]))
        · push Not at h1
          by_cases h2 : ‖(euc4ToEuc2Prod rz).1‖ ≤ 1
          · exact False.elim ((hFg_seam rz h1.le h2 hrz_v).2 (Or.inl hy2))
          · push Not at h2
            have hrz_hi : ‖(euc4ToEuc2Prod rz).1‖ ≤ 5 / 4 := by
              simp only [rz, radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4]
              exact norm_radExpand2D_le_five_fourths (hKin_le1 z hzK)
            obtain ⟨w', hw', hEq'⟩ := hFg_img rz h2.le (by linarith) hrz_v
            rw [hBand_eq] at hw'
            have hw'_eq54 : ‖(euc4ToEuc2Prod w').1‖ = 5 / 4 := by
              by_contra hne
              have hlt : ‖(euc4ToEuc2Prod w').1‖ < 5 / 4 := lt_of_le_of_ne hw'.2.1 hne
              have hgt : ρ < ‖torusThickInvV (thinCollarModel4D ρ side w')‖ :=
                thinCollarModel4D_normV_gt_of_lt hρ0 hρ_lt1 side hw'.1 hlt hw'.2.2
              have hnot : S.torusMap j (thinCollarModel4D ρ side w') ∉ S_thin.toThickened.thickening :=
                thinNormal_exposedShell_notMem_of_mem S ρ hρ0 hρ1.le lam hlam_cd hlam_lo hlam_hi
                  hlam_bdy hlam_seam j (hBand_tor w' hw') hgt
              exact hnot (by change F_out w' ∈ _; rw [hEq']; exact hy2)
            have hw'_out : F_glue w' = F_out w' :=
              hFg_out w' (hKinOut_W (Or.inr (by rw [hBand_eq]; exact hw'))) (by rw [hw'_eq54]; norm_num)
            have hrz_eq_w' : rz = w' :=
              hFg_inj (by rw [hBand_eq]; exact hrad_maps_Kin z hzK)
                (Or.inr (by rw [hBand_eq]; exact hw')) (hEq'.symm.trans hw'_out.symm)
            have hz1 : ‖(euc4ToEuc2Prod z).1‖ = 1 := by
              have h54 : ‖radExpand2D (euc4ToEuc2Prod z).1‖ = 5 / 4 := by
                have h := congrArg (fun x => ‖(euc4ToEuc2Prod x).1‖) hrz_eq_w'
                simpa only [rz, radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4, hw'_eq54] using h
              exact (norm_radExpand2D_eq_five_fourths_iff (hKin_le1 z hzK)).mp h54
            let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz1.le⟩,
              ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr (hKin_v z hzK)⟩),
              mem_sphere_zero_iff_norm.mpr hz1⟩
            refine ⟨p, ?_⟩
            rw [← hagrees_b' p]; congr 1
            exact euc2ProdToEuc4_euc4ToEuc2Prod z
      · have hS2 : y ∈ S2.toThickened.thickening := by rw [S2.thickening_eq]; exact Or.inr hT
        have hS : y ∈ S.toThickened.thickening :=
          S.thinNormal_thickening_subset ρ hρ0 hρ1.le lam hlam_cd hlam_lo hlam_hi hlam_bdy hlam_seam hy2
        have hb : y ∈ range b_orig.map := by rw [← hS2_inter]; exact ⟨hS2, hS⟩
        exact False.elim (Set.disjoint_left.mp hOrig_disj_Sthin hb hy2)
    · refine subset_inter T'.bdry_subset ?_
      cases side
      · exact S_thin.toThickened.basisA_subset j
      · exact S_thin.toThickened.basisB_subset j
  exact ⟨S2_ext, rfl, fun _ => rfl, hthick'_sub, hinter⟩

set_option maxHeartbeats 800000 in
/-- **Radial Collar Extension for an Immersed Top Cap (`CInfFramedDisc`)**:
Extends an immersed cap `C : CInfFramedDisc (S.basis{A,B} j)` across the exposed radial collar
`thinCollarModel4D ρ side` to attach cleanly onto `(S.thinNormal ρ ...).basis{A,B} j`, preserving
smooth immersion regularity (`bij_fderiv`), `cap_open_disjoint_body`, `cap_dp_open`, and
`cap_finite_dp`! -/
theorem CInfFramedDisc.exists_extendByRadialCollar
    {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (j : Fin S.toThickened.genus) (side : Bool)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (lam : Euc2 → ℝ) (hlam_cd : ContDiff ℝ ∞ lam)
    (hlam_lo : ∀ u, ρ ≤ lam u) (hlam_hi : ∀ u, lam u ≤ 1)
    (hlam_bdy : ∀ u ∈ BoundaryS1, lam u = 1)
    (hlam_seam : ∀ l : Fin S.toThickened.genus, ∀ u : Euc2,
      ‖u - punctureCenter S.toThickened.genus l‖ = punctureRadius S.toThickened.genus → lam u = ρ)
    (C : CInfFramedDisc (if side then S.toThickened.basisB j else S.toThickened.basisA j))
    (hC_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (C.extMap (handleToEuc4 p)) ∘ C.extMap) (handleToEuc4 p)))
    (hC_open_disj : Disjoint (C.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (hC_dp_open : ∀ x y : ClosedD2, x ≠ y → C.core x = C.core y →
      (x : Euc2) ∈ OpenD2 ∧ (y : Euc2) ∈ OpenD2)
    (hC_finite_dp : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.core p.1 = C.core p.2}.Finite)
    (V_seam : Set M) (hV_open : IsOpen V_seam) (hV_disjK : Disjoint V_seam K)
    (hSeam_V : range (if side then S.toThickened.basisB j else S.toThickened.basisA j).map ⊆ V_seam) :
    let S_thin := S.thinNormal ρ hρ0 hρ1.le lam hlam_cd hlam_lo hlam_hi hlam_bdy hlam_seam
    let b_thin := if side then S_thin.toThickened.basisB j else S_thin.toThickened.basisA j
    ∃ C_ext : CInfFramedDisc b_thin,
      (C_ext.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        (C.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∪
          (S.torusMap j '' (thinCollarModel4D ρ side ''
            (thinCollarBand ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 5 / 4}))) ∪ V_seam) ∧
      Disjoint (C_ext.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        S_thin.toThickened.thickening ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (C_ext.extMap (handleToEuc4 p)) ∘ C_ext.extMap) (handleToEuc4 p))) ∧
      (∀ x y : ClosedD2, x ≠ y → C_ext.core x = C_ext.core y →
        (x : Euc2) ∈ OpenD2 ∧ (y : Euc2) ∈ OpenD2) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C_ext.core p.1 = C_ext.core p.2}.Finite := by
  classical
  have hρ_lt1 : ρ < 1 := hρ1
  let S_thin := S.thinNormal ρ hρ0 hρ1.le lam hlam_cd hlam_lo hlam_hi hlam_bdy hlam_seam
  let b_orig := if side then S.toThickened.basisB j else S.toThickened.basisA j
  let b_thin := if side then S_thin.toThickened.basisB j else S_thin.toThickened.basisA j
  -- Build a temporary `SmoothCap4D b_orig` to get `exists_open_bij_fderiv`:
  let C_cap : SmoothCap4D b_orig :=
    { disc := C
      bij_fderiv := hC_bij
      open_disj_bdy := hC_open_disj.mono_right (by
        cases side
        · exact S.toThickened.basisA_subset j
        · exact S.toThickened.basisB_subset j) }
  obtain ⟨U_C, hUC_open, hUC_sub, hUC_bij⟩ := C_cap.exists_open_bij_fderiv
  -- Step 1: Compact boundary `K_bdry = S¹ × D²` has an open neighborhood `W_bdry` where `C.extMap` is injective:
  let K_bdry : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKbdry_cpt : IsCompact K_bdry := by
    have hEq : K_bdry = euc2ProdToEuc4 '' (sphere (0 : Euc2) 1 ×ˢ closedBall (0 : Euc2) 1) := by
      ext z; constructor
      · intro hz
        exact ⟨euc4ToEuc2Prod z, ⟨mem_sphere_zero_iff_norm.mpr hz.1, mem_closedBall_zero_iff.mpr hz.2⟩,
          euc2ProdToEuc4_euc4ToEuc2Prod z⟩
      · rintro ⟨q, hq, rfl⟩
        change _ = 1 ∧ _ ≤ 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        exact ⟨mem_sphere_zero_iff_norm.mp hq.1, mem_closedBall_zero_iff.mp hq.2⟩
    rw [hEq]
    exact ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous
  have hKbdry_UC : K_bdry ⊆ U_C := fun z hz => hUC_sub ⟨hz.1.le, hz.2⟩
  have hKbdry_inj : Set.InjOn C.extMap K_bdry := fun z₁ hz₁ z₂ hz₂ hEq => by
    let p₁ : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z₁).1, mem_closedBall_zero_iff.mpr hz₁.1.le⟩,
      ⟨(euc4ToEuc2Prod z₁).2, mem_closedBall_zero_iff.mpr hz₁.2⟩), mem_sphere_zero_iff_norm.mpr hz₁.1⟩
    let p₂ : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z₂).1, mem_closedBall_zero_iff.mpr hz₂.1.le⟩,
      ⟨(euc4ToEuc2Prod z₂).2, mem_closedBall_zero_iff.mpr hz₂.2⟩), mem_sphere_zero_iff_norm.mpr hz₂.1⟩
    have h1 : b_orig.map p₁ = b_orig.map p₂ := by
      rw [← C.agrees_boundary p₁, ← C.agrees_boundary p₂, ← C.extMap_eq p₁.1, ← C.extMap_eq p₂.1]
      have hp1_eq : handleToEuc4 p₁.1 = z₁ := euc2ProdToEuc4_euc4ToEuc2Prod z₁
      have hp2_eq : handleToEuc4 p₂.1 = z₂ := euc2ProdToEuc4_euc4ToEuc2Prod z₂
      rw [hp1_eq, hp2_eq]; exact hEq
    have hp := b_orig.isEmbedding.injective h1
    calc z₁ = handleToEuc4 p₁.1 := (euc2ProdToEuc4_euc4ToEuc2Prod z₁).symm
      _ = handleToEuc4 p₂.1 := congrArg (fun p : attachingRegion => handleToEuc4 p.1) hp
      _ = z₂ := euc2ProdToEuc4_euc4ToEuc2Prod z₂
  obtain ⟨W_bdry, _, hWbdry_open, hKbdry_W, _, hC_inj_W, _, _, _, _⟩ :=
    exists_open_diffeo_of_compact_injOn hUC_open hKbdry_cpt hKbdry_UC
      C.contMDiff_extMap.contMDiffOn hUC_bij hKbdry_inj
  -- Extract `η ∈ (0, 1/2)` such that `{1 - η ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1} ⊆ W_bdry`:
  have hη_exists : ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      {z : Euc4 | 1 - η ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ W_bdry := by
    let K_bad : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} \ W_bdry
    have hHandle_cpt : IsCompact {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
      have hEq : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} =
          euc2ProdToEuc4 '' (closedBall (0 : Euc2) 1 ×ˢ closedBall (0 : Euc2) 1) := by
        ext z; constructor
        · intro hz; exact ⟨euc4ToEuc2Prod z, ⟨mem_closedBall_zero_iff.mpr hz.1, mem_closedBall_zero_iff.mpr hz.2⟩,
            euc2ProdToEuc4_euc4ToEuc2Prod z⟩
        · rintro ⟨q, hq, rfl⟩; change _ ≤ 1 ∧ _ ≤ 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          exact ⟨mem_closedBall_zero_iff.mp hq.1, mem_closedBall_zero_iff.mp hq.2⟩
      rw [hEq]
      exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous
    have hKbad_cpt : IsCompact K_bad := hHandle_cpt.diff hWbdry_open
    by_cases hne : K_bad.Nonempty
    · obtain ⟨z0, hz0, hmax⟩ := hKbad_cpt.exists_isMaxOn hne
        (continuous_norm.comp euc4FstCLM.continuous).continuousOn
      have hz0_lt : ‖(euc4ToEuc2Prod z0).1‖ < 1 := lt_of_le_of_ne hz0.1.1 fun hEq =>
        hz0.2 (hKbdry_W ⟨hEq, hz0.1.2⟩)
      refine ⟨min (1 / 4) ((1 - ‖(euc4ToEuc2Prod z0).1‖) / 2), lt_min (by norm_num) (by linarith),
        (min_le_left _ _).trans_lt (by norm_num), fun z hz => ?_⟩
      by_contra hnot
      have hle : ‖(euc4ToEuc2Prod z).1‖ ≤ ‖(euc4ToEuc2Prod z0).1‖ := hmax ⟨⟨hz.2.1, hz.2.2⟩, hnot⟩
      have hmin := min_le_right (1 / 4 : ℝ) ((1 - ‖(euc4ToEuc2Prod z0).1‖) / 2)
      have hz1 : 1 - min (1 / 4) ((1 - ‖(euc4ToEuc2Prod z0).1‖) / 2) ≤ ‖(euc4ToEuc2Prod z).1‖ := hz.1
      linarith
    · rw [not_nonempty_iff_eq_empty] at hne
      refine ⟨1 / 4, by norm_num, by norm_num, fun z hz => ?_⟩
      by_contra hnot
      have hmem : z ∈ K_bad := ⟨⟨hz.2.1, hz.2.2⟩, hnot⟩
      rw [hne] at hmem; exact hmem
  obtain ⟨η, hη0, hη_half, hAη_W⟩ := hη_exists
  -- Step 2: Bound the finite double-point radii strictly below `1`:
  have hrdp_exists : ∃ r_dp : ℝ, 1 / 2 ≤ r_dp ∧ r_dp < 1 ∧
      ∀ x y : ClosedD2, x ≠ y → C.core x = C.core y → ‖(x : Euc2)‖ ≤ r_dp := by
    let DP1 : Set ClosedD2 := Prod.fst '' {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.core p.1 = C.core p.2}
    have hDP1_fin : DP1.Finite := hC_finite_dp.image Prod.fst
    let S_fin : Finset ClosedD2 := hDP1_fin.toFinset
    by_cases hne : S_fin.Nonempty
    · let r_max : ℝ := S_fin.sup' hne fun x => ‖(x : Euc2)‖
      have hrmax_lt : r_max < 1 := by
        rw [Finset.sup'_lt_iff]
        intro x hx
        rcases hDP1_fin.mem_toFinset.mp hx with ⟨⟨x', y'⟩, ⟨hneq, hEq⟩, rfl⟩
        exact mem_ball_zero_iff.mp (hC_dp_open x' y' hneq hEq).1
      refine ⟨max (1 / 2) r_max, le_max_left _ _, max_lt (by norm_num) hrmax_lt, fun x y hneq hEq => ?_⟩
      have hx_mem : x ∈ S_fin := hDP1_fin.mem_toFinset.mpr ⟨(x, y), ⟨hneq, hEq⟩, rfl⟩
      exact (Finset.le_sup' (f := fun z : ClosedD2 => ‖(z : Euc2)‖) hx_mem).trans (le_max_right _ _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1 / 2, le_rfl, by norm_num, fun x y hneq hEq => ?_⟩
      have hx_mem : x ∈ S_fin := hDP1_fin.mem_toFinset.mpr ⟨(x, y), ⟨hneq, hEq⟩, rfl⟩
      rw [hne] at hx_mem; exact False.elim (Finset.notMem_empty _ hx_mem)
  obtain ⟨r_dp, hrdp_lo, hrdp_lt1, hrdp_bound⟩ := hrdp_exists
  let r₀ : ℝ := max (1 - η) ((r_dp + 1) / 2)
  have hr0_lo : 1 / 2 < r₀ := by
    dsimp [r₀]; exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hr0_lt1 : r₀ < 1 := max_lt (by linarith) (by linarith)
  have hr0_ge_η : 1 - η ≤ r₀ := le_max_left _ _
  have hr0_gt_dp : r_dp < r₀ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  -- Choose radial stretch parameter `A = 4 / (1 - r₀²)` so `r_mid = √((1+A)/(4+A)) ∈ (r₀, 1)`:
  let A : ℝ := 4 / (1 - r₀ ^ 2)
  have h1r0 : 0 < 1 - r₀ ^ 2 := by nlinarith
  have hA : 0 < A := div_pos (by norm_num) h1r0
  let r_mid : ℝ := Real.sqrt ((1 + A) / (4 + A))
  have hrmid_lt1 : r_mid < 1 := by
    dsimp [r_mid]
    rw [Real.sqrt_lt' (by norm_num), one_pow, div_lt_one (by linarith)]
    linarith
  have hrmid_gt_r0 : r₀ < r_mid := by
    have hsq : r₀ ^ 2 < (1 + A) / (4 + A) := by
      rw [lt_div_iff₀ (by linarith)]
      have hA_mul : A * (1 - r₀ ^ 2) = 4 := div_mul_cancel₀ 4 h1r0.ne'
      nlinarith
    calc r₀ = Real.sqrt (r₀ ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ < r_mid := Real.sqrt_lt_sqrt (sq_nonneg r₀) hsq
  -- Step 3: Glue `F_in := C.extMap ∘ radStretch4D A` on `K_in = {1/2 ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1}` with `F_out`:
  let F_in : Euc4 → M := C.extMap ∘ radStretch4D A
  let Uin : Set Euc4 := radStretch4D A ⁻¹' U_C
  have hUin_open : IsOpen Uin := hUC_open.preimage (contDiff_radStretch4D hA).continuous
  have hFin_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_in Uin :=
    C.contMDiff_extMap.contMDiffOn.comp (contDiff_radStretch4D hA).contMDiff.contMDiffOn fun _ hz => hz
  have hFin_bij : ∀ z ∈ Uin, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_in z) ∘ F_in) z) := by
    intro z hz
    let c := chartAt Euc4 (C.extMap (radStretch4D A z))
    have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (C.extMap (radStretch4D A z)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    have hcd : ContDiffAt ℝ ∞ (c ∘ C.extMap) (radStretch4D A z) :=
      contMDiffAt_iff_contDiffAt.mp (hc.comp _ C.contMDiff_extMap.contMDiffAt)
    change Function.Bijective (fderiv ℝ ((c ∘ C.extMap) ∘ radStretch4D A) z)
    rw [fderiv_comp z (hcd.differentiableAt (by simp)) ((contDiff_radStretch4D hA).differentiable (by simp) z)]
    exact (hUC_bij _ hz).comp (radStretch4D_bijective_fderiv hA z)
  let K_in : Set Euc4 := {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
    ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKin_cpt : IsCompact K_in := by
    have hcl : IsClosed K_in :=
      (isClosed_le continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        ((isClosed_le (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
          (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
    have hbd : Bornology.IsBounded K_in :=
      (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 3)).subset fun z hz => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
            EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
        nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2,
          hz.2.1, hz.2.2]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hHandle_Uin : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ Uin := by
    intro z hz
    refine hUC_sub ⟨?_, ?_⟩
    · simp only [radStretch4D, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact (radStretch2D_norm_le_one_iff hA _).mpr hz.1
    · simp only [radStretch4D, euc4ToEuc2Prod_euc2ProdToEuc4]; exact hz.2
  have hKin_Uin : K_in ⊆ Uin := fun z hz => hHandle_Uin ⟨hz.2.1, hz.2.2⟩
  have hKin_maps_W : ∀ z ∈ K_in, radStretch4D A z ∈ W_bdry := fun z hz => by
    apply hAη_W
    have hnorm_ge : 1 - η ≤ ‖radStretch2D A (euc4ToEuc2Prod z).1‖ :=
      hr0_ge_η.trans (hrmid_gt_r0.le.trans (radStretch2D_norm_ge_of_ge_half hA hz.1))
    have hnorm_le : ‖radStretch2D A (euc4ToEuc2Prod z).1‖ ≤ 1 :=
      (radStretch2D_norm_le_one_iff hA _).mpr hz.2.1
    change 1 - η ≤ ‖(euc4ToEuc2Prod (radStretch4D A z)).1‖ ∧
      ‖(euc4ToEuc2Prod (radStretch4D A z)).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod (radStretch4D A z)).2‖ ≤ 1
    simp only [radStretch4D, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨hnorm_ge, hnorm_le, hz.2.2⟩
  have hFin_inj : Set.InjOn F_in K_in := fun z₁ hz₁ z₂ hz₂ hEq =>
    radStretch4D_injective hA (hC_inj_W (hKin_maps_W z₁ hz₁) (hKin_maps_W z₂ hz₂) hEq)
  let F_out : Euc4 → M := S.torusMap j ∘ thinCollarModel4D ρ side
  let Uout : Set Euc4 := thinCollarDom ρ ∩ (thinCollarModel4D ρ side) ⁻¹' S.torusOpenDom j
  have hUout_open : IsOpen Uout :=
    (thinCollarModel4D_contDiffOn ρ side).continuousOn.isOpen_inter_preimage
      (isOpen_thinCollarDom ρ) (S.isOpen_torusOpenDom j)
  have hBand_dom : thinCollarBand ⊆ thinCollarDom ρ := fun z hz =>
    thinCollarDom_of_band hρ0 hρ_lt1 hz.1 hz.2.1 hz.2.2
  have hBand_tor : ∀ z ∈ thinCollarBand, thinCollarModel4D ρ side z ∈ modelPuncturedTorus4D :=
    fun z hz => thinCollarModel4D_mem_torus hρ0 hρ_lt1 side hz.1 hz.2.1 hz.2.2
  have hBand_Uout : thinCollarBand ⊆ Uout := fun z hz =>
    ⟨hBand_dom hz, S.torus_subset_dom j (hBand_tor z hz)⟩
  have hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out Uout :=
    (S.contMDiffOn_torusMap j).comp
      ((thinCollarModel4D_contDiffOn ρ side).contMDiffOn.mono inter_subset_left) fun _ hz => hz.2
  have hFout_bij : ∀ z ∈ Uout, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z) := by
    intro z hz
    let c := chartAt Euc4 (S.torusMap j (thinCollarModel4D ρ side z))
    have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (S.torusMap j (thinCollarModel4D ρ side z)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    have hTcd : ContDiffAt ℝ ∞ (c ∘ S.torusMap j) (thinCollarModel4D ρ side z) :=
      contMDiffAt_iff_contDiffAt.mp (hc.comp _ ((S.contMDiffOn_torusMap j).contMDiffAt
        ((S.isOpen_torusOpenDom j).mem_nhds hz.2)))
    have hMcd := (thinCollarModel4D_contDiffOn ρ side).contDiffAt ((isOpen_thinCollarDom ρ).mem_nhds hz.1)
    change Function.Bijective (fderiv ℝ ((c ∘ S.torusMap j) ∘ thinCollarModel4D ρ side) z)
    rw [fderiv_comp z (hTcd.differentiableAt (by simp)) (hMcd.differentiableAt (by simp))]
    exact (S.bij_fderiv_torusMap j _ hz.2).comp (thinCollarModel4D_bijective_fderiv hρ_lt1 side hz.1)
  have hFout_inj : Set.InjOn F_out thinCollarBand := fun z₁ hz₁ z₂ hz₂ hEq =>
    thinCollarModel4D_injOn hρ_lt1 side (hBand_dom hz₁) (hBand_dom hz₂)
      (S.injOn_torus j (hBand_tor z₁ hz₁) (hBand_tor z₂ hz₂) hEq)
  have hAgree : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_in z = F_out z := by
    intro z hu hv
    have hstr : radStretch4D A z = z := by
      unfold radStretch4D
      rw [radStretch2D_eq_self_of_norm_eq_one hA hu, euc2ProdToEuc4_euc4ToEuc2Prod]
    change C.extMap (radStretch4D A z) = F_out z
    rw [hstr]
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv⟩), mem_sphere_zero_iff_norm.mpr hu⟩
    have hp : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [← hp, C.extMap_eq p.1, C.agrees_boundary p]
    change b_orig.map p = S.torusMap j (thinCollarModel4D ρ side (handleToEuc4 p.1))
    rw [thinCollarModel4D_at_one ρ side p]
    cases side <;> simp only [b_orig, Bool.false_eq_true, ↓reduceIte, S.basisA_eq, S.basisB_eq]
  have hFin_open_mem : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_in z ∈ C.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    intro z hu hv
    have hlt : ‖radStretch2D A (euc4ToEuc2Prod z).1‖ < 1 := (radStretch2D_norm_lt_one_iff hA _).mpr hu
    let p : StandardHandle := (⟨radStretch2D A (euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hlt.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv⟩)
    refine ⟨p, mem_ball_zero_iff.mpr hlt, ?_⟩
    rw [← C.extMap_eq p]; rfl
  have hDisj : Disjoint (F_in '' (K_in ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1}))
      (F_out '' thinCollarBand) := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, ⟨hzK, hzlt⟩, rfl⟩ ⟨w, hwB, hEq⟩
    have hmem_S : F_in z ∈ S.toThickened.thickening := by
      rw [← hEq, S.thickening_eq]
      exact Or.inr (mem_iUnion.mpr ⟨j, thinCollarModel4D ρ side w, hBand_tor w hwB, rfl⟩)
    exact Set.disjoint_left.mp hC_open_disj (hFin_open_mem z hzlt hzK.2.2) hmem_S
  -- Shrink `V_seam` to exclude `S_thin.toThickened.thickening` and `K_core_in := C.core '' {‖u‖ ≤ r_mid}`:
  let K_core_in : Set M := C.core '' {u : ClosedD2 | ‖(u : Euc2)‖ ≤ r_mid}
  have hKcore_cl : IsClosed K_core_in := by
    have hcl : IsClosed {u : ClosedD2 | ‖(u : Euc2)‖ ≤ r_mid} :=
      isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const
    have hD2_cpt : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact (hcl.isCompact.image C.core.continuous).isClosed
  have hKcore_sub_open : K_core_in ⊆ C.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (lt_of_le_of_lt hu hrmid_lt1), rfl⟩
  let V' : Set M := V_seam \ (S_thin.toThickened.thickening ∪ K_core_in)
  have hV'_open : IsOpen V' :=
    hV_open.sdiff (S_thin.toThickened.isCompact_thickening.isClosed.union hKcore_cl)
  have hOrig_disj_Sthin : Disjoint (range b_orig.map) S_thin.toThickened.thickening := by
    cases side
    · exact S.thinNormal_origBasisA_disjoint ρ hρ0 hρ1 lam hlam_cd hlam_lo hlam_hi hlam_bdy hlam_seam j
    · exact S.thinNormal_origBasisB_disjoint ρ hρ0 hρ1 lam hlam_cd hlam_lo hlam_hi hlam_bdy hlam_seam j
  have hOrig_disj_Kcore : Disjoint (range b_orig.map) K_core_in := by
    refine (hC_open_disj.mono hKcore_sub_open ?_).symm
    cases side
    · exact S.toThickened.basisA_subset j
    · exact S.toThickened.basisB_subset j
  have hSeam_V' : F_out '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V' := by
    rintro _ ⟨z, ⟨hu, hv⟩, rfl⟩
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hv⟩), mem_sphere_zero_iff_norm.mpr hu⟩
    have hEq : F_out z = b_orig.map p := by
      rw [← hAgree z hu hv]; change C.extMap (radStretch4D A z) = b_orig.map p
      have hstr : radStretch4D A z = handleToEuc4 p.1 := by
        unfold radStretch4D; rw [radStretch2D_eq_self_of_norm_eq_one hA hu]; rfl
      rw [hstr, C.extMap_eq p.1, C.agrees_boundary p]
    rw [hEq]
    exact ⟨hSeam_V ⟨p, rfl⟩, fun h => h.elim
      (Set.disjoint_left.mp hOrig_disj_Sthin ⟨p, rfl⟩)
      (Set.disjoint_left.mp hOrig_disj_Kcore ⟨p, rfl⟩)⟩
  have hBand_eq : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + (1 / 4 : ℝ) ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} = thinCollarBand := by
    ext z; simp only [thinCollarBand, mem_ofPred_eq]; rw [show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num]
  obtain ⟨δ, W, F_glue, hδ0, hδ8, hW_open, hUin_W, hKinOut_W, hFg_cd, hFg_bij,
    hFg_in, hFg_out, hFg_seam, hFg_img, hFg_inj⟩ :=
    glueSmooth4DAlongSeamWithInner_injOn (r_in := 1 / 2) (ε₀ := 1 / 4) (ρ := 1)
      le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl
      hUout_open hUin_open hV'_open hKin_cpt hKin_Uin
      (fun _ hz => hz.2.1) (fun _ hz => hz.2.2) subset_rfl
      (by rw [hBand_eq]; exact hBand_Uout)
      hFout_cd hFout_bij (by rw [hBand_eq]; exact hFout_inj)
      hFin_cd hFin_bij hFin_inj
      hAgree (by rw [hBand_eq]; exact hDisj) hSeam_V'
  -- Step 4: Compose with `radExpand4D` and extend smoothly from `W'` to all of `Euc4`:
  let G : Euc4 → M := F_glue ∘ radExpand4D
  let W' : Set Euc4 := radExpand4D ⁻¹' W
  have hW'_open : IsOpen W' := hW_open.preimage contDiff_radExpand4D.continuous
  have hHandle_W' : handleToEuc4 '' (univ : Set StandardHandle) ⊆ W' := by
    rintro _ ⟨p, -, rfl⟩
    change radExpand4D (handleToEuc4 p) ∈ W
    have hv : ‖(euc4ToEuc2Prod (radExpand4D (handleToEuc4 p))).2‖ ≤ 1 := by
      simp only [radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_handleToEuc4]
      exact mem_closedBall_zero_iff.mp p.2.2
    by_cases h1 : ‖(euc4ToEuc2Prod (radExpand4D (handleToEuc4 p))).1‖ ≤ 1 - δ
    · have hu_le : ‖(euc4ToEuc2Prod (radExpand4D (handleToEuc4 p))).1‖ ≤ 1 := by linarith
      exact hUin_W _ (hHandle_Uin ⟨hu_le, hv⟩) h1
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod (radExpand4D (handleToEuc4 p))).1‖ ≤ 1
      · exact hKinOut_W (Or.inl ⟨by linarith, h2, hv⟩)
      · push Not at h2
        have hhi : ‖(euc4ToEuc2Prod (radExpand4D (handleToEuc4 p))).1‖ ≤ 5 / 4 := by
          simp only [radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_handleToEuc4]
          exact norm_radExpand2D_le_five_fourths (mem_closedBall_zero_iff.mp p.1.2)
        exact hKinOut_W (Or.inr ⟨h2.le, by linarith, hv⟩)
  have hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G W' :=
    hFg_cd.comp contDiff_radExpand4D.contMDiff.contMDiffOn fun _ hz => hz
  have hG_bij : ∀ z ∈ W', Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z) := by
    intro z hz
    let c := chartAt Euc4 (F_glue (radExpand4D z))
    have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (F_glue (radExpand4D z)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Euc4 _)
    have hcd : ContDiffAt ℝ ∞ (c ∘ F_glue) (radExpand4D z) :=
      contMDiffAt_iff_contDiffAt.mp (hc.comp _ (hFg_cd.contMDiffAt (hW_open.mem_nhds hz)))
    change Function.Bijective (fderiv ℝ ((c ∘ F_glue) ∘ radExpand4D) z)
    rw [fderiv_comp z (hcd.differentiableAt (by simp)) (contDiff_radExpand4D.differentiable (by simp) z)]
    exact (hFg_bij _ hz).comp (radExpand4D_bijective_fderiv z)
  obtain ⟨Gglob, hGlob_cd, hGlob_ev, hGlob_eq⟩ :=
    extend_contMDiffOn_standardHandle_to_euc4 hW'_open hHandle_W' hG_cd
  have hGlob_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Gglob (handleToEuc4 p)) ∘ Gglob) (handleToEuc4 p)) := by
    intro p
    have hev : (chartAt Euc4 (Gglob (handleToEuc4 p)) ∘ Gglob) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (G (handleToEuc4 p)) ∘ G) := by
      rw [hGlob_eq p]
      exact (hGlob_ev (handleToEuc4 p) ⟨p, mem_univ p, rfl⟩).mono fun y hy => congrArg _ hy
    rw [hev.fderiv_eq]
    exact hG_bij _ (hHandle_W' ⟨p, mem_univ p, rfl⟩)
  have hGlob_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p,
      Set.InjOn (fun q : StandardHandle => Gglob (handleToEuc4 q)) U := by
    intro p
    let z₀ := handleToEuc4 p
    let e := chartAt Euc4 (Gglob z₀)
    have hcd : ContDiffAt ℝ ∞ (e ∘ Gglob) z₀ :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ hGlob_cd.contMDiffAt)
    let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ Gglob) z₀)
      (LinearMap.ker_eq_bot.mpr (hGlob_bij p).1) (LinearMap.range_eq_top.mpr (hGlob_bij p).2)
    have hstrict : HasStrictFDerivAt (e ∘ Gglob) (L : Euc4 →L[ℝ] Euc4) z₀ :=
      hcd.hasStrictFDerivAt_fderiv (by simp)
    let ph := hstrict.toOpenPartialHomeomorph (e ∘ Gglob)
    refine ⟨handleToEuc4 ⁻¹' ph.source, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds
      (ph.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source), fun q₁ hq₁ q₂ hq₂ hEq => ?_⟩
    exact isEmbedding_handleToEuc4.injective (ph.injOn hq₁ hq₂ (congrArg e hEq))
  have hGlob_bdry : ∀ p : attachingRegion, Gglob (handleToEuc4 p.1) = b_thin.map p := by
    intro p
    rw [hGlob_eq p.1]
    have hp1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hrad : radExpand4D (handleToEuc4 p.1) = euc2ProdToEuc4 ((5 / 4 : ℝ) • p.1.1.1, p.1.2.1) := by
      simp [radExpand4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
        radExpand2D_eq_five_fourths_of_ge (by linarith : (7 / 8 : ℝ) ≤ ‖(p.1.1 : Euc2)‖)]
    have hn54 : ‖(euc4ToEuc2Prod (radExpand4D (handleToEuc4 p.1))).1‖ = 5 / 4 := by
      rw [hrad, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hp1, mul_one]
    change F_glue (radExpand4D (handleToEuc4 p.1)) = b_thin.map p
    rw [hFg_out _ (hHandle_W' ⟨p.1, mem_univ p.1, rfl⟩) (by rw [hn54]; norm_num), hrad]
    change S.torusMap j (thinCollarModel4D ρ side (euc2ProdToEuc4 ((5 / 4 : ℝ) • p.1.1.1, p.1.2.1))) = b_thin.map p
    rw [thinCollarModel4D_at_five_fourths ρ side p]
    cases side
    · simp only [b_thin, S_thin, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [b_thin, S_thin, ↓reduceIte]; rfl
  -- Open interior membership & disjointness from `S_thin.toThickened.thickening` and `K`:
  have hGlob_open_props : ∀ p : StandardHandle, (p.1 : Euc2) ∈ OpenD2 →
      Gglob (handleToEuc4 p) ∈
        (C.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2}) ∪
          (S.torusMap j '' (thinCollarModel4D ρ side ''
            (thinCollarBand ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 5 / 4}))) ∪ V_seam ∧
      Gglob (handleToEuc4 p) ∉ S_thin.toThickened.thickening ∧
      Gglob (handleToEuc4 p) ∉ K := by
    intro p hp
    rw [hGlob_eq p]
    let rz := radExpand4D (handleToEuc4 p)
    have hrz_W : rz ∈ W := hHandle_W' ⟨p, mem_univ p, rfl⟩
    have hrz_v : ‖(euc4ToEuc2Prod rz).2‖ ≤ 1 := by
      simp only [rz, radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_handleToEuc4]
      exact mem_closedBall_zero_iff.mp p.2.2
    have hrz_lt54 : ‖(euc4ToEuc2Prod rz).1‖ < 5 / 4 := by
      have hp_lt : ‖(p.1 : Euc2)‖ < 1 := mem_ball_zero_iff.mp hp
      have hle := norm_radExpand2D_le_five_fourths hp_lt.le
      refine lt_of_le_of_ne (by simpa [rz, radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_handleToEuc4] using hle) ?_
      intro hEq
      have h1 : ‖(p.1 : Euc2)‖ = 1 :=
        (norm_radExpand2D_eq_five_fourths_iff hp_lt.le).mp
          (by simpa [rz, radExpand4D, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_handleToEuc4] using hEq)
      linarith
    change F_glue rz ∈ _ ∧ F_glue rz ∉ _ ∧ F_glue rz ∉ K
    by_cases h1 : ‖(euc4ToEuc2Prod rz).1‖ ≤ 1 - δ
    · rw [hFg_in rz hrz_W h1]
      have hmem := hFin_open_mem rz (by linarith) hrz_v
      refine ⟨Or.inl (Or.inl hmem), ?_, ?_⟩
      · intro hSthin
        exact Set.disjoint_left.mp hC_open_disj hmem
          (S.thinNormal_thickening_subset ρ hρ0 hρ1.le lam hlam_cd hlam_lo hlam_hi hlam_bdy hlam_seam hSthin)
      · exact fun hK => Set.disjoint_left.mp C.disjoint_K (image_subset_range _ _ hmem) hK
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod rz).1‖ ≤ 1
      · have hV := hFg_seam rz h1.le h2 hrz_v
        exact ⟨Or.inr hV.1, fun hSthin => hV.2 (Or.inl hSthin),
          fun hK => Set.disjoint_left.mp hV_disjK hV.1 hK⟩
      · push Not at h2
        obtain ⟨w', hw', hEq'⟩ := hFg_img rz h2.le (by linarith) hrz_v
        rw [hBand_eq] at hw'
        have hw'_lt54 : ‖(euc4ToEuc2Prod w').1‖ < 5 / 4 := by
          refine lt_of_le_of_ne hw'.2.1 fun hEq54 => ?_
          have hw'_out : F_glue w' = F_out w' :=
            hFg_out w' (hKinOut_W (Or.inr (by rw [hBand_eq]; exact hw'))) (by rw [hEq54]; norm_num)
          have hrz_eq : rz = w' :=
            hFg_inj (Or.inr ⟨h2.le, by linarith, hrz_v⟩) (Or.inr (by rw [hBand_eq]; exact hw'))
              (hEq'.symm.trans hw'_out.symm)
          rw [hrz_eq, hEq54] at hrz_lt54; exact lt_irrefl _ hrz_lt54
        refine ⟨Or.inl (Or.inr ⟨thinCollarModel4D ρ side w', ⟨w', ⟨hw', hw'_lt54⟩, rfl⟩, hEq'⟩), ?_, ?_⟩
        · rw [← hEq']
          exact thinNormal_exposedShell_notMem_of_mem S ρ hρ0 hρ1.le lam hlam_cd hlam_lo hlam_hi
            hlam_bdy hlam_seam j (hBand_tor w' hw')
            (thinCollarModel4D_normV_gt_of_lt hρ0 hρ_lt1 side hw'.1 hw'_lt54 hw'.2.2)
        · rw [← hEq']
          intro hK
          exact Set.disjoint_left.mp S.toThickened.disjoint_K
            (by rw [S.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j, thinCollarModel4D ρ side w', hBand_tor w' hw', rfl⟩))
            hK
  let C_ext : CInfFramedDisc b_thin :=
    { framing := ⟨fun p => Gglob (handleToEuc4 p), hGlob_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := hGlob_bdry
      disjoint_K := by
        rw [Set.disjoint_left]
        rintro _ ⟨p, rfl⟩ hK
        by_cases hp : (p.1 : Euc2) ∈ OpenD2
        · exact (hGlob_open_props p hp).2.2 hK
        · have hp1 : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
            (le_of_not_gt (by simpa [OpenD2, mem_ball_zero_iff] using hp))
          have hbd : Gglob (handleToEuc4 p) = b_thin.map ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩ :=
            hGlob_bdry ⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩
          exact Set.disjoint_left.mp b_thin.disjoint_obstacle ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, hbd.symm⟩ hK
      locally_injective := hGlob_inj
      extMap := Gglob
      contMDiff_extMap := hGlob_cd
      extMap_eq := fun _ => rfl }
  -- Step 5: Exact characterization of double points of `C_ext.core`:
  have hCore_dp_lt_half : ∀ x y : ClosedD2, x ≠ y → C_ext.core x = C_ext.core y →
      ‖(x : Euc2)‖ < 1 / 2 ∧ ‖(y : Euc2)‖ < 1 / 2 := by
    have hhalf_imp : ∀ x y : ClosedD2, x ≠ y → C_ext.core x = C_ext.core y → ‖(x : Euc2)‖ < 1 / 2 →
        ‖(y : Euc2)‖ < 1 / 2 := by
      intro x y hneq hEq hx_lt
      by_contra hy_ge; push Not at hy_ge
      let px : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
      let py : StandardHandle := (y, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hEqG : F_glue (radExpand4D (handleToEuc4 px)) = F_glue (radExpand4D (handleToEuc4 py)) := by
        change Gglob (handleToEuc4 px) = Gglob (handleToEuc4 py) at hEq
        rwa [hGlob_eq px, hGlob_eq py] at hEq
      have hradx : radExpand4D (handleToEuc4 px) = handleToEuc4 px :=
        radExpand4D_eq_self_of_le_half (by rw [euc4ToEuc2Prod_handleToEuc4]; exact hx_lt.le)
      have hFx : F_glue (radExpand4D (handleToEuc4 px)) =
          C.core ⟨radStretch2D A x.1, mem_closedBall_zero_iff.mpr
            ((radStretch2D_norm_le_one_iff hA _).mpr (mem_closedBall_zero_iff.mp x.2))⟩ := by
        rw [hradx, hFg_in (handleToEuc4 px) (by rw [← hradx]; exact hHandle_W' ⟨px, mem_univ px, rfl⟩)
          (by rw [euc4ToEuc2Prod_handleToEuc4]; linarith)]
        change C.extMap (radStretch4D A (handleToEuc4 px)) = C.framing (⟨radStretch2D A x.1, _⟩, ⟨0, _⟩)
        rw [← C.extMap_eq]
        simp only [radStretch4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, px]
      have hstrx_le : ‖radStretch2D A x.1‖ ≤ r_mid := radStretch2D_norm_le_of_le_half hA hx_lt.le
      let rzy := radExpand4D (handleToEuc4 py)
      have hrzy_v : ‖(euc4ToEuc2Prod rzy).2‖ ≤ 1 := by
        simp [rzy, radExpand4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, py]
      have hrzy_ge : 1 / 2 ≤ ‖(euc4ToEuc2Prod rzy).1‖ := by
        simp only [rzy, radExpand4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, py]
        exact hy_ge.trans (norm_le_norm_radExpand2D y.1)
      by_cases h1 : ‖(euc4ToEuc2Prod rzy).1‖ ≤ 1 - δ
      · have hFy : F_glue rzy = C.core ⟨radStretch2D A (radExpand2D y.1),
            mem_closedBall_zero_iff.mpr ((radStretch2D_norm_le_one_iff hA _).mpr (by
              have : ‖radExpand2D y.1‖ ≤ 1 - δ := by
                simpa [rzy, radExpand4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, py] using h1
              linarith))⟩ := by
          rw [hFg_in rzy (hHandle_W' ⟨py, mem_univ py, rfl⟩) h1]
          change C.extMap (radStretch4D A rzy) = C.framing (⟨radStretch2D A (radExpand2D y.1), _⟩, ⟨0, _⟩)
          rw [← C.extMap_eq]
          simp only [rzy, radExpand4D, radStretch4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, py]
        have hEqC := hFx.symm.trans (hEqG.trans hFy)
        have hstry_ge : r_mid ≤ ‖radStretch2D A (radExpand2D y.1)‖ :=
          radStretch2D_norm_ge_of_ge_half hA (by simpa [rzy, radExpand4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, py] using hrzy_ge)
        have hne_str : (⟨radStretch2D A (radExpand2D y.1), mem_closedBall_zero_iff.mpr
            ((radStretch2D_norm_le_one_iff hA _).mpr (by
              have : ‖radExpand2D y.1‖ ≤ 1 - δ := by
                simpa [rzy, radExpand4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, py] using h1
              linarith))⟩ : ClosedD2) ≠
            ⟨radStretch2D A x.1, mem_closedBall_zero_iff.mpr
              ((radStretch2D_norm_le_one_iff hA _).mpr (mem_closedBall_zero_iff.mp x.2))⟩ := by
          intro hEq2
          have hEq3 : radExpand2D y.1 = x.1 := radStretch2D_injective hA (congrArg Subtype.val hEq2)
          have hn : ‖radExpand2D y.1‖ = ‖x.1‖ := congrArg norm hEq3
          have hge' : 1 / 2 ≤ ‖radExpand2D y.1‖ := hy_ge.trans (norm_le_norm_radExpand2D y.1)
          linarith
        have hbd := hrdp_bound _ _ hne_str hEqC.symm
        change ‖radStretch2D A (radExpand2D y.1)‖ ≤ r_dp at hbd
        linarith
      · push Not at h1
        by_cases h2 : ‖(euc4ToEuc2Prod rzy).1‖ ≤ 1
        · have hV := hFg_seam rzy h1.le h2 hrzy_v
          have hmemK : F_glue rzy ∈ K_core_in := by
            rw [← hEqG, hFx]
            exact ⟨⟨radStretch2D A x.1, mem_closedBall_zero_iff.mpr
              ((radStretch2D_norm_le_one_iff hA _).mpr (mem_closedBall_zero_iff.mp x.2))⟩, hstrx_le, rfl⟩
          exact hV.2 (Or.inr hmemK)
        · push Not at h2
          have hrzy_hi : ‖(euc4ToEuc2Prod rzy).1‖ ≤ 5 / 4 := by
            simp only [rzy, radExpand4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, py]
            exact norm_radExpand2D_le_five_fourths (mem_closedBall_zero_iff.mp y.2)
          obtain ⟨w', hw', hEq'⟩ := hFg_img rzy h2.le (by linarith) hrzy_v
          rw [hBand_eq] at hw'
          have hmemS : F_glue rzy ∈ S.toThickened.thickening := by
            rw [← hEq', S.thickening_eq]
            exact Or.inr (mem_iUnion.mpr ⟨j, thinCollarModel4D ρ side w', hBand_tor w' hw', rfl⟩)
          have hmemO : F_glue rzy ∈ C.framing '' {q : StandardHandle | (q.1 : Euc2) ∈ OpenD2} := by
            rw [← hEqG, hFx]
            exact hKcore_sub_open ⟨⟨radStretch2D A x.1, mem_closedBall_zero_iff.mpr
              ((radStretch2D_norm_le_one_iff hA _).mpr (mem_closedBall_zero_iff.mp x.2))⟩, hstrx_le, rfl⟩
          exact Set.disjoint_left.mp hC_open_disj hmemO hmemS
    intro x y hneq hEq
    by_cases hx : ‖(x : Euc2)‖ < 1 / 2
    · exact ⟨hx, hhalf_imp x y hneq hEq hx⟩
    · by_cases hy : ‖(y : Euc2)‖ < 1 / 2
      · exact ⟨hhalf_imp y x hneq.symm hEq.symm hy, hy⟩
      · push Not at hx hy
        let px : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
        let py : StandardHandle := (y, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hEqG : F_glue (radExpand4D (handleToEuc4 px)) = F_glue (radExpand4D (handleToEuc4 py)) := by
          change Gglob (handleToEuc4 px) = Gglob (handleToEuc4 py) at hEq
          rwa [hGlob_eq px, hGlob_eq py] at hEq
        have hmem_dom : ∀ u : ClosedD2, 1 / 2 ≤ ‖(u : Euc2)‖ →
            radExpand4D (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈
              K_in ∪ {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + (1 / 4 : ℝ) ∧
                ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
          intro u hu
          have hge : 1 / 2 ≤ ‖radExpand2D u.1‖ := hu.trans (norm_le_norm_radExpand2D u.1)
          have hhi : ‖radExpand2D u.1‖ ≤ 5 / 4 := norm_radExpand2D_le_five_fourths (mem_closedBall_zero_iff.mp u.2)
          by_cases h1 : ‖radExpand2D u.1‖ ≤ 1
          · left
            simp only [K_in, mem_ofPred_eq, radExpand4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
              norm_zero, zero_le_one, and_true]
            exact ⟨hge, h1⟩
          · push Not at h1
            right; simp only [mem_ofPred_eq, radExpand4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
              norm_zero, zero_le_one, and_true]
            exact ⟨h1.le, by linarith⟩
        have hpxy : handleToEuc4 px = handleToEuc4 py :=
          radExpand4D_injective (hFg_inj (hmem_dom x hx) (hmem_dom y hy) hEqG)
        have hxy : x = y := congrArg Prod.fst (isEmbedding_handleToEuc4.injective hpxy)
        exact False.elim (hneq hxy)
  refine ⟨C_ext, ?_, ?_, hGlob_bij, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; exact (hGlob_open_props p hp).1
  · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hS; exact (hGlob_open_props p hp).2.1 hS
  · intro x y hneq hEq
    have hlt := hCore_dp_lt_half x y hneq hEq
    exact ⟨mem_ball_zero_iff.mpr (by linarith [hlt.1]), mem_ball_zero_iff.mpr (by linarith [hlt.2])⟩
  · -- Injectivity into `C`'s finite double-point set:
    let φ : ClosedD2 × ClosedD2 → ClosedD2 × ClosedD2 := fun p =>
      (⟨radStretch2D A p.1.1, mem_closedBall_zero_iff.mpr ((radStretch2D_norm_le_one_iff hA _).mpr (mem_closedBall_zero_iff.mp p.1.2))⟩,
       ⟨radStretch2D A p.2.1, mem_closedBall_zero_iff.mpr ((radStretch2D_norm_le_one_iff hA _).mpr (mem_closedBall_zero_iff.mp p.2.2))⟩)
    have hφ_inj : Function.Injective φ := fun p₁ p₂ hEq => by
      have h1 := radStretch2D_injective hA (congrArg (fun q : ClosedD2 × ClosedD2 => (q.1 : Euc2)) hEq)
      have h2 := radStretch2D_injective hA (congrArg (fun q : ClosedD2 × ClosedD2 => (q.2 : Euc2)) hEq)
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    refine (hC_finite_dp.preimage hφ_inj.injOn).subset ?_
    rintro ⟨x, y⟩ ⟨hneq, hEq⟩
    have hlt := hCore_dp_lt_half x y hneq hEq
    refine ⟨fun hEq' => hneq (Subtype.ext (radStretch2D_injective hA (congrArg Subtype.val hEq'))), ?_⟩
    have hval : ∀ u : ClosedD2, ‖(u : Euc2)‖ < 1 / 2 →
        C_ext.core u = C.core ⟨radStretch2D A u.1, mem_closedBall_zero_iff.mpr
          ((radStretch2D_norm_le_one_iff hA _).mpr (mem_closedBall_zero_iff.mp u.2))⟩ := by
      intro u hu
      let pu : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      change Gglob (handleToEuc4 pu) = _
      rw [hGlob_eq pu]
      have hrad : radExpand4D (handleToEuc4 pu) = handleToEuc4 pu :=
        radExpand4D_eq_self_of_le_half (by rw [euc4ToEuc2Prod_handleToEuc4]; exact hu.le)
      change F_glue (radExpand4D (handleToEuc4 pu)) = _
      rw [hrad, hFg_in (handleToEuc4 pu) (by rw [← hrad]; exact hHandle_W' ⟨pu, mem_univ pu, rfl⟩)
        (by rw [euc4ToEuc2Prod_handleToEuc4]; linarith)]
      change C.extMap (radStretch4D A (handleToEuc4 pu)) = C.framing (⟨radStretch2D A u.1, _⟩, ⟨0, _⟩)
      rw [← C.extMap_eq]
      simp only [radStretch4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, pu]
    rw [← hval x hlt.1, ← hval y hlt.2]; exact hEq

end CollarExtension

end RadialCollarModel

end Poincare4DModern.Core
