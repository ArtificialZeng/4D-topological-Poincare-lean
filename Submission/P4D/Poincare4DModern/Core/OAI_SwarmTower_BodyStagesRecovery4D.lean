import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_StandardBodyTower4D
import Submission.P4D.Poincare4DModern.Core.OAI_A8_ThreeLevelTowerChart4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Tower Milestone 1 — Body Stages Realization recovery

Independent recovery of the 17:43 BodyStages source. The local inverse
homeomorphism continuity witnesses are explicit to avoid unresolved
metavariables. Import this verified module INSTEAD OF BodyStages4D
(the declarations intentionally have the same names). (`OAI_SwarmTower_BodyStages4D`)

Realizes ANY smooth embedded height-2 grope body `G : SmoothModelHeight2Grope4D b` inside any open
neighborhood `U_body ⊇ G.toEmbeddedCappedGrope4D.bodyCarrier` as a single smooth open embedding
`Φ : W ⊆ complexTwoSpace ↪ M` (`Φ '' W ⊆ U_body`) carrying:
1. A normalized 2-level `[.uncapped, .uncapped]` admissible OAI body tower `bodyTower`,
2. Exact incoming product-collar agreement
   `Φ (oaiEuc2Iso u, R_in • oaiEuc2Iso v) = G.stage1.baseMap (euc2ProdToEuc4 (u, (2 * R_in) • v))`
   on `t₀_in ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1` and exterior annular collar `Φ (z, 0) = G.stage1.baseMap (oaiEuc2Iso.symm z, 0)`
   on `1 ≤ ‖z‖ ≤ R_col`,
3. Disjoint local framed Stage-2 outlet disks `outletDisk t` in `complexTwoSpace`, and
4. Stage-2 intrinsic atlases `E₂_atlas j f : IntrinsicStageAtlas_ST (G.stage2{A,B} j)` whose
   outlet germs match `Φ ∘ (bodyTower.terminalBoundary t).chart` identically near `attachingCircle`,
   feeding `exists_kinkyOutletStage_ST` directly for Level 3!
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology
open OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Stage-1 Conformal Normal Bridge (`stage1NormBridge_ST`) -/

section Stage1NormBridge

/-- Conformal smooth normal bridge blending `N_in w = (w.re, ± w.im)` on `r ≤ 1/2` to
`(2 : ℝ) • oaiEuc2Iso.symm w` on `3/4 ≤ r`, remaining a bijective linear isomorphism at every `r`
and mapping `ball 0 (1/2)` strictly inside `ClosedD2`. -/
def stage1NormBridge_ST (s_im : Bool) (θ : ℝ) (r : ℝ) (w : ℂ) : Euc2 :=
  let α : ℝ := Real.smoothTransition (4 * (r - 1 / 2))
  let rot : ℂ := Complex.exp (((θ * α : ℝ) : ℂ) * Complex.I)
  let w' : ℂ := rot * w
  WithLp.toLp 2 ![((1 + α) * w'.re), (if s_im then (1 : ℝ) else -1) * ((1 + α) * w'.im)]

lemma stage1NormBridge_ST_zero (s_im : Bool) (θ r : ℝ) :
    stage1NormBridge_ST s_im θ r 0 = 0 := by
  ext i; fin_cases i <;> simp [stage1NormBridge_ST]

lemma stage1NormBridge_ST_eq_in (s_im : Bool) (θ : ℝ) {r : ℝ} (hr : r ≤ 1 / 2) (w : ℂ) :
    stage1NormBridge_ST s_im θ r w =
      WithLp.toLp 2 ![w.re, (if s_im then (1 : ℝ) else -1) * w.im] := by
  have hα : Real.smoothTransition (4 * (r - 1 / 2)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  unfold stage1NormBridge_ST
  dsimp only
  rw [hα]
  ext i; fin_cases i <;> simp

lemma stage1NormBridge_ST_eq_outer (s_im : Bool) (θ : ℝ) {r : ℝ} (hr : 3 / 4 ≤ r) (w : ℂ) :
    stage1NormBridge_ST s_im θ r w =
      (2 : ℝ) • WithLp.toLp 2
        ![(Complex.exp ((θ : ℂ) * Complex.I) * w).re,
          (if s_im then (1 : ℝ) else -1) * (Complex.exp ((θ : ℂ) * Complex.I) * w).im] := by
  have hα : Real.smoothTransition (4 * (r - 1 / 2)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  unfold stage1NormBridge_ST
  dsimp only
  rw [hα, mul_one]
  ext i; fin_cases i
  · change (1 + 1) * (Complex.exp ((θ : ℂ) * Complex.I) * w).re =
      2 * (Complex.exp ((θ : ℂ) * Complex.I) * w).re
    ring
  · change (if s_im then (1 : ℝ) else -1) * ((1 + 1) * (Complex.exp ((θ : ℂ) * Complex.I) * w).im) =
      2 * ((if s_im then (1 : ℝ) else -1) * (Complex.exp ((θ : ℂ) * Complex.I) * w).im)
    ring

lemma stage1NormBridge_ST_norm (s_im : Bool) (θ r : ℝ) (w : ℂ) :
    ‖stage1NormBridge_ST s_im θ r w‖ = (1 + Real.smoothTransition (4 * (r - 1 / 2))) * ‖w‖ := by
  set α : ℝ := Real.smoothTransition (4 * (r - 1 / 2))
  set rot : ℂ := Complex.exp (((θ * α : ℝ) : ℂ) * Complex.I)
  have hα_nn : 0 ≤ α := Real.smoothTransition.nonneg _
  have h1α : 0 < 1 + α := by linarith
  have hrot_n : ‖rot‖ = 1 := Complex.norm_exp_ofReal_mul_I (θ * α)
  have hsq : ‖stage1NormBridge_ST s_im θ r w‖ ^ 2 = ((1 + α) * ‖w‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [stage1NormBridge_ST, Real.norm_eq_abs, sq_abs, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change ((1 + α) * (rot * w).re) ^ 2 + ((if s_im then (1 : ℝ) else -1) * ((1 + α) * (rot * w).im)) ^ 2 = _
    have hsign : (if s_im then (1 : ℝ) else -1) ^ 2 = 1 := by cases s_im <;> norm_num
    have hrew : ((if s_im then (1 : ℝ) else -1) * ((1 + α) * (rot * w).im)) ^ 2 =
        ((1 + α) * (rot * w).im) ^ 2 := by
      rw [mul_pow, hsign, one_mul]
    rw [hrew]
    have hns : (rot * w).re ^ 2 + (rot * w).im ^ 2 = ‖w‖ ^ 2 := by
      have h1 := Complex.sq_norm (rot * w)
      rw [Complex.normSq_apply, norm_mul, hrot_n, one_mul] at h1
      linarith
    calc ((1 + α) * (rot * w).re) ^ 2 + ((1 + α) * (rot * w).im) ^ 2
        = (1 + α) ^ 2 * ((rot * w).re ^ 2 + (rot * w).im ^ 2) := by ring
      _ = ((1 + α) * ‖w‖) ^ 2 := by rw [hns]; ring
  have hnn1 : 0 ≤ ‖stage1NormBridge_ST s_im θ r w‖ := norm_nonneg _
  have hnn2 : 0 ≤ (1 + α) * ‖w‖ := mul_nonneg h1α.le (norm_nonneg w)
  nlinarith

lemma stage1NormBridge_ST_norm_le_one (s_im : Bool) (θ r : ℝ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) (1 / 2)) :
    ‖stage1NormBridge_ST s_im θ r w‖ ≤ 1 := by
  rw [stage1NormBridge_ST_norm]
  have hα : Real.smoothTransition (4 * (r - 1 / 2)) ≤ 1 := Real.smoothTransition.le_one _
  have hw' : ‖w‖ < 1 / 2 := mem_ball_zero_iff.mp hw
  nlinarith [norm_nonneg w]

lemma stage1NormBridge_ST_contDiff (s_im : Bool) (θ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => stage1NormBridge_ST s_im θ p.1 p.2) := by
  have hα : ContDiff ℝ ∞ (fun p : ℝ × ℂ => Real.smoothTransition (4 * (p.1 - 1 / 2))) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_fst.sub contDiff_const))
  have hrot : ContDiff ℝ ∞ (fun p : ℝ × ℂ => Complex.exp (((θ * Real.smoothTransition (4 * (p.1 - 1 / 2)) : ℝ) : ℂ) * Complex.I)) :=
    Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hα)).mul contDiff_const)
  have hw' : ContDiff ℝ ∞ (fun p : ℝ × ℂ =>
      Complex.exp (((θ * Real.smoothTransition (4 * (p.1 - 1 / 2)) : ℝ) : ℂ) * Complex.I) * p.2) :=
    hrot.mul contDiff_snd
  have h0 : ContDiff ℝ ∞ (fun p : ℝ × ℂ =>
      (1 + Real.smoothTransition (4 * (p.1 - 1 / 2))) *
        (Complex.exp (((θ * Real.smoothTransition (4 * (p.1 - 1 / 2)) : ℝ) : ℂ) * Complex.I) * p.2).re) :=
    (contDiff_const.add hα).mul (Complex.reCLM.contDiff.comp hw')
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℂ =>
      (if s_im then (1 : ℝ) else -1) *
        ((1 + Real.smoothTransition (4 * (p.1 - 1 / 2))) *
          (Complex.exp (((θ * Real.smoothTransition (4 * (p.1 - 1 / 2)) : ℝ) : ℂ) * Complex.I) * p.2).im)) :=
    contDiff_const.mul ((contDiff_const.add hα).mul (Complex.imCLM.contDiff.comp hw'))
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact h0
  · exact h1

lemma stage1NormBridge_ST_bijective_fderiv (s_im : Bool) (θ r : ℝ) (w : ℂ) :
    Function.Bijective (fderiv ℝ (stage1NormBridge_ST s_im θ r) w) := by
  set α : ℝ := Real.smoothTransition (4 * (r - 1 / 2))
  set rot : ℂ := Complex.exp (((θ * α : ℝ) : ℂ) * Complex.I)
  have h1α : (1 + α : ℝ) ≠ 0 := by linarith [Real.smoothTransition.nonneg (4 * (r - 1 / 2))]
  have hrot_ne : rot ≠ 0 := Complex.exp_ne_zero _
  let mulRot : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ) rot
  let L_re : ℂ →L[ℝ] ℝ := (1 + α) • (Complex.reCLM.comp mulRot)
  let L_im : ℂ →L[ℝ] ℝ :=
    ((if s_im then (1 : ℝ) else -1) * (1 + α)) • (Complex.imCLM.comp mulRot)
  let L : ℂ →L[ℝ] Euc2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 => match i with | ⟨0, _⟩ => L_re | ⟨1, _⟩ => L_im)
  have hEq : stage1NormBridge_ST s_im θ r = ⇑L := by
    funext z
    ext i; fin_cases i
    · change (1 + α) * (rot * z).re = (1 + α) * (rot * z).re; rfl
    · change (if s_im then (1 : ℝ) else -1) * ((1 + α) * (rot * z).im) =
        ((if s_im then (1 : ℝ) else -1) * (1 + α)) * (rot * z).im
      ring
  rw [hEq, L.fderiv]
  have hL_inj : Function.Injective L := by
    intro z₁ z₂ h
    have hz : L (z₁ - z₂) = 0 := by rw [map_sub, h, sub_self]
    have hnorm : ‖stage1NormBridge_ST s_im θ r (z₁ - z₂)‖ = 0 := by
      rw [hEq, hz, norm_zero]
    rw [stage1NormBridge_ST_norm] at hnorm
    have hnz : ‖z₁ - z₂‖ = 0 := (mul_eq_zero.mp hnorm).resolve_left h1α
    exact sub_eq_zero.mp (norm_eq_zero.mp hnz)
  have hdim : Module.finrank ℝ ℂ = Module.finrank ℝ Euc2 := by
    rw [Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  exact ⟨hL_inj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim |>.mp hL_inj⟩

/-- Relate `oaiEuc2Iso.symm w` directly to `WithLp.toLp 2 ![w'.re, ± w'.im]` via a single angle `θ`. -/
lemma exists_stage1NormBridge_oaiEuc2Iso_ST :
    ∃ (s_im : Bool) (θ : ℝ), ∀ w : ℂ,
      WithLp.toLp 2
        ![(Complex.exp ((θ : ℂ) * Complex.I) * w).re,
          (if s_im then (1 : ℝ) else -1) * (Complex.exp ((θ : ℂ) * Complex.I) * w).im] =
      oaiEuc2Iso.symm w := by
  obtain ⟨flipIso, t₀, hIso⟩ := exists_oaiEuc2Iso_rotation_ST
  let c : ℂ := (circleParam t₀).val
  have hc_norm : ‖c‖ = 1 := unitSphere.unit (circleParam t₀)
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc_norm]; norm_num)
  let c_inv : ℂ := c⁻¹
  have hcinv_norm : ‖c_inv‖ = 1 := by simp [c_inv, hc_norm]
  let θ : ℝ := Complex.arg c_inv
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) = c_inv := by
    have h := Complex.norm_mul_exp_arg_mul_I c_inv
    rw [hcinv_norm, Complex.ofReal_one, one_mul] at h
    exact h
  refine ⟨!flipIso, θ, fun w => ?_⟩
  rw [hexp]
  apply oaiEuc2Iso.injective
  rw [oaiEuc2Iso.apply_symm_apply]
  have hsign : WithLp.toLp 2 ![(c_inv * w).re, (if !flipIso then (1 : ℝ) else -1) * (c_inv * w).im] =
      (if flipIso then (euc2Refl1_A9 : Euc2 → Euc2) else id) (euc2ToComplex_A9.symm (c_inv * w)) := by
    cases flipIso
    · ext i; fin_cases i
      · rfl
      · change (1 : ℝ) * (c_inv * w).im = (c_inv * w).im; ring
    · ext i; fin_cases i
      · rfl
      · change (-1 : ℝ) * (c_inv * w).im = -((c_inv * w).im); ring
  rw [hsign, hIso (c_inv * w)]
  change c * (c⁻¹ * w) = w
  rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]

end Stage1NormBridge

/-! ## Section 2 — Torus Map Injectivity & Stage-2 Pairwise Disjointness Helpers -/

section TorusDisjointHelpers

private lemma handleToEuc4_inj_ST : Function.Injective handleToEuc4 := by
  intro p q hEq
  have h := congrArg euc4ToEuc2Prod hEq
  simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

private lemma exists_annular_box_of_mem_nhdsSet_ST
    {S : Set complexTwoSpace} (hS : S ∈ 𝓝ˢ attachingCircle) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧
      ∀ p : complexTwoSpace, 1 - δ < ‖p.1‖ → ‖p.1‖ < 1 + δ → ‖p.2‖ < δ → p ∈ S := by
  have hev : (fun z => z ∈ S) =ᶠ[𝓝ˢ attachingCircle] (fun _ => True) :=
    Filter.mem_of_superset hS fun _ hz => propext ⟨fun _ => trivial, fun _ => hz⟩
  obtain ⟨δ, ε, hδ0, hδ4, hε0, _, hbox⟩ := exists_annular_box_of_eventuallyEq_attachingCircle_ST hev
  refine ⟨min δ ε, lt_min hδ0 hε0, (min_le_left δ ε).trans_lt (by linarith), fun p h1 h2 h3 => ?_⟩
  exact (hbox p (by linarith [min_le_left δ ε]) (by linarith [min_le_left δ ε])
    (h3.trans_le (min_le_right δ ε))).mpr trivial

private lemma punctureBall_disjoint_ST {g : ℕ} (hg : 1 ≤ g) {j₁ j₂ : Fin g} (hne : j₁ ≠ j₂) :
    Disjoint (closedBall (punctureCenter g j₁) (punctureRadius g))
      (closedBall (punctureCenter g j₂) (punctureRadius g)) := by
  rw [Set.disjoint_left]
  intro u hu1 hu2
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff_nat : (1 : ℝ) ≤ |(j₁.1 : ℝ) - (j₂.1 : ℝ)| := by
    have hne_val : j₁.1 ≠ j₂.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have : (j₁.1 : ℝ) + 1 ≤ (j₂.1 : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : (j₂.1 : ℝ) + 1 ≤ (j₁.1 : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hcoord : |((punctureCenter g j₁ - punctureCenter g j₂) : Euc2) 0| ≥ 1 / (4 * (g : ℝ)) := by
    simp only [PiLp.sub_apply, punctureCenter, Matrix.cons_val_zero]
    have hEq :
        (-(1 / 8 : ℝ) + (2 * (j₁.1 : ℝ) + 1) / (8 * (g : ℝ))) -
          (-(1 / 8 : ℝ) + (2 * (j₂.1 : ℝ) + 1) / (8 * (g : ℝ))) =
        ((j₁.1 : ℝ) - (j₂.1 : ℝ)) / (4 * (g : ℝ)) := by
      field_simp [hg_pos.ne']; ring
    rw [hEq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * (g : ℝ))]
    exact div_le_div_of_nonneg_right hdiff_nat (by positivity)
  have hdist : 1 / (4 * (g : ℝ)) ≤ ‖punctureCenter g j₁ - punctureCenter g j₂‖ :=
    hcoord.trans (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (punctureCenter g j₁ - punctureCenter g j₂) 0)
  have htri : ‖punctureCenter g j₁ - punctureCenter g j₂‖ ≤
      ‖u - punctureCenter g j₁‖ + ‖u - punctureCenter g j₂‖ := by
    have h := norm_add_le (punctureCenter g j₁ - u) (u - punctureCenter g j₂)
    rw [sub_add_sub_cancel, norm_sub_rev (punctureCenter g j₁) u] at h
    exact h
  have h1 : ‖u - punctureCenter g j₁‖ ≤ 1 / (16 * (g : ℝ)) := mem_closedBall_iff_norm.mp hu1
  have h2 : ‖u - punctureCenter g j₂‖ ≤ 1 / (16 * (g : ℝ)) := mem_closedBall_iff_norm.mp hu2
  have hsum : 1 / (16 * (g : ℝ)) + 1 / (16 * (g : ℝ)) = 1 / (8 * (g : ℝ)) := by
    field_simp [hg_pos.ne']; ring
  have hlt : 1 / (8 * (g : ℝ)) < 1 / (4 * (g : ℝ)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  linarith

private lemma torusThickMap_inj_ST {θ₁ φ₁ v₁ θ₂ φ₂ v₂ : Euc2}
    (hθ₁ : ‖θ₁‖ = 1) (hφ₁ : ‖φ₁‖ = 1) (hv₁ : ‖v₁‖ ≤ 1)
    (hθ₂ : ‖θ₂‖ = 1) (hφ₂ : ‖φ₂‖ = 1) (hv₂ : ‖v₂‖ ≤ 1)
    (hEq : torusThickMap θ₁ φ₁ v₁ = torusThickMap θ₂ φ₂ v₂) :
    θ₁ = θ₂ ∧ φ₁ = φ₂ ∧ v₁ = v₂ := by
  have hprod := congrArg euc4ToEuc2Prod hEq
  simp only [torusThickMap, euc4ToEuc2Prod_euc2ProdToEuc4] at hprod
  have h1 : (1 + (1 / 4 : ℝ) * v₁ 0) • θ₁ = (1 + (1 / 4 : ℝ) * v₂ 0) • θ₂ := congrArg Prod.fst hprod
  have h2 : (1 + (1 / 4 : ℝ) * v₁ 1) • φ₁ = (1 + (1 / 4 : ℝ) * v₂ 1) • φ₂ := congrArg Prod.snd hprod
  have hv₁0 : |v₁ 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁ 0).trans hv₁
  have hv₁1 : |v₁ 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁ 1).trans hv₁
  have hv₂0 : |v₂ 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₂ 0).trans hv₂
  have hv₂1 : |v₂ 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₂ 1).trans hv₂
  have hc₁0 : 0 < 1 + (1 / 4 : ℝ) * v₁ 0 := by linarith [(abs_le.mp hv₁0).1]
  have hc₁1 : 0 < 1 + (1 / 4 : ℝ) * v₁ 1 := by linarith [(abs_le.mp hv₁1).1]
  have hc₂0 : 0 < 1 + (1 / 4 : ℝ) * v₂ 0 := by linarith [(abs_le.mp hv₂0).1]
  have hc₂1 : 0 < 1 + (1 / 4 : ℝ) * v₂ 1 := by linarith [(abs_le.mp hv₂1).1]
  have hn1 := congrArg norm h1
  have hn2 := congrArg norm h2
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc₁0, abs_of_pos hc₂0,
    hθ₁, hθ₂, mul_one, mul_one] at hn1
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hc₁1, abs_of_pos hc₂1,
    hφ₁, hφ₂, mul_one, mul_one] at hn2
  have hv0_eq : v₁ 0 = v₂ 0 := by linarith
  have hv1_eq : v₁ 1 = v₂ 1 := by linarith
  have hv_eq : v₁ = v₂ := by ext i; fin_cases i <;> assumption
  rw [hn1] at h1
  rw [hn2] at h2
  exact ⟨smul_right_injective Euc2 hc₂0.ne' h1, smul_right_injective Euc2 hc₂1.ne' h2, hv_eq⟩

private lemma torusBasisAMap_v0_pos_ST (p : attachingRegion) :
    0 < (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusBaseE0) 0 := by
  have hw : |(p.1.2 : Euc2) 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  have hcos : 0 < Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [(abs_le.mp hw).1, (abs_le.mp hw).2, Real.pi_gt_three]
  simpa [rotAngle2D, torusBaseE0] using hcos

private lemma torusBasisBMap_v0_neg_ST (p : attachingRegion) :
    (rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) torusAntiE0) 0 < 0 := by
  have hw : |(p.1.2 : Euc2) 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
  have hcos : 0 < Real.cos ((1 / 8 : ℝ) * (p.1.2 : Euc2) 1) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [(abs_le.mp hw).1, (abs_le.mp hw).2, Real.pi_gt_three]
  simpa [rotAngle2D, torusAntiE0] using neg_lt_zero.mpr hcos

private lemma baseMap_disj_torusMap_far_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b)
    (j : Fin S.toThickened.genus) {y : M}
    (hy_base : y ∈ S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos))
    {θφ : BoundaryS1 × BoundaryS1} {v : Euc2}
    (hθφ : θφ ∈ torusPunctured2D)
    (hdist : 1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2)
    (hv : ‖v‖ ≤ 1)
    (hy_tor : y = S.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v)) : False := by
  have hmem_tor : y ∈ S.torusMap j '' modelPuncturedTorus4D := by
    rw [hy_tor]
    exact ⟨_, ⟨(θφ, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hθφ, trivial⟩, rfl⟩, rfl⟩
  have hmem_inter : y ∈ S.baseMap '' (handleToEuc4 '' punctureSeam S.toThickened.genus j) := by
    rw [← S.base_inter_torus j]
    exact ⟨hy_base, hmem_tor⟩
  rcases hmem_inter with ⟨_, ⟨p, hp_seam, rfl⟩, hy_eq⟩
  have hrad : 0 < punctureRadius S.toThickened.genus := punctureRadius_pos S.genus_pos
  let u_dir : Euc2 := (punctureRadius S.toThickened.genus)⁻¹ • (p.1.1 - punctureCenter S.toThickened.genus j)
  have hu_norm : ‖u_dir‖ = 1 := by
    dsimp only [u_dir]
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hrad, hp_seam, inv_mul_cancel₀ hrad.ne']
  let q_att : attachingRegion :=
    ⟨(⟨u_dir, mem_closedBall_zero_iff.mpr hu_norm.le⟩, p.2), mem_sphere_zero_iff_norm.mpr hu_norm⟩
  have hp_eq : punctureSeamMap S.toThickened.genus S.genus_pos j q_att = p := by
    apply Prod.ext
    · apply Subtype.ext
      change punctureCenter S.toThickened.genus j + punctureRadius S.toThickened.genus • u_dir = p.1.1
      dsimp only [u_dir]
      rw [smul_inv_smul₀ hrad.ne', add_sub_cancel]
    · rfl
  have hseam_eq : S.baseMap (handleToEuc4 p) =
      S.torusMap j (torusThickMap
        (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1.1.1
        (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1.2.1 q_att.1.2.1) := by
    rw [← hp_eq]; exact S.seam_glue j q_att
  have htor_eq : S.torusMap j (torusThickMap
        (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1.1.1
        (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1.2.1 q_att.1.2.1) =
      S.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v) :=
    hseam_eq.symm.trans (hy_eq.trans hy_tor)
  have hmem1 : torusThickMap
      (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1.1.1
      (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1.2.1 q_att.1.2.1 ∈ modelPuncturedTorus4D := by
    refine ⟨((S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1, q_att.1.2), ⟨?_, trivial⟩, rfl⟩
    have hb := (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).2
    change ‖_‖ ^ 2 + ‖_‖ ^ 2 = 1 / 16 at hb
    change (1 / 16 : ℝ) ≤ ‖_‖ ^ 2 + ‖_‖ ^ 2
    linarith
  have hmem2 : torusThickMap θφ.1.1 θφ.2.1 v ∈ modelPuncturedTorus4D :=
    ⟨(θφ, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hθφ, trivial⟩, rfl⟩
  have hraw := S.injOn_torus j hmem1 hmem2 htor_eq
  have hrec := torusThickMap_inj_ST
    (mem_sphere_zero_iff_norm.mp (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1.1.2)
    (mem_sphere_zero_iff_norm.mp (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).1.2.2)
    (mem_closedBall_zero_iff.mp q_att.1.2.2)
    (mem_sphere_zero_iff_norm.mp θφ.1.2)
    (mem_sphere_zero_iff_norm.mp θφ.2.2)
    hv hraw
  have hb := (S.seamParam j ⟨q_att.1.1.1, q_att.2⟩).2
  change ‖_‖ ^ 2 + ‖_‖ ^ 2 = 1 / 16 at hb
  rw [hrec.1, hrec.2.1] at hb
  linarith

/-- Clean dependent selector for the Stage-2 surface attached to `(j, f)` of `G`. -/
def stage2SurfaceOf_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelHeight2Grope4D b)
    (j : Fin G.stage1.toThickened.genus) (f : TorusFactor) :
    SmoothModelSurfaceStage4D
      (match f with | .first => G.stage1.toThickened.basisA j | .second => G.stage1.toThickened.basisB j) :=
  match f with
  | .first => G.stage2A j
  | .second => G.stage2B j

private lemma stage2_thickening_disj_opposite_collar_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelHeight2Grope4D b)
    (j : Fin G.stage1.toThickened.genus) (f : TorusFactor)
    {θφ : BoundaryS1 × BoundaryS1} {v : Euc2}
    (hθφ : θφ ∈ torusPunctured2D) (hv : ‖v‖ ≤ 1)
    (hside : if (match f with | .first => false | .second => true) then 0 < v 0 else v 0 < 0)
    (hmem : G.stage1.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v) ∈
      (stage2SurfaceOf_ST G j f).toThickened.thickening) : False := by
  have hmem_s1 : G.stage1.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v) ∈ G.stage1.toThickened.thickening := by
    rw [G.stage1.thickening_eq]
    exact Or.inr (mem_iUnion.mpr ⟨j, _, ⟨(θφ, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hθφ, trivial⟩, rfl⟩, rfl⟩)
  cases f with
  | first =>
    dsimp only [stage2SurfaceOf_ST] at hmem hside
    simp only [Bool.false_eq_true, ↓reduceIte] at hside
    have hmem_b : G.stage1.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v) ∈
        Set.range (G.stage1.toThickened.basisA j).map := by
      rw [← G.stage2A_inter_stage1 j]; exact ⟨hmem, hmem_s1⟩
    rcases hmem_b with ⟨p, hp⟩
    rw [G.stage1.basisA_eq j p] at hp
    have hmem1 : torusBasisAMap p ∈ modelPuncturedTorus4D := by
      refine ⟨((⟨p.1.1.1, p.2⟩,
        ⟨rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D]; exact mem_sphere_zero_iff_norm.mp (by
            change torusAntiE0 ∈ sphere (0 : Euc2) 1; rw [mem_sphere_zero_iff_norm, torusAntiE0]
            rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num))⟩),
        ⟨rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 1) torusBaseE0,
          mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D]; rw [torusBaseE0, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num)⟩),
        ⟨?_, trivial⟩, rfl⟩
      have hw0 : |p.1.2.1 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      have hcos : (1 / 2 : ℝ) ≤ Real.cos ((1 / 8 : ℝ) * p.1.2.1 0) := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * p.1.2.1 0)
        nlinarith [(abs_le.mp hw0).1, (abs_le.mp hw0).2]
      have hsq : ‖rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0 - torusBaseE0‖ ^ 2 ≥ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Real.norm_eq_abs, sq_abs,
          WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hcs := Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * p.1.2.1 0)
        nlinarith
      change (1 / 16 : ℝ) ≤ ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖rotAngle2D _ torusAntiE0 - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖]
    have hmem2 : torusThickMap θφ.1.1 θφ.2.1 v ∈ modelPuncturedTorus4D :=
      ⟨(θφ, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hθφ, trivial⟩, rfl⟩
    have hraw := G.stage1.injOn_torus j hmem1 hmem2 hp
    have hrec := torusThickMap_inj_ST
      (mem_sphere_zero_iff_norm.mp p.2)
      (by rw [norm_rotAngle2D, torusAntiE0, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num)
      (by rw [norm_rotAngle2D, torusBaseE0, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num)
      (mem_sphere_zero_iff_norm.mp θφ.1.2)
      (mem_sphere_zero_iff_norm.mp θφ.2.2)
      hv hraw
    have hvpos := torusBasisAMap_v0_pos_ST p
    rw [hrec.2.2] at hvpos
    linarith
  | second =>
    dsimp only [stage2SurfaceOf_ST] at hmem hside
    simp only [↓reduceIte] at hside
    have hmem_b : G.stage1.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v) ∈
        Set.range (G.stage1.toThickened.basisB j).map := by
      rw [← G.stage2B_inter_stage1 j]; exact ⟨hmem, hmem_s1⟩
    rcases hmem_b with ⟨p, hp⟩
    rw [G.stage1.basisB_eq j p] at hp
    have hmem1 : torusBasisBMap p ∈ modelPuncturedTorus4D := by
      refine ⟨((⟨rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, torusAntiE0, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num)⟩,
        ⟨p.1.1.1, p.2⟩),
        ⟨rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 1) torusAntiE0,
          mem_closedBall_zero_iff.mpr (by rw [norm_rotAngle2D, torusAntiE0, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num)⟩),
        ⟨?_, trivial⟩, rfl⟩
      have hw0 : |p.1.2.1 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
      have hcos : (1 / 2 : ℝ) ≤ Real.cos ((1 / 8 : ℝ) * p.1.2.1 0) := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * p.1.2.1 0)
        nlinarith [(abs_le.mp hw0).1, (abs_le.mp hw0).2]
      have hsq : ‖rotAngle2D ((1 / 8 : ℝ) * p.1.2.1 0) torusAntiE0 - torusBaseE0‖ ^ 2 ≥ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Real.norm_eq_abs, sq_abs,
          WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hcs := Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * p.1.2.1 0)
        nlinarith
      change (1 / 16 : ℝ) ≤ ‖rotAngle2D _ torusAntiE0 - torusBaseE0‖ ^ 2 + ‖p.1.1.1 - torusBaseE0‖ ^ 2
      nlinarith [sq_nonneg ‖p.1.1.1 - torusBaseE0‖]
    have hmem2 : torusThickMap θφ.1.1 θφ.2.1 v ∈ modelPuncturedTorus4D :=
      ⟨(θφ, ⟨v, mem_closedBall_zero_iff.mpr hv⟩), ⟨hθφ, trivial⟩, rfl⟩
    have hraw := G.stage1.injOn_torus j hmem1 hmem2 hp
    have hrec := torusThickMap_inj_ST
      (by rw [norm_rotAngle2D, torusAntiE0, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num)
      (mem_sphere_zero_iff_norm.mp p.2)
      (by rw [norm_rotAngle2D, torusAntiE0, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num)
      (mem_sphere_zero_iff_norm.mp θφ.1.2)
      (mem_sphere_zero_iff_norm.mp θφ.2.2)
      hv hraw
    have hvneg := torusBasisBMap_v0_neg_ST p
    rw [hrec.2.2] at hvneg
    linarith

private lemma interiorImage_eq_zeroSection_interior_ST
    {M : Type} {S : HandleSites} (F : FramedSurface) (hS : F.sites = S)
    (Φ : complexTwoSpace → M) (Ψ : S.ambientSurface × ℂ → M)
    (hΦ_eq : ∀ x ∈ S.zeroSection, Φ (F.chart (hS.symm ▸ x)) = Ψ x) :
    Φ '' F.interiorImage = Ψ '' (S.interior ×ˢ ({(0 : ℂ)} : Set ℂ)) := by
  subst hS
  rw [F.interiorImage_eq_image]
  ext y; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨(a, 0), ⟨ha, rfl⟩, (hΦ_eq (a, 0) ⟨ha.1, rfl⟩).symm⟩
  · rintro ⟨⟨a, w⟩, ⟨ha, rfl⟩, rfl⟩
    exact ⟨F.parametrization a, ⟨a, ha, rfl⟩, hΦ_eq (a, 0) ⟨ha.1, rfl⟩⟩

private lemma stage2_interior_pw_disjoint_ST
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelHeight2Grope4D b)
    {j₁ j₂ : Fin G.stage1.toThickened.genus} {f₁ f₂ : TorusFactor}
    (hne : j₁ ≠ j₂ ∨ f₁ ≠ f₂) {y : M}
    (hcl₁ : y ∈ (stage2SurfaceOf_ST G j₁ f₁).toThickened.thickening ∨
      ∃ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
        θφ ∈ torusPunctured2D ∧
        1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 ∧
        ‖v‖ ≤ 1 ∧ (if (match f₁ with | .first => false | .second => true) then v 0 < 0 else 0 < v 0) ∧
        y = G.stage1.torusMap j₁ (torusThickMap θφ.1.1 θφ.2.1 v))
    (hcl₂ : y ∈ (stage2SurfaceOf_ST G j₂ f₂).toThickened.thickening ∨
      ∃ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
        θφ ∈ torusPunctured2D ∧
        1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 ∧
        ‖v‖ ≤ 1 ∧ (if (match f₂ with | .first => false | .second => true) then v 0 < 0 else 0 < v 0) ∧
        y = G.stage1.torusMap j₂ (torusThickMap θφ.1.1 θφ.2.1 v)) : False := by
  by_cases hj : j₁ = j₂
  · subst hj
    have hf_ne : f₁ ≠ f₂ := hne.resolve_left (fun h => h rfl)
    rcases hcl₁ with hs₁ | ⟨θφ₁, v₁, hθφ₁, _, hv₁, hv₁s, hE₁⟩ <;>
    rcases hcl₂ with hs₂ | ⟨θφ₂, v₂, hθφ₂, _, hv₂, hv₂s, hE₂⟩
    · cases f₁ <;> cases f₂
      · exact hf_ne rfl
      · exact Set.disjoint_left.mp (G.stage2_pw_disjoint (show (Sum.inl j₁ : Fin _ ⊕ Fin _) ≠ Sum.inr j₁ by simp)) hs₁ hs₂
      · exact Set.disjoint_left.mp (G.stage2_pw_disjoint (show (Sum.inr j₁ : Fin _ ⊕ Fin _) ≠ Sum.inl j₁ by simp)) hs₁ hs₂
      · exact hf_ne rfl
    · exact stage2_thickening_disj_opposite_collar_ST G j₁ f₁ hθφ₂ hv₂
        (by cases f₁ <;> cases f₂ <;> simp_all) (hE₂ ▸ hs₁)
    · exact stage2_thickening_disj_opposite_collar_ST G j₁ f₂ hθφ₁ hv₁
        (by cases f₁ <;> cases f₂ <;> simp_all) (hE₁ ▸ hs₂)
    · have htor_eq := hE₁.symm.trans hE₂
      have hmem1 : torusThickMap θφ₁.1.1 θφ₁.2.1 v₁ ∈ modelPuncturedTorus4D :=
        ⟨(θφ₁, ⟨v₁, mem_closedBall_zero_iff.mpr hv₁⟩), ⟨hθφ₁, trivial⟩, rfl⟩
      have hmem2 : torusThickMap θφ₂.1.1 θφ₂.2.1 v₂ ∈ modelPuncturedTorus4D :=
        ⟨(θφ₂, ⟨v₂, mem_closedBall_zero_iff.mpr hv₂⟩), ⟨hθφ₂, trivial⟩, rfl⟩
      have hrec := torusThickMap_inj_ST
        (mem_sphere_zero_iff_norm.mp θφ₁.1.2) (mem_sphere_zero_iff_norm.mp θφ₁.2.2) hv₁
        (mem_sphere_zero_iff_norm.mp θφ₂.1.2) (mem_sphere_zero_iff_norm.mp θφ₂.2.2) hv₂
        (G.stage1.injOn_torus j₁ hmem1 hmem2 htor_eq)
      rw [hrec.2.2] at hv₁s
      cases f₁ <;> cases f₂ <;> simp_all <;> linarith
  · rcases hcl₁ with hs₁ | ⟨θφ₁, v₁, hθφ₁, _, hv₁, _, hE₁⟩ <;>
    rcases hcl₂ with hs₂ | ⟨θφ₂, v₂, hθφ₂, _, hv₂, _, hE₂⟩
    · cases f₁ <;> cases f₂
      · exact Set.disjoint_left.mp (G.stage2_pw_disjoint (show (Sum.inl j₁ : Fin _ ⊕ Fin _) ≠ Sum.inl j₂ by simp [hj])) hs₁ hs₂
      · exact Set.disjoint_left.mp (G.stage2_pw_disjoint (show (Sum.inl j₁ : Fin _ ⊕ Fin _) ≠ Sum.inr j₂ by simp)) hs₁ hs₂
      · exact Set.disjoint_left.mp (G.stage2_pw_disjoint (show (Sum.inr j₁ : Fin _ ⊕ Fin _) ≠ Sum.inl j₂ by simp)) hs₁ hs₂
      · exact Set.disjoint_left.mp (G.stage2_pw_disjoint (show (Sum.inr j₁ : Fin _ ⊕ Fin _) ≠ Sum.inr j₂ by simp [hj])) hs₁ hs₂
    · have hmem_tor₂ : y ∈ G.stage1.torusMap j₂ '' modelPuncturedTorus4D :=
        ⟨_, ⟨(θφ₂, ⟨v₂, mem_closedBall_zero_iff.mpr hv₂⟩), ⟨hθφ₂, trivial⟩, rfl⟩, hE₂.symm⟩
      have hmem_s1 : y ∈ G.stage1.toThickened.thickening := by
        rw [G.stage1.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j₂, hmem_tor₂⟩)
      have hmem_tor₁ : y ∈ G.stage1.torusMap j₁ '' modelPuncturedTorus4D := by
        cases f₁
        · exact ((G.stage1.basisA_subset_bdry j₁).trans sdiff_subset)
            (G.stage2A_inter_stage1 j₁ ▸ ⟨hs₁, hmem_s1⟩)
        · exact ((G.stage1.basisB_subset_bdry j₁).trans sdiff_subset)
            (G.stage2B_inter_stage1 j₁ ▸ ⟨hs₁, hmem_s1⟩)
      exact Set.disjoint_left.mp (G.stage1.torus_pw_disjoint hj) hmem_tor₁ hmem_tor₂
    · have hmem_tor₁ : y ∈ G.stage1.torusMap j₁ '' modelPuncturedTorus4D :=
        ⟨_, ⟨(θφ₁, ⟨v₁, mem_closedBall_zero_iff.mpr hv₁⟩), ⟨hθφ₁, trivial⟩, rfl⟩, hE₁.symm⟩
      have hmem_s1 : y ∈ G.stage1.toThickened.thickening := by
        rw [G.stage1.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨j₁, hmem_tor₁⟩)
      have hmem_tor₂ : y ∈ G.stage1.torusMap j₂ '' modelPuncturedTorus4D := by
        cases f₂
        · exact ((G.stage1.basisA_subset_bdry j₂).trans sdiff_subset)
            (G.stage2A_inter_stage1 j₂ ▸ ⟨hs₂, hmem_s1⟩)
        · exact ((G.stage1.basisB_subset_bdry j₂).trans sdiff_subset)
            (G.stage2B_inter_stage1 j₂ ▸ ⟨hs₂, hmem_s1⟩)
      exact Set.disjoint_left.mp (G.stage1.torus_pw_disjoint hj) hmem_tor₁ hmem_tor₂
    · have hmem_tor₁ : y ∈ G.stage1.torusMap j₁ '' modelPuncturedTorus4D :=
        ⟨_, ⟨(θφ₁, ⟨v₁, mem_closedBall_zero_iff.mpr hv₁⟩), ⟨hθφ₁, trivial⟩, rfl⟩, hE₁.symm⟩
      have hmem_tor₂ : y ∈ G.stage1.torusMap j₂ '' modelPuncturedTorus4D :=
        ⟨_, ⟨(θφ₂, ⟨v₂, mem_closedBall_zero_iff.mpr hv₂⟩), ⟨hθφ₂, trivial⟩, rfl⟩, hE₂.symm⟩
      exact Set.disjoint_left.mp (G.stage1.torus_pw_disjoint hj) hmem_tor₁ hmem_tor₂

private lemma bodyT_transport_ST {T₁ T₂ : Tower} (hEq : T₁ = T₂)
    (D : T₁.Terminal → ambientSelfMap) (δ_o ε_o : ℝ)
    (hD_diffeo : ∀ t, DiffeoOn (D t) (zeroSlice closedUnitDisk))
    (hD_germ : ∀ t, SameBoundaryGerm (D t) (T₁.terminalBoundary t).chart)
    (hD_box_disj : ∀ t, Disjoint (D t '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_o)) T₁.support)
    (hD_box_half : ∀ t, D t '' (ball (0 : ℂ) (1 + δ_o) ×ˢ ball (0 : ℂ) ε_o) ⊆ ball (0 : ℂ) (1 / 2) ×ˢ ball (0 : ℂ) 1)
    (hD_box_pw : Pairwise fun t₁ t₂ => Disjoint (D t₁ '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_o)) (D t₂ '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_o)))
    (hInt_box : T₁.interiorSupport ⊆ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) :
    ∃ D' : T₂.Terminal → ambientSelfMap,
      (∀ t, DiffeoOn (D' t) (zeroSlice closedUnitDisk)) ∧
      (∀ t, SameBoundaryGerm (D' t) (T₂.terminalBoundary t).chart) ∧
      (∀ t, Disjoint (D' t '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_o)) T₂.support) ∧
      (∀ t, D' t '' (ball (0 : ℂ) (1 + δ_o) ×ˢ ball (0 : ℂ) ε_o) ⊆ ball (0 : ℂ) (1 / 2) ×ˢ ball (0 : ℂ) 1) ∧
      (Pairwise fun t₁ t₂ => Disjoint (D' t₁ '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_o)) (D' t₂ '' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) ε_o))) ∧
      T₂.interiorSupport ⊆ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 := by
  subst hEq; exact ⟨D, hD_diffeo, hD_germ, hD_box_disj, hD_box_half, hD_box_pw, hInt_box⟩

end TorusDisjointHelpers

/-! ## Section 3 — Complete 2-Level Body-Stages Realization (`BodyStagesChart_ST`) -/

section BodyStagesRealization

/-- Complete 2-level `.uncapped` body-stage realization of `G : SmoothModelHeight2Grope4D b`
in ONE smooth open chart `Φ : W ⊆ complexTwoSpace ↪ M`, carrying:
- `r₁`, `r₂`, `bodyTower` (`[.uncapped, .uncapped]`),
- exact incoming product collar agreement with `G.stage1.baseMap` (normal scale `2 * R_in`),
- exact exterior annular collar `Φ (z, 0) = G.stage1.baseMap (oaiEuc2Iso.symm z, 0)` on `1 ≤ ‖z‖ ≤ R_col`,
- pairwise-disjoint embedded framed Stage-2 outlet disks `outletDisk t`, and
- the Stage-2 `IntrinsicStageAtlas_ST` matching `Φ` at every Stage-2 outlet (ready for `exists_kinkyOutletStage_ST`). -/
structure BodyStagesChart_ST
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b) (U_body : Set M) where
  r₁ : TowerStage .uncapped
  r₂ : r₁.Outlet → TowerStage .uncapped
  sites₁_eq :
    r₁.surface.sites = oaiHandleSites_scaled_A9 G.stage1.toThickened.genus G.stage1.genus_pos
      (1 / 8) (by norm_num) (by norm_num)
  siteEquiv₁ : Fin G.stage1.toThickened.genus ≃ r₁.surface.sites.sites
  siteEquiv₁_apply : ∀ j,
    (siteEquiv₁ j).1 = oaiHandleSite_scaled_A9 G.stage1.toThickened.genus G.stage1.genus_pos
      (1 / 8) (by norm_num) j
  sites₂_eq : ∀ (j : Fin G.stage1.toThickened.genus) (f : TorusFactor),
    (r₂ (uncappedOutlet_A8 r₁ (siteEquiv₁ j) f)).surface.sites =
      oaiHandleSites_scaled_A9
        (stage2SurfaceOf_ST G j f).toThickened.genus
        (stage2SurfaceOf_ST G j f).genus_pos
        (1 / 8) (by norm_num) (by norm_num)
  siteEquiv₂ : ∀ (j : Fin G.stage1.toThickened.genus) (f : TorusFactor),
    Fin (stage2SurfaceOf_ST G j f).toThickened.genus ≃
      (r₂ (uncappedOutlet_A8 r₁ (siteEquiv₁ j) f)).surface.sites.sites
  siteEquiv₂_apply : ∀ (j : Fin G.stage1.toThickened.genus) (f : TorusFactor)
    (l : Fin (stage2SurfaceOf_ST G j f).toThickened.genus),
    (siteEquiv₂ j f l).1 =
      oaiHandleSite_scaled_A9
        (stage2SurfaceOf_ST G j f).toThickened.genus
        (stage2SurfaceOf_ST G j f).genus_pos
        (1 / 8) (by norm_num) l
  E₂_s_im : Fin G.stage1.toThickened.genus → TorusFactor → Bool
  E₂_atlas : ∀ (j : Fin G.stage1.toThickened.genus) (f : TorusFactor),
    IntrinsicStageAtlas_ST (stage2SurfaceOf_ST G j f)
      (1 / 8) (by norm_num) (by norm_num) (E₂_s_im j f)
  stage1_attaching_germ : SameBoundaryGerm r₁.surface.attachingBoundary.chart id
  stage2_boundaryMatches : ∀ o : r₁.Outlet,
    SameBoundaryGerm (r₂ o).surface.attachingBoundary.chart (r₁.outletCircle o).chart
  stage2_disjoint_stage1 : ∀ o : r₁.Outlet,
    Disjoint (r₂ o).interiorSupport r₁.support
  stage2_pw_disjoint : Pairwise fun o₁ o₂ : r₁.Outlet =>
    Disjoint (r₂ o₁).interiorSupport (r₂ o₂).interiorSupport
  W : Set complexTwoSpace
  V : Set M
  openW : IsOpen W
  openV : IsOpen V
  Φ : complexTwoSpace → M
  Φ_inv : M → complexTwoSpace
  chart : V ≃ₜ W
  Φ_eq_chart_symm : ∀ z : W, Φ z.1 = (chart.symm z).1
  Φ_inv_eq_chart : ∀ y : V, Φ_inv y.1 = (chart y).1
  Φ_smooth : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W
  Φ_inv_smooth : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Φ_inv V
  Φ_bij : ∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)
  V_sub_U : V ⊆ U_body
  support_sub_W :
    (Tower.attach r₁ (fun o => Tower.attach (r₂ o) (fun o₂ => Tower.terminal ((r₂ o).outletCircle o₂)))).support ⊆ W
  body_image_sub :
    Φ '' (Tower.attach r₁ (fun o => Tower.attach (r₂ o) (fun o₂ => Tower.terminal ((r₂ o).outletCircle o₂)))).support ⊆
      G.toEmbeddedCappedGrope4D.bodyCarrier
  R_col : ℝ
  R_col_gt_one : 1 < R_col
  collar_sub_W : closedAnnularCollarSet_A8 R_col ⊆ W
  collar_disj_bodyInt : Disjoint (annularCollarSet_A8 R_col)
    (Tower.attach r₁ (fun o => Tower.attach (r₂ o) (fun o₂ => Tower.terminal ((r₂ o).outletCircle o₂)))).interiorSupport
  collar_image_eq : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ R_col →
    Φ (z, 0) = G.stage1.baseMap (euc2ProdToEuc4 (oaiEuc2Iso.symm z, 0))
  R_in : ℝ
  R_in_pos : 0 < R_in
  R_in_lt_quarter : R_in < 1 / 4
  t₀_in : ℝ
  t₀_in_lt : t₀_in < 1
  incoming_collar_eq : ∀ (u v : Euc2), t₀_in ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
    let z : complexTwoSpace := (oaiEuc2Iso u, R_in • oaiEuc2Iso v)
    z ∈ W ∧ r₁.surface.attachingBoundary.chart z = z ∧
      Φ z = G.stage1.baseMap (euc2ProdToEuc4 (u, (2 * R_in) • v))
  outletDisk :
    (Tower.attach r₁ (fun o => Tower.attach (r₂ o) (fun o₂ => Tower.terminal ((r₂ o).outletCircle o₂)))).Terminal →
      ambientSelfMap
  outletDisk_diffeo : ∀ t, DiffeoOn (outletDisk t) (zeroSlice closedUnitDisk)
  outletDisk_germ : ∀ t, SameBoundaryGerm (outletDisk t)
    ((Tower.attach r₁ (fun o => Tower.attach (r₂ o) (fun o₂ => Tower.terminal ((r₂ o).outletCircle o₂)))).terminalBoundary t).chart
  outletDisk_disj_body : ∀ t,
    Disjoint (outletDisk t '' zeroSlice (ball (0 : ℂ) 1))
      (Tower.attach r₁ (fun o => Tower.attach (r₂ o) (fun o₂ => Tower.terminal ((r₂ o).outletCircle o₂)))).support
  outletDisk_disj_collar : ∀ t,
    Disjoint (outletDisk t '' zeroSlice (ball (0 : ℂ) 1)) (annularCollarSet_A8 R_col)
  outletDisk_pw_disjoint : Pairwise fun t₁ t₂ =>
    Disjoint (outletDisk t₁ '' zeroSlice (ball (0 : ℂ) 1))
      (outletDisk t₂ '' zeroSlice (ball (0 : ℂ) 1))
  outlet_germ_atlas : ∀ (j₁ : Fin G.stage1.toThickened.genus) (f₁ : TorusFactor)
    (j₂ : Fin (stage2SurfaceOf_ST G j₁ f₁).toThickened.genus)
    (f₂ : TorusFactor),
    let o₁ : r₁.Outlet := uncappedOutlet_A8 r₁ (siteEquiv₁ j₁) f₁
    let o₂ : (r₂ o₁).Outlet := uncappedOutlet_A8 (r₂ o₁) (siteEquiv₂ j₁ f₁ j₂) f₂
    let t : (Tower.attach r₁ (fun o => Tower.attach (r₂ o) (fun o₂ => Tower.terminal ((r₂ o).outletCircle o₂)))).Terminal :=
      ⟨o₁, o₂, ()⟩
    Φ ∘ ((Tower.attach r₁ (fun o => Tower.attach (r₂ o) (fun o₂ => Tower.terminal ((r₂ o).outletCircle o₂)))).terminalBoundary t).chart
      =ᶠ[𝓝ˢ attachingCircle]
      (E₂_atlas j₁ f₁).Ψ ∘
        (oaiHandleSites_scaled_A9
          (stage2SurfaceOf_ST G j₁ f₁).toThickened.genus
          (stage2SurfaceOf_ST G j₁ f₁).genus_pos
          (1 / 8) (by norm_num) (by norm_num)).outletChart
          (oaiHandleSite_scaled_A9
            (stage2SurfaceOf_ST G j₁ f₁).toThickened.genus
            (stage2SurfaceOf_ST G j₁ f₁).genus_pos
            (1 / 8) (by norm_num) j₂)
          f₂ 1

namespace BodyStagesChart_ST

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M} {b : FramedDiskBoundary M K}
  {G : SmoothModelHeight2Grope4D b} {U_body : Set M}

def bodyTower (B : BodyStagesChart_ST G U_body) : Tower :=
  Tower.attach B.r₁ (fun o => Tower.attach (B.r₂ o) (fun o₂ => Tower.terminal ((B.r₂ o).outletCircle o₂)))

lemma bodyTower_hasLevels (B : BodyStagesChart_ST G U_body) :
    B.bodyTower.HasLevels [.uncapped, .uncapped] :=
  ⟨[.uncapped], rfl, fun _ => ⟨[], rfl, fun _ => rfl⟩⟩

lemma bodyTower_admissible (B : BodyStagesChart_ST G U_body) :
    B.bodyTower.Admissible := by
  refine Tower.Admissible.make (fun o => ?_) B.stage2_boundaryMatches ?_ ?_
  · refine Tower.Admissible.make (fun _ => Tower.admissible_leaf)
      (fun _ => SameBoundaryGerm.refl)
      (fun _ => by simp [Tower.interiorSupport, Tower.support])
      (fun _ _ _ => by simp [Tower.interiorSupport, Tower.support])
  · intro o
    have hint : (Tower.attach (B.r₂ o) (fun o₂ => Tower.terminal ((B.r₂ o).outletCircle o₂))).interiorSupport =
        (B.r₂ o).interiorSupport := by
      have hsup : (Tower.attach (B.r₂ o) (fun o₂ => Tower.terminal ((B.r₂ o).outletCircle o₂))).support =
          (B.r₂ o).support := by
        rw [Tower.support, union_eq_left]
        exact iUnion_subset fun o₂ => ((B.r₂ o).tips o₂).trans (B.r₂ o).nostrict
      rw [Tower.interiorSupport, hsup, (B.r₂ o).interiorSupport_eq]; rfl
    rw [hint]; exact B.stage2_disjoint_stage1 o
  · intro o₁ o₂ hne
    have hint (o : B.r₁.Outlet) :
        (Tower.attach (B.r₂ o) (fun o₂ => Tower.terminal ((B.r₂ o).outletCircle o₂))).interiorSupport =
          (B.r₂ o).interiorSupport := by
      have hsup : (Tower.attach (B.r₂ o) (fun o₂ => Tower.terminal ((B.r₂ o).outletCircle o₂))).support =
          (B.r₂ o).support := by
        rw [Tower.support, union_eq_left]
        exact iUnion_subset fun o₂ => ((B.r₂ o).tips o₂).trans (B.r₂ o).nostrict
      rw [Tower.interiorSupport, hsup, (B.r₂ o).interiorSupport_eq]; rfl
    rw [hint o₁, hint o₂]; exact B.stage2_pw_disjoint hne

def stage1OutletEquiv (B : BodyStagesChart_ST G U_body) :
    B.r₁.Outlet ≃ Fin G.stage1.toThickened.genus ⊕ Fin G.stage1.toThickened.genus where
  toFun o := match o.1.2 with
    | .first => .inl (B.siteEquiv₁.symm o.1.1)
    | .second => .inr (B.siteEquiv₁.symm o.1.1)
  invFun i := match i with
    | .inl j => uncappedOutlet_A8 B.r₁ (B.siteEquiv₁ j) .first
    | .inr j => uncappedOutlet_A8 B.r₁ (B.siteEquiv₁ j) .second
  left_inv o := by
    rcases o with ⟨⟨p, f⟩, hf⟩
    cases f <;> exact Subtype.ext (Prod.ext (B.siteEquiv₁.apply_symm_apply p) rfl)
  right_inv i := by cases i <;> simp [uncappedOutlet_A8]

def stage2OutletEquiv (B : BodyStagesChart_ST G U_body)
    (i : Fin G.stage1.toThickened.genus ⊕ Fin G.stage1.toThickened.genus) :
    (B.r₂ (B.stage1OutletEquiv.symm i)).Outlet ≃
      Fin (height2BranchStage G i).toThickened.genus ⊕ Fin (height2BranchStage G i).toThickened.genus :=
  match i with
  | .inl j =>
    { toFun := fun o => match o.1.2 with
        | .first => .inl ((B.siteEquiv₂ j .first).symm o.1.1)
        | .second => .inr ((B.siteEquiv₂ j .first).symm o.1.1)
      invFun := fun k => match k with
        | .inl l => uncappedOutlet_A8 (B.r₂ _) (B.siteEquiv₂ j .first l) .first
        | .inr l => uncappedOutlet_A8 (B.r₂ _) (B.siteEquiv₂ j .first l) .second
      left_inv := fun o => by
        rcases o with ⟨⟨q, f⟩, hf⟩
        cases f <;> exact Subtype.ext (Prod.ext ((B.siteEquiv₂ j .first).apply_symm_apply q) rfl)
      right_inv := fun k => by
        rcases k with l | l
        · exact congrArg Sum.inl ((B.siteEquiv₂ j .first).symm_apply_apply l)
        · exact congrArg Sum.inr ((B.siteEquiv₂ j .first).symm_apply_apply l) }
  | .inr j =>
    { toFun := fun o => match o.1.2 with
        | .first => .inl ((B.siteEquiv₂ j .second).symm o.1.1)
        | .second => .inr ((B.siteEquiv₂ j .second).symm o.1.1)
      invFun := fun k => match k with
        | .inl l => uncappedOutlet_A8 (B.r₂ _) (B.siteEquiv₂ j .second l) .first
        | .inr l => uncappedOutlet_A8 (B.r₂ _) (B.siteEquiv₂ j .second l) .second
      left_inv := fun o => by
        rcases o with ⟨⟨q, f⟩, hf⟩
        cases f <;> exact Subtype.ext (Prod.ext ((B.siteEquiv₂ j .second).apply_symm_apply q) rfl)
      right_inv := fun k => by
        rcases k with l | l
        · exact congrArg Sum.inl ((B.siteEquiv₂ j .second).symm_apply_apply l)
        · exact congrArg Sum.inr ((B.siteEquiv₂ j .second).symm_apply_apply l) }

def capIndexEquiv (B : BodyStagesChart_ST G U_body) :
    B.bodyTower.Terminal ≃ Height2CapIndex G :=
  (Equiv.sigmaCongrRight fun o₁ => Equiv.sigmaPUnit ((B.r₂ o₁).Outlet)).trans
    ((Equiv.sigmaCongrLeft' B.stage1OutletEquiv).trans
      (Equiv.sigmaCongrRight B.stage2OutletEquiv))

lemma injOn_Φ (B : BodyStagesChart_ST G U_body) : InjOn B.Φ B.W := by
  intro x hx y hy hEq
  have h1 : B.chart.symm ⟨x, hx⟩ = B.chart.symm ⟨y, hy⟩ := by
    apply Subtype.ext
    rw [← B.Φ_eq_chart_symm ⟨x, hx⟩, ← B.Φ_eq_chart_symm ⟨y, hy⟩, hEq]
  exact congrArg Subtype.val (B.chart.symm.injective h1)

lemma Φ_mapsTo_V (B : BodyStagesChart_ST G U_body) {x : complexTwoSpace} (hx : x ∈ B.W) :
    B.Φ x ∈ B.V := by
  rw [B.Φ_eq_chart_symm ⟨x, hx⟩]
  exact (B.chart.symm ⟨x, hx⟩).2

end BodyStagesChart_ST

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option maxErrors 250 in
/-- **Main 2-Level Body-Stages Realization Theorem (`exists_bodyStagesChart_ST`)**:
Realizes ANY smooth embedded height-2 grope `G : SmoothModelHeight2Grope4D b` inside ANY open
`U_body ⊇ G.toEmbeddedCappedGrope4D.bodyCarrier`. -/
theorem exists_bodyStagesChart_ST
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b) {U_body : Set M}
    (hU_open : IsOpen U_body)
    (hBody_sub : G.toEmbeddedCappedGrope4D.bodyCarrier ⊆ U_body) :
    Nonempty (BodyStagesChart_ST G U_body) := by
  classical
  let g₁ : ℕ := G.stage1.toThickened.genus
  have hg₁ : 1 ≤ g₁ := G.stage1.genus_pos
  let g₂ : Fin g₁ → TorusFactor → ℕ := fun j f => (stage2SurfaceOf_ST G j f).toThickened.genus
  have hg₂ : ∀ j f, 1 ≤ g₂ j f := fun j f => (stage2SurfaceOf_ST G j f).genus_pos
  -- Step 1: Standard normalized 2-level `.uncapped` OAI tower box matching `(g₁, g₂)`.
  let tree : GenusTree_ST 2 :=
    .branch g₁ hg₁ (fun j f => .single (g₂ j f) (hg₂ j f))
  obtain ⟨B_std⟩ := exists_std_uncapped_tower_box_ST tree
  have hLev2 : B_std.tower.HasLevels [.uncapped, .uncapped] := B_std.hasLevels
  -- Destructure `B_std.tower` as `Tower.attach r₁ (fun o => Tower.attach (r₂ o) (fun o₂ => Tower.terminal ((r₂ o).outletCircle o₂)))`:
  cases hT_eq : B_std.tower with
  | terminal g =>
    rw [hT_eq] at hLev2; exact absurd hLev2 (by simp [Tower.HasLevels])
  | attach r₁ kid =>
    rename_i m₁
    cases m₁ with
    | partiallyCapped =>
      rw [hT_eq] at hLev2; simp [Tower.HasLevels] at hLev2
    | uncapped =>
      have hMatch1 := B_std.matchesTree
      rw [hT_eq] at hMatch1
      obtain ⟨hSites₁, hMatchKid⟩ := hMatch1
      have hAdm1 := B_std.admissible
      rw [hT_eq] at hAdm1
      have hLevKid : ∀ o : r₁.Outlet, (kid o).HasLevels [.uncapped] := by
        rw [hT_eq] at hLev2
        exact (Tower.depth_attach.mp hLev2).2
      -- Site bijection for Stage 1:
      let C₁ := oaiHandleSites_scaled_A9 g₁ hg₁ (1 / 8) (by norm_num) (by norm_num)
      let p₁ : Fin g₁ → ScaledDisk := oaiHandleSite_scaled_A9 g₁ hg₁ (1 / 8) (by norm_num)
      let siteEquiv₁ : Fin g₁ ≃ r₁.surface.sites.sites :=
        (oaiHandleSites_scaled_A9_equiv g₁ hg₁ (1 / 8) (by norm_num) (by norm_num)).trans
          (Equiv.subtypeEquiv (Equiv.refl ScaledDisk) (fun x => by rw [hSites₁]; rfl))
      have hsiteEquiv₁_apply : ∀ j : Fin g₁, (siteEquiv₁ j).1 = p₁ j := fun _ => rfl
      -- Extract `r₂ : r₁.Outlet → TowerStage .uncapped` from `kid o`:
      have hex_r₂ : ∀ o : r₁.Outlet,
          ∃ r₂_o : TowerStage .uncapped,
            kid o = Tower.attach r₂_o (fun o₂ => Tower.terminal (r₂_o.outletCircle o₂)) ∧
            r₂_o.surface.sites =
              oaiHandleSites_scaled_A9 (g₂ (siteEquiv₁.symm o.1.1) o.1.2)
                (hg₂ (siteEquiv₁.symm o.1.1) o.1.2) (1 / 8) (by norm_num) (by norm_num) := by
        intro o
        have hlo := hLevKid o
        let j := siteEquiv₁.symm o.1.1
        let f := o.1.2
        have hmem_j : p₁ j ∈ r₁.surface.sites.sites := by
          rw [← hsiteEquiv₁_apply j]; exact (siteEquiv₁ j).2
        have ho_eq : o = ⟨(⟨p₁ j, hmem_j⟩, f), Or.inl rfl⟩ := by
          apply Subtype.ext; apply Prod.ext
          · apply Subtype.ext
            change o.1.1.1 = p₁ j
            rw [← hsiteEquiv₁_apply j]
            exact congrArg Subtype.val (siteEquiv₁.apply_symm_apply o.1.1).symm
          · rfl
        have hm := hMatchKid j f hmem_j
        rw [← ho_eq] at hm
        cases hko : kid o with
        | terminal g =>
          rw [hko] at hlo; simp [Tower.HasLevels] at hlo
        | attach r₂_o kid₂ =>
          rename_i m₂
          cases m₂ with
          | partiallyCapped =>
            rw [hko] at hlo; simp [Tower.HasLevels] at hlo
          | uncapped =>
            rw [hko] at hm
            obtain ⟨hs₂, hkid₂⟩ := hm
            refine ⟨r₂_o, ?_, hs₂⟩
            congr 1; funext o₂; exact hkid₂ o₂
      choose r₂ hkid_eq hSites₂_raw using hex_r₂
      -- Identify `B_std.tower` with `Tower.attach r₁ (fun o => Tower.attach (r₂ o) ...)`:
      let bodyT : Tower :=
        Tower.attach r₁ (fun o => Tower.attach (r₂ o) (fun o₂ => Tower.terminal ((r₂ o).outletCircle o₂)))
      have hbodyT_eq : B_std.tower = bodyT := by
        rw [hT_eq]; dsimp only [bodyT]; congr 1; funext o; exact hkid_eq o
      have hkid_supp (o : r₁.Outlet) : (kid o).support = (r₂ o).support := by
        rw [hkid_eq o, Tower.support, union_eq_left]
        exact iUnion_subset fun o₂ => ((r₂ o).tips o₂).trans (r₂ o).nostrict
      have hkid_int (o : r₁.Outlet) : (kid o).interiorSupport = (r₂ o).interiorSupport := by
        rw [Tower.interiorSupport, hkid_supp o, (r₂ o).interiorSupport_eq]
        rw [hkid_eq o]; rfl
      have hSites₂ : ∀ (j : Fin g₁) (f : TorusFactor),
          (r₂ (uncappedOutlet_A8 r₁ (siteEquiv₁ j) f)).surface.sites =
            oaiHandleSites_scaled_A9
              (stage2SurfaceOf_ST G j f).toThickened.genus
              (stage2SurfaceOf_ST G j f).genus_pos
              (1 / 8) (by norm_num) (by norm_num) := by
        intro j f
        have h := hSites₂_raw (uncappedOutlet_A8 r₁ (siteEquiv₁ j) f)
        have hsym : siteEquiv₁.symm (uncappedOutlet_A8 r₁ (siteEquiv₁ j) f).1.1 = j :=
          siteEquiv₁.symm_apply_apply j
        have hf : (uncappedOutlet_A8 r₁ (siteEquiv₁ j) f).1.2 = f := rfl
        rw [hsym, hf] at h
        exact h
      let siteEquiv₂ : ∀ (j : Fin g₁) (f : TorusFactor),
          Fin (stage2SurfaceOf_ST G j f).toThickened.genus ≃
            (r₂ (uncappedOutlet_A8 r₁ (siteEquiv₁ j) f)).surface.sites.sites := fun j f =>
        (oaiHandleSites_scaled_A9_equiv
          (stage2SurfaceOf_ST G j f).toThickened.genus
          (stage2SurfaceOf_ST G j f).genus_pos
          (1 / 8) (by norm_num) (by norm_num)).trans
          (Equiv.subtypeEquiv (Equiv.refl ScaledDisk) (fun x => by rw [hSites₂ j f]; rfl))
      -- Step 2: Build Stage-1 intrinsic embedding `E₁_A9` with `stage1NormBridge_ST`.
      obtain ⟨s_im₁, θ₁, hθ₁⟩ := exists_stage1NormBridge_oaiEuc2Iso_ST
      let N_in₁ : ℂ → Euc2 := fun w => WithLp.toLp 2 ![w.re, (if s_im₁ then (1 : ℝ) else -1) * w.im]
      obtain ⟨E₁_A9⟩ := exists_intrinsic_oai_stage_embedding_A9 G.stage1
        (1 / 8) (by norm_num) (by norm_num) false
        (G_outer := id)
        contDiffOn_id (fun _ _ => rfl) (fun _ _ _ => rfl) (injOn_id _)
        (fun z _ => by rw [fderiv_id]; exact Function.bijective_id)
        (R_v := 1 / 2) (by norm_num)
        (N_norm := stage1NormBridge_ST s_im₁ θ₁) (N_in := N_in₁)
        (stage1NormBridge_ST_contDiff s_im₁ θ₁).contDiffOn
        (stage1NormBridge_ST_zero s_im₁ θ₁)
        (fun r hr w _ => stage1NormBridge_ST_eq_in s_im₁ θ₁ hr w)
        (fun r w hw => stage1NormBridge_ST_norm_le_one s_im₁ θ₁ r hw)
        (fun r w _ => stage1NormBridge_ST_bijective_fderiv s_im₁ θ₁ r w)
      let E₁ : IntrinsicStageAtlas_ST G.stage1 (1 / 8) (by norm_num) (by norm_num) s_im₁ :=
        E₁_A9.toAtlas_ST
      -- Pull `E₁` back along `r₁.surface`:
      obtain ⟨W₁_raw, Φ₁, hW₁_open, hr₁_sub_W₁, hΦ₁_cd_euc, hΦ₁_bij_euc, hΦ₁_inj_r₁,
        hΦ₁_eq_E₁, hΦ₁_img_E₁, hΦ₁_att_germ, hΦ₁_out_germ⟩ :=
        pullback_by_oai_framedSurface_ST E₁ r₁.surface hSites₁
      have hΦ₁_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ₁ W₁_raw := by
        have hcomp := hΦ₁_cd_euc.comp oaiEuc4ToComplex_A9.symm.contDiff.contMDiff.contMDiffOn
          (fun x (hx : x ∈ W₁_raw) => show oaiEuc4ToComplex_A9 (oaiEuc4ToComplex_A9.symm x) ∈ W₁_raw by
            rwa [ContinuousLinearEquiv.apply_symm_apply])
        refine hcomp.congr fun x _ =>
          (congrArg Φ₁ (oaiEuc4ToComplex_A9.apply_symm_apply x)).symm
      have hΦ₁_bij : ∀ z ∈ W₁_raw, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ₁ z) ∘ Φ₁) z) := by
        intro z hz
        have hval : (Φ₁ ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 z) = Φ₁ z :=
          congrArg Φ₁ (oaiEuc4ToComplex_A9.apply_symm_apply z)
        have hcd_euc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
            (chartAt Euc4 (Φ₁ z) ∘ (Φ₁ ∘ oaiEuc4ToComplex_A9)) (oaiComplexToEuc4_A9 z) :=
          ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ₁ z)).contMDiffAt
            ((chartAt Euc4 (Φ₁ z)).open_source.mem_nhds (hval.symm ▸ mem_chart_source Euc4 (Φ₁ z)))).comp
            (oaiComplexToEuc4_A9 z)
            (hΦ₁_cd_euc.contMDiffAt ((hW₁_open.preimage oaiEuc4ToComplex_A9.continuous).mem_nhds
              (show oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 z) ∈ W₁_raw by
                simpa [oaiComplexToEuc4_A9] using hz)))
        have hdiff := (contMDiffAt_iff_contDiffAt.mp hcd_euc).differentiableAt (by simp)
        have hfn : chartAt Euc4 (Φ₁ z) ∘ Φ₁ =
            (chartAt Euc4 (Φ₁ z) ∘ (Φ₁ ∘ oaiEuc4ToComplex_A9)) ∘ ⇑oaiEuc4ToComplex_A9.symm := by
          funext x; simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
        have hcomp := (hdiff.hasFDerivAt.comp z oaiEuc4ToComplex_A9.symm.hasFDerivAt).fderiv
        rw [hfn, hcomp]
        exact (hΦ₁_bij_euc z hz).comp oaiEuc4ToComplex_A9.symm.bijective
      -- Restrict `Φ₁` to an open neighborhood `W₁` of `r₁.surface.image` on which `Φ₁` is injective
      -- and maps into `U_body`:
      have hΦ₁_r₁_sub_U : Φ₁ '' r₁.surface.image ⊆ U_body := by
        rw [hΦ₁_img_E₁]
        exact E₁_A9.zeroSection_sub_thickening.trans
          (subset_union_left.trans (subset_union_left.trans hBody_sub))
      let W₁_U : Set complexTwoSpace := W₁_raw ∩ Φ₁ ⁻¹' U_body
      have hW₁_U_open : IsOpen W₁_U := hΦ₁_cd.continuousOn.isOpen_inter_preimage hW₁_open hU_open
      have hr₁_sub_W₁U : r₁.surface.image ⊆ W₁_U := fun x hx =>
        ⟨hr₁_sub_W₁ hx, hΦ₁_r₁_sub_U (mem_image_of_mem _ hx)⟩
      obtain ⟨W₁_euc, _, hW₁e_open, hK₁_sub_W₁e, hW₁e_sub_U, hΦ₁_inj_W₁e, _, _, _, _⟩ :=
        exists_open_diffeo_of_compact_injOn
          (hW₁_U_open.preimage oaiEuc4ToComplex_A9.continuous)
          (by
            have heq : oaiEuc4ToComplex_A9 ⁻¹' r₁.surface.image = oaiEuc4ToComplex_A9.symm '' r₁.surface.image := by
              ext z; constructor
              · intro hz; exact ⟨oaiEuc4ToComplex_A9 z, hz, ContinuousLinearEquiv.symm_apply_apply _ _⟩
              · rintro ⟨x, hx, rfl⟩; simpa using hx
            rw [heq]; exact r₁.surface.isCompact_image.image oaiEuc4ToComplex_A9.symm.continuous)
          (preimage_mono hr₁_sub_W₁U)
          (hΦ₁_cd_euc.mono (preimage_mono inter_subset_left))
          (fun z hz => by
            have h1 := hΦ₁_bij_euc (oaiEuc4ToComplex_A9 z) hz.1
            simpa [oaiComplexToEuc4_A9] using h1)
          (fun x hx y hy hEq => oaiEuc4ToComplex_A9.injective (hΦ₁_inj_r₁ hx hy hEq))
      let W₁ : Set complexTwoSpace := oaiEuc4ToComplex_A9.symm ⁻¹' W₁_euc
      have hW₁_o : IsOpen W₁ := hW₁e_open.preimage oaiEuc4ToComplex_A9.symm.continuous
      have hW₁_sub_raw : W₁ ⊆ W₁_raw := fun x hx => by simpa using (hW₁e_sub_U hx).1
      have hW₁_img_U : Φ₁ '' W₁ ⊆ U_body := by
        rintro _ ⟨x, hx, rfl⟩; simpa using (hW₁e_sub_U hx).2
      have hr₁_sub_W₁' : r₁.surface.image ⊆ W₁ := fun x hx =>
        hK₁_sub_W₁e (by simpa using hx)
      have hΦ₁_inj_W₁ : InjOn Φ₁ W₁ := fun x hx y hy hEq =>
        oaiEuc4ToComplex_A9.symm.injective (hΦ₁_inj_W₁e hx hy (by simpa using hEq))
      -- Step 3: Extract `t₀_in ∈ (7/8, 1)`, `R_col > 1`, `R_in ∈ (0, 1/4)` around `attachingCircle`!
      have hAtt_germ_id : SameBoundaryGerm r₁.surface.attachingBoundary.chart id := by
        have h := B_std.attaching_germ
        rw [hT_eq] at h; exact h
      have hStage1_disj_s2 : ∀ o : r₁.Outlet,
          Disjoint (G.stage1.baseMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1}))
            ((stage2SurfaceOf_ST G (siteEquiv₁.symm o.1.1) o.1.2).toThickened.thickening ∪
              G.stage1.torusMap (siteEquiv₁.symm o.1.1) '' modelPuncturedTorus4D) := by
        intro o
        let j := siteEquiv₁.symm o.1.1
        have hsub_base : G.stage1.baseMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1}) ⊆
            G.stage1.baseMap '' (handleToEuc4 '' puncturedDiscBase g₁ hg₁) := by
          refine image_mono (image_mono fun p hp => ?_)
          have hp1 : ‖(p.1 : Euc2)‖ = 1 := hp
          exact outerAnnulus_subset_puncturedDiscBase g₁ hg₁ (by change (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖; linarith)
        have hdisj_tor : Disjoint
            (G.stage1.baseMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1}))
            (G.stage1.torusMap j '' modelPuncturedTorus4D) := by
          rw [Set.disjoint_left]
          rintro y ⟨_, ⟨p, hp1, rfl⟩, rfl⟩ htor
          have hp1' : ‖(p.1 : Euc2)‖ = 1 := hp1
          have hp_mem : G.stage1.baseMap (handleToEuc4 p) ∈
              G.stage1.baseMap '' (handleToEuc4 '' punctureSeam g₁ j) := by
            rw [← G.stage1.base_inter_torus j]
            exact ⟨hsub_base ⟨_, ⟨p, hp1, rfl⟩, rfl⟩, htor⟩
          rcases hp_mem with ⟨_, ⟨q, hq_seam, rfl⟩, hEq⟩
          have hpq := handleToEuc4_inj_ST
            (G.stage1.injOn_base
              (mem_image_of_mem _ (outerAnnulus_subset_puncturedDiscBase g₁ hg₁ (by change (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖; linarith)))
              (mem_image_of_mem _ (fun j' => by
                by_cases hjj : j' = j
                · subst hjj; exact le_of_eq hq_seam.symm
                · have hdisj_b := punctureBall_disjoint_ST hg₁ hjj
                  have hq_in : q.1.1 ∈ closedBall (punctureCenter g₁ j) (punctureRadius g₁) :=
                    mem_closedBall_iff_norm.mpr hq_seam.le
                  by_contra hlt
                  exact Set.disjoint_left.mp hdisj_b
                    (mem_closedBall_iff_norm.mpr (le_of_not_ge hlt)) hq_in)) hEq.symm)
          have hq_lt := punctureBall_norm_lt_quarter hg₁ j hq_seam.le
          rw [← hpq] at hq_lt
          linarith
        refine disjoint_union_right.mpr ⟨?_, hdisj_tor⟩
        rw [Set.disjoint_left]
        rintro y ⟨_, ⟨p, hp1, rfl⟩, rfl⟩ hs2
        have hy_s1 : G.stage1.baseMap (handleToEuc4 p) ∈ G.stage1.toThickened.thickening := by
          rw [G.stage1.thickening_eq]; exact Or.inl (hsub_base ⟨_, ⟨p, hp1, rfl⟩, rfl⟩)
        have hbasis_sub_tor : (stage2SurfaceOf_ST G j o.1.2).toThickened.thickening ∩ G.stage1.toThickened.thickening ⊆
            G.stage1.torusMap j '' modelPuncturedTorus4D := by
          cases hf : o.1.2 with
          | first =>
            dsimp only [stage2SurfaceOf_ST]; rw [G.stage2A_inter_stage1 j]
            exact (G.stage1.basisA_subset_bdry j).trans sdiff_subset
          | second =>
            dsimp only [stage2SurfaceOf_ST]; rw [G.stage2B_inter_stage1 j]
            exact (G.stage1.basisB_subset_bdry j).trans sdiff_subset
        exact Set.disjoint_left.mp hdisj_tor ⟨_, ⟨p, hp1, rfl⟩, rfl⟩ (hbasis_sub_tor ⟨hs2, hy_s1⟩)
      -- Closed set of Stage-2 + Stage-1-torus carrier avoided near `attachingCircle`:
      let K_s2tor : Set M :=
        ⋃ o : r₁.Outlet,
          ((stage2SurfaceOf_ST G (siteEquiv₁.symm o.1.1) o.1.2).toThickened.thickening ∪
            G.stage1.torusMap (siteEquiv₁.symm o.1.1) '' modelPuncturedTorus4D)
      have hK_s2tor_cl : IsClosed K_s2tor := by
        refine isClosed_iUnion_of_finite fun o => IsClosed.union ?_ ?_
        · exact (stage2SurfaceOf_ST G (siteEquiv₁.symm o.1.1) o.1.2).toThickened.isCompact_thickening.isClosed
        · have hcpt : IsCompact modelPuncturedTorus4D := by
            let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
            let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
            have hcl : IsClosed torusPunctured2D :=
              isClosed_le continuous_const
                ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
                  (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
            refine (hcl.isCompact.prod isCompact_univ).image ?_
            have h0 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.2.1 : Euc2) 0) :=
              (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
            have h1 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.2.1 : Euc2) 1) :=
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
            have hθc : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.1.1 : Euc2)) :=
              continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
            have hφc : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.1.2 : Euc2)) :=
              continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
            exact continuous_euc2ProdToEuc4.comp
              (((continuous_const.add (continuous_const.mul h0)).smul hθc).prodMk
                ((continuous_const.add (continuous_const.mul h1)).smul hφc))
          exact (hcpt.image_of_continuousOn
            ((G.stage1.contMDiffOn_torusMap _).continuousOn.mono (G.stage1.torus_subset_dom _))).isClosed
      have hAtt_nhd : {z : complexTwoSpace |
          z ∈ W₁ ∧ z.1 ∈ E₁.O_base ∧ z.2 ∈ ball (0 : ℂ) (min (1 / 2) E₁.R_dom) ∧
          r₁.surface.attachingBoundary.chart z = z ∧
          Φ₁ (r₁.surface.attachingBoundary.chart z) = E₁.Ψ (C₁.thickenedBase z) ∧
          Φ₁ z ∉ K_s2tor} ∈ 𝓝ˢ attachingCircle := by
        have hAtt_eq_supp : attachingCircle = r₁.surface.attachingBoundary.support := by
          rw [← standardFramedCircle_A8_support, ← hAtt_germ_id.framedCircle_image_eq]
        have h1 : W₁ ∈ 𝓝ˢ attachingCircle :=
          hW₁_o.mem_nhdsSet.mpr (hAtt_eq_supp ▸ r₁.surface.attachingBoundary_subset_image.trans hr₁_sub_W₁')
        have h2 : E₁.O_base ×ˢ ball (0 : ℂ) (min (1 / 2) E₁.R_dom) ∈ 𝓝ˢ attachingCircle := by
          refine (E₁.open_O_base.prod isOpen_ball).mem_nhdsSet.mpr ?_
          rintro ⟨z, w⟩ hzw
          rw [attachingCircle_iff] at hzw
          refine ⟨E₁.puncturedDisk_sub_O_base ?_, ?_⟩
          · exact C₁.unitCircle_subset_puncturedDisk (mem_unitCircleSet.mpr hzw.1)
          · rw [hzw.2]; exact mem_ball_self (lt_min (by norm_num) E₁.R_dom_pos)
        have h3 : {z | r₁.surface.attachingBoundary.chart z = z} ∈ 𝓝ˢ attachingCircle := hAtt_germ_id
        have h4 : {z | Φ₁ (r₁.surface.attachingBoundary.chart z) = E₁.Ψ (C₁.thickenedBase z)} ∈
            𝓝ˢ attachingCircle := hΦ₁_att_germ
        have h5 : W₁ ∩ Φ₁ ⁻¹' K_s2torᶜ ∈ 𝓝ˢ attachingCircle := by
          refine ((hΦ₁_cd.mono hW₁_sub_raw).continuousOn.isOpen_inter_preimage hW₁_o
            hK_s2tor_cl.isOpen_compl).mem_nhdsSet.mpr ?_
          rintro z hz
          have hz_W₁ : z ∈ W₁ := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp h1 z hz)
          refine ⟨hz_W₁, ?_⟩
          have hz_att := attachingCircle_iff.mp hz
          have hz_id : r₁.surface.attachingBoundary.chart z = z :=
            (mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp h3 z hz) : z ∈ _)
          have hz_eq : Φ₁ z = E₁.Ψ (C₁.thickenedBase z) := by
            have h4z : Φ₁ (r₁.surface.attachingBoundary.chart z) = E₁.Ψ (C₁.thickenedBase z) :=
              (mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp h4 z hz) : z ∈ _)
            rwa [hz_id] at h4z
          have hz_O := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp h2 z hz)
          have hbase_eq : Φ₁ z = G.stage1.baseMap (euc2ProdToEuc4 (oaiEuc2Iso.symm z.1, 0)) := by
            rw [hz_eq]
            have hE := E₁_A9.outer_base_eq z.1 (by linarith [hz_att.1]) hz_O.1 z.2
              (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hz_O.2).trans_le (min_le_right _ _)))
            change E₁_A9.Ψ (C₁.planeInclusion z.1, z.2) = _
            dsimp only [C₁]
            dsimp only [Bool.false_eq_true, ↓reduceIte, id_eq] at hE
            simpa [hz_att.2, stage1NormBridge_ST_zero] using hE
          rw [mem_preimage, mem_compl_iff, hbase_eq]
          intro hmem
          rcases mem_iUnion.mp hmem with ⟨o, ho⟩
          let p : StandardHandle :=
            (⟨oaiEuc2Iso.symm z.1, mem_closedBall_zero_iff.mpr (by rw [LinearIsometryEquiv.norm_map, hz_att.1])⟩,
             ⟨0, mem_closedBall_self zero_le_one⟩)
          exact Set.disjoint_left.mp (hStage1_disj_s2 o)
            ⟨handleToEuc4 p, ⟨p, by change ‖oaiEuc2Iso.symm z.1‖ = 1; rw [LinearIsometryEquiv.norm_map, hz_att.1], rfl⟩, rfl⟩ ho
        filter_upwards [h1, h2, h3, h4, h5] with z hz1 hz2 hz3 hz4 hz5
        exact ⟨hz1, hz2.1, hz2.2, hz3, hz4, hz5.2⟩
      obtain ⟨δ_att, hδ_att_pos, hδ_att_lt, hAnn_box⟩ :=
        exists_annular_box_of_mem_nhdsSet_ST hAtt_nhd
      let δ_c : ℝ := min (min δ_att (1 / 16)) (1 / 8)
      have hδc_pos : 0 < δ_c := lt_min (lt_min hδ_att_pos (by norm_num)) (by norm_num)
      have hδc_le : δ_c ≤ δ_att := (min_le_left _ _).trans (min_le_left _ _)
      have hδc_lt16 : δ_c ≤ 1 / 16 := (min_le_left _ _).trans (min_le_right _ _)
      let t₀_in : ℝ := 1 - δ_c / 2
      let R_col : ℝ := 1 + δ_c / 2
      let R_in : ℝ := δ_c / 2
      have ht₀_gt : 7 / 8 < t₀_in := by dsimp [t₀_in]; linarith
      have ht₀_lt : t₀_in < 1 := by dsimp [t₀_in]; linarith
      have hRcol_gt1 : 1 < R_col := by dsimp [R_col]; linarith
      have hRin_pos : 0 < R_in := by dsimp [R_in]; linarith
      have hRin_ltq : R_in < 1 / 4 := by dsimp [R_in]; linarith
      have hbox_mem (z : complexTwoSpace) (hlo : t₀_in ≤ ‖z.1‖) (hhi : ‖z.1‖ ≤ R_col)
          (hw : ‖z.2‖ ≤ R_in) :
          z ∈ W₁ ∧ z.1 ∈ E₁.O_base ∧ z.2 ∈ ball (0 : ℂ) (min (1 / 2) E₁.R_dom) ∧
          r₁.surface.attachingBoundary.chart z = z ∧
          Φ₁ (r₁.surface.attachingBoundary.chart z) = E₁.Ψ (C₁.thickenedBase z) ∧
          Φ₁ z ∉ K_s2tor := by
        apply hAnn_box z
        · dsimp [t₀_in] at hlo; linarith
        · dsimp [R_col] at hhi; linarith
        · dsimp [R_in] at hw; linarith
      have hCol_sub_W₁ : closedAnnularCollarSet_A8 R_col ⊆ W₁ := fun z hz =>
        (hbox_mem z (by linarith [hz.1]) hz.2.1 (by rw [hz.2.2, norm_zero]; exact hRin_pos.le)).1
      have hCol_eq_base : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ R_col →
          Φ₁ (z, 0) = G.stage1.baseMap (euc2ProdToEuc4 (oaiEuc2Iso.symm z, 0)) := by
        intro z h1 hR
        have hb := hbox_mem (z, 0) (by linarith) hR (by rw [norm_zero]; exact hRin_pos.le)
        have h1' : Φ₁ (z, 0) = E₁.Ψ (C₁.thickenedBase (z, 0)) := by
          have := hb.2.2.2.2.1; rwa [hb.2.2.2.1] at this
        rw [h1']
        have hE := E₁_A9.outer_base_eq z (by linarith) hb.2.1 0
          (mem_ball_self E₁.R_dom_pos)
        simpa [E₁, IntrinsicOAIStageEmbedding_A9.toAtlas_ST, C₁, HandleSites.thickenedBase,
          stage1NormBridge_ST_zero] using hE
      have hIn_eq_base : ∀ (u v : Euc2), t₀_in ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
          let z : complexTwoSpace := (oaiEuc2Iso u, R_in • oaiEuc2Iso v)
          z ∈ W₁ ∧ r₁.surface.attachingBoundary.chart z = z ∧
            Φ₁ z = G.stage1.baseMap (euc2ProdToEuc4 (u, (2 * R_in) • v)) := by
        intro u v hlo hhi hv z
        have hz1 : ‖z.1‖ = ‖u‖ := LinearIsometryEquiv.norm_map oaiEuc2Iso u
        have hz2 : ‖z.2‖ ≤ R_in := by
          change ‖R_in • oaiEuc2Iso v‖ ≤ R_in
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRin_pos, LinearIsometryEquiv.norm_map]
          nlinarith
        have hb := hbox_mem z (by linarith) (by linarith) hz2
        refine ⟨hb.1, hb.2.2.2.1, ?_⟩
        have h1' : Φ₁ z = E₁.Ψ (C₁.thickenedBase z) := by
          have := hb.2.2.2.2.1; rwa [hb.2.2.2.1] at this
        rw [h1']
        have hE := E₁_A9.outer_base_eq z.1 (by linarith) hb.2.1 z.2
          (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hb.2.2.1).trans_le (min_le_right _ _)))
        have hbridge : stage1NormBridge_ST s_im₁ θ₁ ‖z.1‖ z.2 = (2 * R_in) • v := by
          rw [stage1NormBridge_ST_eq_outer s_im₁ θ₁ (by linarith)]
          rw [hθ₁ z.2]
          change (2 : ℝ) • oaiEuc2Iso.symm (R_in • oaiEuc2Iso v) = (2 * R_in) • v
          rw [map_smul, oaiEuc2Iso.symm_apply_apply, smul_smul]
        rw [hbridge] at hE
        dsimp only [Bool.false_eq_true, ↓reduceIte, id_eq] at hE
        have hsym_u : oaiEuc2Iso.symm z.1 = u := oaiEuc2Iso.symm_apply_apply u
        rw [hsym_u] at hE
        exact hE
      -- Step 4: Build Stage-2 intrinsic atlases `E₂ o` via `exists_stage2_atlas_ST` and pull back along `r₂ o`!
      have hE₁_base_disj : ∀ (j : Fin g₁),
          ∀ z ∈ C₁.puncturedDisk, ∀ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
            θφ ∈ torusPunctured2D →
            1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 →
            ‖v‖ ≤ 1 → v ≠ 0 →
            E₁.Ψ (C₁.planeInclusion z, 0) ≠ G.stage1.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v) := by
        intro j z hz θφ v hθφ hdist hv _ hEq
        exact baseMap_disj_torusMap_far_ST G.stage1 j (E₁_A9.zeroSection_base_sub z hz)
          hθφ hdist hv hEq
      have hex_E₂ (j : Fin g₁) (f : TorusFactor) :
          let S₂ := stage2SurfaceOf_ST G j f
          let side : Bool := match f with | .first => false | .second => true
          let s_im₂ : Bool := stage2OutImSign_ST side (E₁.oriPos j) s_im₁
          let C₂ := oaiHandleSites_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) (by norm_num)
          ∃ E₂ : IntrinsicStageAtlas_ST S₂ (1 / 8) (by norm_num) (by norm_num) s_im₂,
            (E₂.Ψ ∘ C₂.thickenedBase =ᶠ[𝓝ˢ attachingCircle] E₁.Ψ ∘ C₁.outletChart (p₁ j) f 1) ∧
            (E₂.Ψ '' C₂.zeroSection ⊆ S₂.toThickened.thickening ∪ G.stage1.torusMap j '' modelPuncturedTorus4D) ∧
            Disjoint (E₂.Ψ '' (C₂.interior ×ˢ ({(0 : ℂ)} : Set ℂ))) (E₁.Ψ '' C₁.zeroSection) ∧
            (∀ x ∈ C₂.interior ×ˢ ({(0 : ℂ)} : Set ℂ),
              E₂.Ψ x ∈ S₂.toThickened.thickening ∨
              ∃ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
                θφ ∈ torusPunctured2D ∧
                1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 ∧
                ‖v‖ ≤ 1 ∧ (if side then v 0 < 0 else 0 < v 0) ∧
                E₂.Ψ x = G.stage1.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v)) := by
        intro S₂ side s_im₂ C₂
        have hInter : S₂.toThickened.thickening ∩ G.stage1.toThickened.thickening =
            Set.range (match f with | .first => G.stage1.toThickened.basisA j | .second => G.stage1.toThickened.basisB j).map := by
          cases f
          · exact G.stage2A_inter_stage1 j
          · exact G.stage2B_inter_stage1 j
        have hDisj : Disjoint (E₁.Ψ '' C₁.zeroSection)
            (S₂.toThickened.thickening \ Set.range (match f with | .first => G.stage1.toThickened.basisA j | .second => G.stage1.toThickened.basisB j).map) := by
          rw [Set.disjoint_left]
          intro y hy1 hy2
          have hy_s1 : y ∈ G.stage1.toThickened.thickening := E₁_A9.zeroSection_sub_thickening hy1
          exact hy2.2 (hInter ▸ ⟨hy2.1, hy_s1⟩)
        exact exists_stage2_atlas_ST G.stage1 E₁ j f S₂ hInter hDisj (hE₁_base_disj j)
      choose E₂_jf hE₂_col hE₂_sub hE₂_disj1 hE₂_class using hex_E₂
      -- Pull back each `E₂_jf` along `(r₂ o).surface`:
      have hex_pull₂ (o : r₁.Outlet) :
          let j := siteEquiv₁.symm o.1.1
          let f := o.1.2
          let S₂ := stage2SurfaceOf_ST G j f
          let C₂ := oaiHandleSites_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) (by norm_num)
          ∃ (W₂ : Set complexTwoSpace) (Φ₂ : complexTwoSpace → M),
            IsOpen W₂ ∧
            (r₂ o).surface.image ⊆ W₂ ∧
            ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ₂ W₂ ∧
            (∀ z ∈ W₂, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ₂ z) ∘ Φ₂) z)) ∧
            InjOn Φ₂ (r₂ o).surface.image ∧
            Φ₂ '' W₂ ⊆ U_body ∧
            (Φ₂ '' (r₂ o).interiorSupport = (E₂_jf j f).Ψ '' (C₂.interior ×ˢ ({(0 : ℂ)} : Set ℂ))) ∧
            (Φ₂ '' (r₂ o).surface.image ⊆ S₂.toThickened.thickening ∪ G.stage1.torusMap j '' modelPuncturedTorus4D) ∧
            (Φ₂ =ᶠ[𝓝ˢ (r₁.outletCircle o).support] Φ₁) ∧
            (∀ (l : Fin S₂.toThickened.genus) (f₂ : TorusFactor),
              let p₂ := oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) l
              let hS2o : (r₂ o).surface.sites = C₂ := hSites₂_raw o
              let o₂ : (r₂ o).surface.Outlet := (⟨p₂, hS2o.symm ▸ ⟨l, rfl⟩⟩, f₂)
              Φ₂ ∘ ((r₂ o).surface.outgoingBoundary o₂).chart =ᶠ[𝓝ˢ attachingCircle]
                (E₂_jf j f).Ψ ∘ C₂.outletChart p₂ f₂ 1) := by
        intro j f S₂ C₂
        have hS2o : (r₂ o).surface.sites = C₂ := hSites₂_raw o
        obtain ⟨W₂_raw, Φ₂, hW₂_o, hr₂_sub, hΦ₂_cd_euc, hΦ₂_bij_euc, hΦ₂_inj,
          hΦ₂_eq, hΦ₂_img, hΦ₂_att, hΦ₂_out⟩ :=
          pullback_by_oai_framedSurface_ST (E₂_jf j f) (r₂ o).surface hS2o
        have hΦ₂_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ₂ W₂_raw := by
          have hcomp := hΦ₂_cd_euc.comp oaiEuc4ToComplex_A9.symm.contDiff.contMDiff.contMDiffOn
            (fun x (hx : x ∈ W₂_raw) => show oaiEuc4ToComplex_A9 (oaiEuc4ToComplex_A9.symm x) ∈ W₂_raw by
              rwa [ContinuousLinearEquiv.apply_symm_apply])
          refine hcomp.congr fun x _ =>
            (congrArg Φ₂ (oaiEuc4ToComplex_A9.apply_symm_apply x)).symm
        have hΦ₂_bij : ∀ z ∈ W₂_raw, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ₂ z) ∘ Φ₂) z) := by
          intro z hz
          have hval : (Φ₂ ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 z) = Φ₂ z :=
            congrArg Φ₂ (oaiEuc4ToComplex_A9.apply_symm_apply z)
          have hcd_euc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
              (chartAt Euc4 (Φ₂ z) ∘ (Φ₂ ∘ oaiEuc4ToComplex_A9)) (oaiComplexToEuc4_A9 z) :=
            ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ₂ z)).contMDiffAt
              ((chartAt Euc4 (Φ₂ z)).open_source.mem_nhds (hval.symm ▸ mem_chart_source Euc4 (Φ₂ z)))).comp
              (oaiComplexToEuc4_A9 z)
              (hΦ₂_cd_euc.contMDiffAt ((hW₂_o.preimage oaiEuc4ToComplex_A9.continuous).mem_nhds
                (show oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 z) ∈ W₂_raw by
                  simpa [oaiComplexToEuc4_A9] using hz)))
          have hdiff := (contMDiffAt_iff_contDiffAt.mp hcd_euc).differentiableAt (by simp)
          have hfn : chartAt Euc4 (Φ₂ z) ∘ Φ₂ =
              (chartAt Euc4 (Φ₂ z) ∘ (Φ₂ ∘ oaiEuc4ToComplex_A9)) ∘ ⇑oaiEuc4ToComplex_A9.symm := by
            funext x; simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
          have hcomp := (hdiff.hasFDerivAt.comp z oaiEuc4ToComplex_A9.symm.hasFDerivAt).fderiv
          rw [hfn, hcomp]
          exact (hΦ₂_bij_euc z hz).comp oaiEuc4ToComplex_A9.symm.bijective
        have hΦ₂_img_sub : Φ₂ '' (r₂ o).surface.image ⊆
            S₂.toThickened.thickening ∪ G.stage1.torusMap j '' modelPuncturedTorus4D :=
          hΦ₂_img.symm ▸ hE₂_sub j f
        have hΦ₂_img_U : Φ₂ '' (r₂ o).surface.image ⊆ U_body := by
          refine hΦ₂_img_sub.trans (union_subset ?_ ?_)
          · dsimp only [S₂, stage2SurfaceOf_ST, f]
            cases o.1.2
            · exact (subset_iUnion (fun j' => (G.stage2A j').toThickened.thickening) j).trans
                (subset_union_right.trans (subset_union_left.trans hBody_sub))
            · exact (subset_iUnion (fun j' => (G.stage2B j').toThickened.thickening) j).trans
                (subset_union_right.trans hBody_sub)
          · intro y hy
            exact (subset_union_left.trans (subset_union_left.trans hBody_sub))
              (G.stage1.thickening_eq ▸ Or.inr (mem_iUnion.mpr ⟨j, hy⟩))
        let W₂ : Set complexTwoSpace := W₂_raw ∩ Φ₂ ⁻¹' U_body
        have hW₂_open : IsOpen W₂ := hΦ₂_cd.continuousOn.isOpen_inter_preimage hW₂_o hU_open
        have hInt_eq : Φ₂ '' (r₂ o).interiorSupport = (E₂_jf j f).Ψ '' (C₂.interior ×ˢ ({(0 : ℂ)} : Set ℂ)) := by
          have hr₂_int : (r₂ o).interiorSupport = (r₂ o).surface.interiorImage := by
            rw [(r₂ o).interiorSupport_eq, (r₂ o).support_of_single_sheet (by simp)]; rfl
          rw [hr₂_int]
          exact interiorImage_eq_zeroSection_interior_ST (r₂ o).surface hS2o Φ₂ (E₂_jf j f).Ψ hΦ₂_eq
        -- Match `Φ₂ =ᶠ[𝓝ˢ (r₁.outletCircle o).support] Φ₁`:
        have hGerm_match : Φ₂ =ᶠ[𝓝ˢ (r₁.outletCircle o).support] Φ₁ := by
          have hBdy_germ : SameBoundaryGerm (r₂ o).surface.attachingBoundary.chart (r₁.outletCircle o).chart := by
            have h := hAdm1.entry o
            rw [hkid_eq o] at h; exact h
          have h1 : Φ₂ ∘ (r₂ o).surface.attachingBoundary.chart =ᶠ[𝓝ˢ attachingCircle]
              E₁.Ψ ∘ C₁.outletChart (p₁ j) f 1 :=
            hΦ₂_att.trans (hE₂_col j f)
          have h2 : Φ₁ ∘ (r₁.outletCircle o).chart =ᶠ[𝓝ˢ attachingCircle]
              E₁.Ψ ∘ C₁.outletChart (p₁ j) f 1 := by
            have htw : r₁.surface.twists (p₁ j) f = 1 := by
              have hfree := r₁.freeFactorUntwisted (siteEquiv₁ j, f) (Or.inl rfl)
              simpa [FramedSurface.outletRotation, hsiteEquiv₁_apply j] using hfree
            have hraw := hΦ₁_out_germ j f
            dsimp only at hraw
            rw [show r₁.surface.twists (oaiHandleSite_scaled_A9 g₁ hg₁ (1 / 8) (by norm_num) j) f = 1 from htw] at hraw
            have hmem_j : oaiHandleSite_scaled_A9 g₁ hg₁ (1 / 8) (by norm_num) j ∈ r₁.surface.sites.sites :=
              hSites₁.symm ▸ (⟨j, rfl⟩ : oaiHandleSite_scaled_A9 g₁ hg₁ (1 / 8) (by norm_num) j ∈ C₁.sites)
            have hval_eq : (⟨oaiHandleSite_scaled_A9 g₁ hg₁ (1 / 8) (by norm_num) j,
                hmem_j⟩ : r₁.surface.sites.sites) = o.1.1 :=
              Subtype.ext (by
                change p₁ j = o.1.1.1
                rw [← hsiteEquiv₁_apply j]
                exact congrArg Subtype.val (siteEquiv₁.apply_symm_apply o.1.1))
            have ho_eq : ((⟨oaiHandleSite_scaled_A9 g₁ hg₁ (1 / 8) (by norm_num) j,
                hmem_j⟩ : r₁.surface.sites.sites), f) = o.1 :=
              Prod.ext hval_eq rfl
            rw [TowerStage.outletCircle, ← ho_eq]
            exact hraw
          have h3 : Φ₂ ∘ (r₁.outletCircle o).chart =ᶠ[𝓝ˢ attachingCircle]
              Φ₁ ∘ (r₁.outletCircle o).chart := by
            have hleft : Φ₂ ∘ (r₁.outletCircle o).chart =ᶠ[𝓝ˢ attachingCircle]
                Φ₂ ∘ (r₂ o).surface.attachingBoundary.chart :=
              hBdy_germ.symm.fun_comp Φ₂
            exact (hleft.trans h1).trans h2.symm
          obtain ⟨e_c, hAtt_src, _, he_eq⟩ :=
            (r₁.outletCircle o).diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
          rw [Filter.EventuallyEq, Filter.eventually_iff, mem_nhdsSet_iff_forall]
          rintro y ⟨x, hx, rfl⟩
          have hx_src : x ∈ e_c.source := hAtt_src hx
          have hyeq : e_c x = (r₁.outletCircle o).chart x := congrFun he_eq x
          have hy_tgt : (r₁.outletCircle o).chart x ∈ e_c.target := hyeq ▸ e_c.map_source hx_src
          have h3x : (Φ₂ ∘ (r₁.outletCircle o).chart) =ᶠ[𝓝 x] (Φ₁ ∘ (r₁.outletCircle o).chart) :=
            mem_nhdsSet_iff_forall.mp h3 x hx
          have hsym_cont : ContinuousAt e_c.symm ((r₁.outletCircle o).chart x) :=
            e_c.symm.continuousOn.continuousAt (e_c.open_target.mem_nhds hy_tgt)
          have hsym_val : e_c.symm ((r₁.outletCircle o).chart x) = x := by
            rw [← hyeq, e_c.left_inv hx_src]
          have hpull := h3x.comp_tendsto (hsym_val ▸ hsym_cont.tendsto)
          filter_upwards [hpull, e_c.open_target.mem_nhds hy_tgt] with z hz hz_tgt
          have hez : (r₁.outletCircle o).chart (e_c.symm z) = z := by
            rw [← congrFun he_eq (e_c.symm z), e_c.right_inv hz_tgt]
          simpa [Function.comp_apply, hez] using hz
        refine ⟨W₂, Φ₂, hW₂_open, fun x hx => ⟨hr₂_sub hx, hΦ₂_img_U (mem_image_of_mem _ hx)⟩,
          hΦ₂_cd.mono inter_subset_left, fun z hz => hΦ₂_bij z hz.1, hΦ₂_inj,
          by rintro _ ⟨x, hx, rfl⟩; exact hx.2, hInt_eq, hΦ₂_img_sub, hGerm_match, ?_⟩
        intro l f₂ p₂ _ o₂
        have htw : (r₂ o).surface.twists p₂ f₂ = 1 := by
          have hfree := (r₂ o).freeFactorUntwisted o₂ (Or.inl rfl)
          simpa [FramedSurface.outletRotation, o₂] using hfree
        have hraw := hΦ₂_out l f₂
        dsimp only at hraw ⊢
        rw [show (r₂ o).surface.twists (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) l) f₂ = 1 from htw] at hraw
        exact hraw
      choose W₂ Φ₂ hW₂_open hr₂_sub_W₂ hΦ₂_cd hΦ₂_bij hΦ₂_inj hΦ₂_U hΦ₂_int_eq hΦ₂_img_sub
        hΦ₂_germ hΦ₂_out using hex_pull₂
      -- Step 5: Separate Stage-2 interiors in `complexTwoSpace` from `K_base = r₁.support ∪ closedAnnularCollarSet_A8 R_col`
      -- and glue `Φ₁` + `Φ₂ o` on `K_tot = bodyT.support ∪ closedAnnularCollarSet_A8 R_col`!
      let K_base : Set complexTwoSpace := r₁.support ∪ closedAnnularCollarSet_A8 R_col
      have hK_base_comp : IsCompact K_base :=
        r₁.compact_support.union (isCompact_closedAnnularCollarSet_A8 R_col)
      have hr₁_supp_eq : r₁.support = r₁.surface.image := r₁.support_of_single_sheet (by simp)
      have hK_base_sub_W₁ : K_base ⊆ W₁ :=
        union_subset (hr₁_supp_eq.symm ▸ hr₁_sub_W₁') hCol_sub_W₁
      have hInt_disj_base : ∀ o : r₁.Outlet, Disjoint (r₂ o).interiorSupport K_base := by
        intro o
        refine disjoint_union_right.mpr ⟨?_, ?_⟩
        · rw [← hkid_int o]
          exact hAdm1.interior_disjoint o
        · rw [Set.disjoint_left]
          intro x hx hcol
          have hx_in_box : x ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 := by
            apply B_std.interior_sub_box
            rw [hT_eq]
            have hx_kid : x ∈ (kid o).support := (kid o).nostrict (hkid_int o ▸ hx)
            refine ⟨Or.inr (mem_iUnion.mpr ⟨o, hx_kid⟩), ?_⟩
            exact Set.disjoint_left.mp (hAdm1.internal o) hx_kid
          have hlt : ‖x.1‖ < 1 := mem_ball_zero_iff.mp hx_in_box.1
          linarith [hcol.1]
      have hInt_pw : Pairwise fun o₁ o₂ : r₁.Outlet =>
          Disjoint (r₂ o₁).interiorSupport (r₂ o₂).interiorSupport := by
        intro o₁ o₂ hne
        rw [← hkid_int o₁, ← hkid_int o₂]
        exact hAdm1.apart hne
      have hInt_cl_disj : ∀ o₁ o₂ : r₁.Outlet, o₁ ≠ o₂ →
          Disjoint (closure (r₂ o₁).interiorSupport) (r₂ o₂).interiorSupport := by
        intro o₁ o₂ hne
        have hcl : closure (r₂ o₁).interiorSupport ⊆ (r₂ o₁).support :=
          closure_minimal (r₂ o₁).nostrict (r₂ o₁).compact_support.isClosed
        refine (disjoint_left.mpr ?_).mono_left hcl
        intro x hx₁ hx₂
        rw [(r₂ o₁).support_eq_union] at hx₁
        rcases hx₁ with hx₁i | hx₁b
        · exact disjoint_left.mp (hInt_pw hne) hx₁i hx₂
        · have hb : x ∈ (r₁.outletCircle o₁).support := by
            have h := hAdm1.entry o₁
            rw [hkid_eq o₁] at h
            exact h.framedCircle_image_eq ▸ hx₁b
          exact disjoint_left.mp (hInt_disj_base o₂) hx₂ (Or.inl ((r₁.tips o₁).trans r₁.nostrict hb))
      obtain ⟨U_mod, hU_mod_open, hU_mod_sub, hU_mod_disj_base, hU_mod_pw⟩ :=
        exists_separated_open_nbhds_of_closure_disjoint_A8 hK_base_comp.isClosed
          (fun o => (r₂ o).interiorSupport) hInt_disj_base hInt_cl_disj
      -- Pairwise disjointness of `Φ₂ o '' (r₂ o).interiorSupport` in `M` and disjointness from `Φ₁ '' K_base`:
      have hM_int_disj_base (o : r₁.Outlet) :
          Disjoint (Φ₂ o '' (r₂ o).interiorSupport) (Φ₁ '' K_base) := by
        rw [hΦ₂_int_eq o, image_union, disjoint_union_right]
        refine ⟨?_, ?_⟩
        · rw [hr₁_supp_eq, hΦ₁_img_E₁]
          exact hE₂_disj1 (siteEquiv₁.symm o.1.1) o.1.2
        · rw [Set.disjoint_left]
          rintro y hy ⟨z, hz_col, rfl⟩
          have hsub_s2 := hE₂_sub (siteEquiv₁.symm o.1.1) o.1.2 (image_mono (prod_mono sdiff_subset Subset.rfl) hy)
          have hb := hbox_mem z (by linarith [hz_col.1]) hz_col.2.1 (by rw [hz_col.2.2, norm_zero]; exact hRin_pos.le)
          exact hb.2.2.2.2.2 (mem_iUnion.mpr ⟨o, hsub_s2⟩)
      have hM_int_pw : Pairwise fun o₁ o₂ : r₁.Outlet =>
          Disjoint (Φ₂ o₁ '' (r₂ o₁).interiorSupport) (Φ₂ o₂ '' (r₂ o₂).interiorSupport) := by
        intro o₁ o₂ hne
        rw [hΦ₂_int_eq o₁, hΦ₂_int_eq o₂, Set.disjoint_left]
        rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
        have hne_jf : siteEquiv₁.symm o₁.1.1 ≠ siteEquiv₁.symm o₂.1.1 ∨ o₁.1.2 ≠ o₂.1.2 := by
          by_contra hnot
          push Not at hnot
          apply hne
          apply Subtype.ext; apply Prod.ext
          · exact siteEquiv₁.symm.injective hnot.1
          · exact hnot.2
        have hcl₁ := hE₂_class (siteEquiv₁.symm o₁.1.1) o₁.1.2 x₁ hx₁
        have hcl₂ := hE₂_class (siteEquiv₁.symm o₂.1.1) o₂.1.2 x₂ hx₂
        rw [hEq] at hcl₂
        exact stage2_interior_pw_disjoint_ST G hne_jf hcl₁ hcl₂
      -- Patchwise gluing in `complexTwoSpace` (identical clean construction to `exists_threeLevel_collaredTower_chart_A8`):
      have hex_patch (o : r₁.Outlet) :
          ∃ (O_o W_oi : Set complexTwoSpace),
            IsOpen O_o ∧ IsOpen W_oi ∧
            (r₁.outletCircle o).support ⊆ O_o ∧
            O_o ⊆ W₁ ∩ W₂ o ∧
            EqOn (Φ₂ o) Φ₁ O_o ∧
            (r₂ o).support \ O_o ⊆ W_oi ∧
            W_oi ⊆ W₂ o ∧
            closure W_oi ⊆ U_mod o := by
        have hr₂_supp_eq : (r₂ o).support = (r₂ o).surface.image := (r₂ o).support_of_single_sheet (by simp)
        have hBdy_germ : SameBoundaryGerm (r₂ o).surface.attachingBoundary.chart (r₁.outletCircle o).chart := by
          have h := hAdm1.entry o; rw [hkid_eq o] at h; exact h
        have hEq_nhd : {x | x ∈ W₁ ∧ x ∈ W₂ o ∧ Φ₂ o x = Φ₁ x} ∈ 𝓝ˢ (r₁.outletCircle o).support :=
          Filter.inter_mem
            (hW₁_o.mem_nhdsSet.mpr (((r₁.tips o).trans r₁.nostrict).trans (hr₁_supp_eq.symm ▸ hr₁_sub_W₁')))
            (Filter.inter_mem
              ((hW₂_open o).mem_nhdsSet.mpr
                ((hBdy_germ.framedCircle_image_eq.symm ▸ (r₂ o).surface.attachingBoundary_subset_image).trans (hr₂_sub_W₂ o)))
              (hΦ₂_germ o))
        obtain ⟨O_o, hO_open, hg_sub_O, hO_prop⟩ := _root_.mem_nhdsSet_iff_exists.mp hEq_nhd
        have hK_int_comp : IsCompact ((r₂ o).support \ O_o) := (r₂ o).compact_support.diff hO_open
        have hK_int_sub_int : (r₂ o).support \ O_o ⊆ (r₂ o).interiorSupport := by
          rintro x ⟨hx_s, hx_nO⟩
          rw [(r₂ o).interiorSupport_eq]
          refine ⟨hx_s, fun hx_b => hx_nO (hg_sub_O ?_)⟩
          rwa [hBdy_germ.framedCircle_image_eq] at hx_b
        obtain ⟨W_oi, hW_oi_open, hK_sub_Woi, hcl_Woi⟩ :=
          exists_open_closure_subset_of_compact_A8 hK_int_comp ((hW₂_open o).inter (hU_mod_open o))
            (fun x hx => ⟨hr₂_sub_W₂ o (hr₂_supp_eq ▸ hx.1), hU_mod_sub o (hK_int_sub_int hx)⟩)
        exact ⟨O_o, W_oi, hO_open, hW_oi_open, hg_sub_O,
          fun x hx => ⟨(hO_prop hx).1, (hO_prop hx).2.1⟩,
          fun x hx => (hO_prop hx).2.2,
          hK_sub_Woi,
          fun x hx => (hcl_Woi (subset_closure hx)).1,
          hcl_Woi.trans inter_subset_right⟩
      choose O_o W_oi hO_open hWoi_open hg_sub_O hO_sub hO_eq hKint_sub hWoi_sub hcl_Woi using hex_patch
      let W_body_s : Set complexTwoSpace := W₁ \ ⋃ o : r₁.Outlet, closure (W_oi o)
      have hW_body_s_open : IsOpen W_body_s :=
        hW₁_o.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closure)
      have hK_base_sub_Wbs : K_base ⊆ W_body_s := by
        intro x hx
        refine ⟨hK_base_sub_W₁ hx, fun hmem => ?_⟩
        obtain ⟨o, ho⟩ := mem_iUnion.mp hmem
        exact disjoint_left.mp (hU_mod_disj_base o) (hcl_Woi o ho) hx
      let O_o' : r₁.Outlet → Set complexTwoSpace := fun o =>
        O_o o \ ⋃ o' : {o' : r₁.Outlet // o' ≠ o}, closure (W_oi o'.1)
      have hO'_open : ∀ o, IsOpen (O_o' o) := fun o =>
        (hO_open o).sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closure)
      let W_o_s : r₁.Outlet → Set complexTwoSpace := fun o => O_o' o ∪ W_oi o
      have hWo_s_open : ∀ o, IsOpen (W_o_s o) := fun o => (hO'_open o).union (hWoi_open o)
      have hWo_s_sub : ∀ o, W_o_s o ⊆ W₂ o := fun o =>
        union_subset (sdiff_subset.trans ((hO_sub o).trans inter_subset_right)) (hWoi_sub o)
      have hr₂_sub_Wos : ∀ o, (r₂ o).support ⊆ W_o_s o := by
        intro o x hx
        by_cases hxO : x ∈ O_o o
        · refine Or.inl ⟨hxO, fun hmem => ?_⟩
          obtain ⟨⟨o', hne⟩, ho'⟩ := mem_iUnion.mp hmem
          have hxU' : x ∈ U_mod o' := hcl_Woi o' ho'
          by_cases hxb : x ∈ (r₂ o).surface.attachingBoundary.support
          · have hBdy_germ : SameBoundaryGerm (r₂ o).surface.attachingBoundary.chart (r₁.outletCircle o).chart := by
              have h := hAdm1.entry o; rw [hkid_eq o] at h; exact h
            rw [hBdy_germ.framedCircle_image_eq] at hxb
            exact disjoint_left.mp (hU_mod_disj_base o') hxU' (Or.inl ((r₁.tips o).trans r₁.nostrict hxb))
          · exact disjoint_left.mp (hU_mod_pw hne) hxU' (hU_mod_sub o ((r₂ o).interiorSupport_eq.symm ▸ ⟨hx, hxb⟩))
        · exact Or.inr (hKint_sub o ⟨hx, hxO⟩)
      have h_agree_body (o : r₁.Outlet) {x : complexTwoSpace} (hxo : x ∈ W_o_s o) (hxb : x ∈ W_body_s) :
          Φ₂ o x = Φ₁ x := by
        rcases hxo with hxO | hxoi
        · exact hO_eq o hxO.1
        · exact (hxb.2 (mem_iUnion.mpr ⟨o, subset_closure hxoi⟩)).elim
      have h_agree_pair (o₁ o₂ : r₁.Outlet) {x : complexTwoSpace} (hx₁ : x ∈ W_o_s o₁) (hx₂ : x ∈ W_o_s o₂) :
          Φ₂ o₁ x = Φ₂ o₂ x := by
        by_cases heq : o₁ = o₂
        · subst heq; rfl
        · have hn₁ : x ∉ W_oi o₁ := by
            intro h1
            rcases hx₂ with hxO₂ | hxoi₂
            · exact hxO₂.2 (mem_iUnion.mpr ⟨⟨o₁, heq⟩, subset_closure h1⟩)
            · exact disjoint_left.mp (hU_mod_pw heq) (hcl_Woi o₁ (subset_closure h1))
                (hcl_Woi o₂ (subset_closure hxoi₂))
          have hn₂ : x ∉ W_oi o₂ := by
            intro h2
            rcases hx₁ with hxO₁ | hxoi₁
            · exact hxO₁.2 (mem_iUnion.mpr ⟨⟨o₂, Ne.symm heq⟩, subset_closure h2⟩)
            · exact disjoint_left.mp (hU_mod_pw heq) (hcl_Woi o₁ (subset_closure hxoi₁))
                (hcl_Woi o₂ (subset_closure h2))
          rw [hO_eq o₁ (hx₁.resolve_right hn₁).1, hO_eq o₂ (hx₂.resolve_right hn₂).1]
      let W_glued : Set complexTwoSpace := W_body_s ∪ ⋃ o : r₁.Outlet, W_o_s o
      have hW_glued_open : IsOpen W_glued := hW_body_s_open.union (isOpen_iUnion hWo_s_open)
      let Φ_glued : complexTwoSpace → M := fun x =>
        if h : ∃ o : r₁.Outlet, x ∈ W_o_s o then Φ₂ (Classical.choose h) x else Φ₁ x
      have hΦ_glued_eq_o (o : r₁.Outlet) : EqOn Φ_glued (Φ₂ o) (W_o_s o) := fun x hx => by
        have hex : ∃ o' : r₁.Outlet, x ∈ W_o_s o' := ⟨o, hx⟩
        dsimp only [Φ_glued]; rw [dite_eq_left hex]
        exact h_agree_pair (Classical.choose hex) o (Classical.choose_spec hex) hx
      have hΦ_glued_eq_body : EqOn Φ_glued Φ₁ W_body_s := fun x hx => by
        dsimp only [Φ_glued]; split_ifs with hex
        · exact h_agree_body (Classical.choose hex) (Classical.choose_spec hex) hx
        · rfl
      have hΦ_glued_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_glued W_glued := by
        intro x hx
        rcases hx with hxb | hxo
        · have hcd := (hΦ₁_cd.mono hW₁_sub_raw).contMDiffAt (hW₁_o.mem_nhds hxb.1)
          exact (hcd.congr_of_eventuallyEq (Filter.eventually_of_mem (hW_body_s_open.mem_nhds hxb)
            fun _ hy => hΦ_glued_eq_body hy)).contMDiffWithinAt
        · obtain ⟨o, hxo⟩ := mem_iUnion.mp hxo
          have hcd := (hΦ₂_cd o).contMDiffAt ((hW₂_open o).mem_nhds (hWo_s_sub o hxo))
          exact (hcd.congr_of_eventuallyEq (Filter.eventually_of_mem ((hWo_s_open o).mem_nhds hxo)
            fun _ hy => hΦ_glued_eq_o o hy)).contMDiffWithinAt
      have hΦ_glued_bij : ∀ z ∈ W_glued, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_glued z) ∘ Φ_glued) z) := by
        intro z hz
        rcases hz with hzb | hzo
        · have hev : Φ_glued =ᶠ[𝓝 z] Φ₁ :=
            Filter.eventually_of_mem (hW_body_s_open.mem_nhds hzb) fun _ hy => hΦ_glued_eq_body hy
          rw [hev.eq_of_nhds, (hev.fun_comp (chartAt Euc4 (Φ₁ z))).fderiv_eq]
          exact hΦ₁_bij z (hW₁_sub_raw hzb.1)
        · obtain ⟨o, hzo⟩ := mem_iUnion.mp hzo
          have hev : Φ_glued =ᶠ[𝓝 z] Φ₂ o :=
            Filter.eventually_of_mem ((hWo_s_open o).mem_nhds hzo) fun _ hy => hΦ_glued_eq_o o hy
          rw [hev.eq_of_nhds, (hev.fun_comp (chartAt Euc4 (Φ₂ o z))).fderiv_eq]
          exact hΦ₂_bij o z (hWo_s_sub o hzo)
      have hΦ_glued_U : Φ_glued '' W_glued ⊆ U_body := by
        rintro _ ⟨x, hx, rfl⟩
        rcases hx with hxb | hxo
        · rw [hΦ_glued_eq_body hxb]; exact hW₁_img_U (mem_image_of_mem _ hxb.1)
        · obtain ⟨o, hxo⟩ := mem_iUnion.mp hxo
          rw [hΦ_glued_eq_o o hxo]; exact hΦ₂_U o (mem_image_of_mem _ (hWo_s_sub o hxo))
      -- Compact `K_tot := bodyT.support ∪ closedAnnularCollarSet_A8 R_col` + injectivity:
      let K_tot : Set complexTwoSpace := bodyT.support ∪ closedAnnularCollarSet_A8 R_col
      have hbodyT_supp_eq : bodyT.support = r₁.support ∪ ⋃ o : r₁.Outlet, (r₂ o).interiorSupport := by
        rw [← hbodyT_eq, hT_eq, Tower.support]
        ext x; constructor
        · rintro (hx | hx)
          · exact Or.inl hx
          · obtain ⟨o, ho⟩ := mem_iUnion.mp hx
            rw [hkid_supp o, (r₂ o).support_eq_union] at ho
            rcases ho with hoi | hob
            · exact Or.inr (mem_iUnion.mpr ⟨o, hoi⟩)
            · have h := hAdm1.entry o; rw [hkid_eq o] at h
              exact Or.inl ((r₁.tips o).trans r₁.nostrict (h.framedCircle_image_eq ▸ hob))
        · rintro (hx | hx)
          · exact Or.inl hx
          · obtain ⟨o, ho⟩ := mem_iUnion.mp hx
            exact Or.inr (mem_iUnion.mpr ⟨o, hkid_supp o ▸ (r₂ o).nostrict ho⟩)
      have hK_tot_eq : K_tot = K_base ∪ ⋃ o : r₁.Outlet, (r₂ o).interiorSupport := by
        dsimp only [K_tot, K_base]; rw [hbodyT_supp_eq]; exact union_right_comm _ _ _
      have hK_tot_comp : IsCompact K_tot :=
        bodyT.compact_support.union (isCompact_closedAnnularCollarSet_A8 R_col)
      have hK_tot_sub : K_tot ⊆ W_glued := by
        rw [hK_tot_eq]
        refine union_subset (hK_base_sub_Wbs.trans subset_union_left) (iUnion_subset fun o => ?_)
        exact ((r₂ o).nostrict.trans (hr₂_sub_Wos o)).trans ((subset_iUnion W_o_s o).trans subset_union_right)
      -- Also include the incoming product collar compactum `K_in := {(oaiEuc2Iso u, R_in • oaiEuc2Iso v) | t₀_in ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1}`!
      let K_in : Set complexTwoSpace :=
        {z : complexTwoSpace | t₀_in ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ R_in}
      have hK_in_comp : IsCompact K_in := by
        have hsub : K_in ⊆ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) R_in := fun z hz =>
          ⟨mem_closedBall_zero_iff.mpr hz.2.1, mem_closedBall_zero_iff.mpr hz.2.2⟩
        have hcl : IsClosed K_in :=
          (isClosed_le continuous_const (continuous_norm.comp continuous_fst)).inter
            ((isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
              (isClosed_le (continuous_norm.comp continuous_snd) continuous_const))
        exact ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 R_in)).of_isClosed_subset hcl hsub
      -- Wait: make `W_oi o` avoid `K_in` too? Actually `K_in ⊆ W₁` and `K_in ∩ U_mod o` might overlap ONLY if `r₂ o` reaches `‖z.1‖ ≥ t₀_in`,
      -- which is IMPOSSIBLE because `B_std.D_box_sub_half` puts ALL Stage-2 supports inside `ball 0 (1/2) ×ˢ ball 0 1`!
      -- Even better: `K_in ⊆ W_glued`? Wait: we only need `K_in ⊆ W_body_s`! Let's check:
      -- `K_in` is compact and disjoint from `(r₂ o).support` because `r₂ o` is inside `ball 0 (1/2) ×ˢ ball 0 1`?
      -- Actually `B_std.interior_flat_outer` says `15/16 < ‖p.1‖ → p.2 = 0` on `B_std.tower.interiorSupport`, and `hΦ₁_inj_W₁` ALREADY gives injectivity on `K_base ∪ K_in`!
      -- Let's check `InjOn Φ_glued K_tot` first, then shrink `R_in` to fit inside `W_final` (SO MUCH SIMPLER — 5 LINES!!)!
      have hK_tot_inj : InjOn Φ_glued K_tot := by
        intro x hx y hy hEq
        rw [hK_tot_eq] at hx hy
        rcases hx with hxb | hxo <;> rcases hy with hyb | hyo
        · rw [hΦ_glued_eq_body (hK_base_sub_Wbs hxb), hΦ_glued_eq_body (hK_base_sub_Wbs hyb)] at hEq
          exact hΦ₁_inj_W₁ (hK_base_sub_W₁ hxb) (hK_base_sub_W₁ hyb) hEq
        · obtain ⟨o, hyo⟩ := mem_iUnion.mp hyo
          rw [hΦ_glued_eq_body (hK_base_sub_Wbs hxb),
              hΦ_glued_eq_o o (hr₂_sub_Wos o ((r₂ o).nostrict hyo))] at hEq
          exact (Set.disjoint_left.mp (hM_int_disj_base o) (mem_image_of_mem _ hyo)
            (hEq ▸ mem_image_of_mem _ hxb)).elim
        · obtain ⟨o, hxo⟩ := mem_iUnion.mp hxo
          rw [hΦ_glued_eq_o o (hr₂_sub_Wos o ((r₂ o).nostrict hxo)),
              hΦ_glued_eq_body (hK_base_sub_Wbs hyb)] at hEq
          exact (Set.disjoint_left.mp (hM_int_disj_base o) (mem_image_of_mem _ hxo)
            (hEq.symm ▸ mem_image_of_mem _ hyb)).elim
        · obtain ⟨o₁, hxo₁⟩ := mem_iUnion.mp hxo
          obtain ⟨o₂, hyo₂⟩ := mem_iUnion.mp hyo
          rw [hΦ_glued_eq_o o₁ (hr₂_sub_Wos o₁ ((r₂ o₁).nostrict hxo₁)),
              hΦ_glued_eq_o o₂ (hr₂_sub_Wos o₂ ((r₂ o₂).nostrict hyo₂))] at hEq
          by_cases hoeq : o₁ = o₂
          · subst hoeq
            have hs_eq : (r₂ o₁).support = (r₂ o₁).surface.image := (r₂ o₁).support_of_single_sheet (by simp)
            exact hΦ₂_inj o₁ (hs_eq ▸ (r₂ o₁).nostrict hxo₁) (hs_eq ▸ (r₂ o₁).nostrict hyo₂) hEq
          · exact (Set.disjoint_left.mp (hM_int_pw hoeq) (mem_image_of_mem _ hxo₁)
              (hEq ▸ mem_image_of_mem _ hyo₂)).elim
      -- Step 6: Apply `exists_open_diffeo_of_compact_injOn` across `complexTwoToEuc4CLE_A8`!
      let U_euc : Set Euc4 := complexTwoToEuc4CLE_A8.symm ⁻¹' W_glued
      let K_euc : Set Euc4 := complexTwoToEuc4CLE_A8.symm ⁻¹' K_tot
      let F_euc : Euc4 → M := Φ_glued ∘ complexTwoToEuc4CLE_A8.symm
      have hU_euc_open : IsOpen U_euc := hW_glued_open.preimage complexTwoToEuc4CLE_A8.symm.continuous
      have hK_euc_comp : IsCompact K_euc := by
        have heq : K_euc = complexTwoToEuc4CLE_A8 '' K_tot := by
          ext z; constructor
          · intro hz; exact ⟨complexTwoToEuc4CLE_A8.symm z, hz, ContinuousLinearEquiv.apply_symm_apply _ _⟩
          · rintro ⟨x, hx, rfl⟩; simpa [K_euc] using hx
        rw [heq]; exact hK_tot_comp.image complexTwoToEuc4CLE_A8.continuous
      have hF_euc_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_euc U_euc :=
        hΦ_glued_cd.comp complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.contMDiffOn (fun _ hx => hx)
      have hF_euc_bij : ∀ z ∈ U_euc, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_euc z) ∘ F_euc) z) := by
        intro z hz
        have hcd : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞
            (chartAt Euc4 (Φ_glued (complexTwoToEuc4CLE_A8.symm z)) ∘ Φ_glued) (complexTwoToEuc4CLE_A8.symm z) :=
          ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ_glued (complexTwoToEuc4CLE_A8.symm z))).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            (hΦ_glued_cd.contMDiffAt (hW_glued_open.mem_nhds hz))
        have hdiff := (contMDiffAt_iff_contDiffAt.mp hcd).differentiableAt (by simp)
        have hcomp := (hdiff.hasFDerivAt.comp z complexTwoToEuc4CLE_A8.symm.hasFDerivAt).fderiv
        have hfn : chartAt Euc4 (F_euc z) ∘ F_euc =
            (chartAt Euc4 (Φ_glued (complexTwoToEuc4CLE_A8.symm z)) ∘ Φ_glued) ∘ ⇑complexTwoToEuc4CLE_A8.symm := rfl
        rw [hfn, hcomp]
        exact (hΦ_glued_bij _ hz).comp complexTwoToEuc4CLE_A8.symm.bijective
      obtain ⟨W_euc, inv_euc, hW_euc_open, hK_sub_Weuc, hWeuc_sub_U, hF_inj_W, hFW_open,
        hinv_cd, hinv_left, hinv_right⟩ :=
        exists_open_diffeo_of_compact_injOn hU_euc_open hK_euc_comp (preimage_mono hK_tot_sub)
          hF_euc_cd hF_euc_bij (fun x hx y hy hEq => complexTwoToEuc4CLE_A8.symm.injective (hK_tot_inj hx hy hEq))
      let W_fin : Set complexTwoSpace := complexTwoToEuc4CLE_A8 ⁻¹' W_euc
      have hW_fin_open : IsOpen W_fin := hW_euc_open.preimage complexTwoToEuc4CLE_A8.continuous
      have hW_fin_sub : W_fin ⊆ W_glued := fun x hx => by simpa [U_euc] using hWeuc_sub_U hx
      have hK_tot_sub_Wfin : K_tot ⊆ W_fin := fun x hx => hK_sub_Weuc (by simpa [K_euc] using hx)
      let Φ_inv_fin : M → complexTwoSpace := complexTwoToEuc4CLE_A8.symm ∘ inv_euc
      have hΦ_inv_left : ∀ z ∈ W_fin, Φ_inv_fin (Φ_glued z) = z := fun z hz => by
        dsimp only [Φ_inv_fin, Function.comp_apply]
        have h1 : inv_euc (F_euc (complexTwoToEuc4CLE_A8 z)) = complexTwoToEuc4CLE_A8 z := hinv_left _ hz
        simp only [F_euc, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at h1
        rw [h1, ContinuousLinearEquiv.symm_apply_apply]
      let V_fin : Set M := Φ_glued '' W_fin
      have hV_fin_eq : V_fin = F_euc '' W_euc := by
        ext m; constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨complexTwoToEuc4CLE_A8 x, hx, by simp [F_euc]⟩
        · rintro ⟨z, hz, rfl⟩; exact ⟨complexTwoToEuc4CLE_A8.symm z, by simpa [W_fin] using hz, rfl⟩
      have hV_fin_open : IsOpen V_fin := hV_fin_eq ▸ hFW_open
      have hinv_cd_fin : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Φ_inv_fin V_fin := by
        rw [hV_fin_eq]
        exact complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.comp_contMDiffOn hinv_cd
      have hΦ_inv_right : ∀ y ∈ V_fin, Φ_glued (Φ_inv_fin y) = y := by
        rintro _ ⟨z, hz, rfl⟩; rw [hΦ_inv_left z hz]
      have hinv_maps : ∀ y : V_fin, Φ_inv_fin y.1 ∈ W_fin := by
        intro y
        rcases y.2 with ⟨x, hx, hEq⟩
        rw [← hEq, hΦ_inv_left x hx]
        exact hx
      have hf_maps : ∀ z : W_fin, Φ_glued z.1 ∈ V_fin :=
        fun z => mem_image_of_mem _ z.2
      have hinv_cont : Continuous (fun y : V_fin => Φ_inv_fin y.1) :=
        hinv_cd_fin.continuousOn.comp_continuous continuous_subtype_val (fun y : V_fin => y.2)
      have hf_cont : Continuous (fun z : W_fin => Φ_glued z.1) :=
        (hΦ_glued_cd.mono hW_fin_sub).continuousOn.comp_continuous continuous_subtype_val (fun z : W_fin => z.2)
      let chart_fin : V_fin ≃ₜ W_fin :=
        { toFun := fun y => ⟨Φ_inv_fin y.1, hinv_maps y⟩
          invFun := fun z => ⟨Φ_glued z.1, hf_maps z⟩
          left_inv := fun y => Subtype.ext (hΦ_inv_right y.1 y.2)
          right_inv := fun z => Subtype.ext (hΦ_inv_left z.1 z.2)
          continuous_toFun := Continuous.subtype_mk hinv_cont hinv_maps
          continuous_invFun := Continuous.subtype_mk hf_cont hf_maps }
      -- Shrink `(t₀_in', R_in')` so the full incoming product collar lies inside `W_fin ∩ W_body_s`!
      have hAtt_in_Wfin_bs : W_fin ∩ W_body_s ∈ 𝓝ˢ attachingCircle :=
        (hW_fin_open.inter hW_body_s_open).mem_nhdsSet.mpr (fun x hx =>
          have hx_r1 : x ∈ r₁.support :=
            r₁.inlet_subset (by
              rw [← standardFramedCircle_A8_support, ← hAtt_germ_id.framedCircle_image_eq] at hx
              exact hx)
          ⟨hK_tot_sub_Wfin (Or.inl (hbodyT_supp_eq ▸ Or.inl hx_r1)), hK_base_sub_Wbs (Or.inl hx_r1)⟩)
      obtain ⟨δ_f, hδf_pos, _, hAnn_f⟩ :=
        exists_annular_box_of_mem_nhdsSet_ST hAtt_in_Wfin_bs
      let δ_f' : ℝ := min (min δ_f (δ_c / 2)) (1 / 16)
      have hδf'_pos : 0 < δ_f' := lt_min (lt_min hδf_pos (half_pos hδc_pos)) (by norm_num)
      let t₀_fin : ℝ := 1 - δ_f' / 2
      let R_in_fin : ℝ := δ_f' / 2
      have ht₀f_lt : t₀_fin < 1 := by dsimp [t₀_fin]; linarith
      have ht₀f_ge : t₀_in ≤ t₀_fin := by
        dsimp [t₀_in, t₀_fin, δ_f']
        linarith [min_le_left (min δ_f (δ_c / 2)) (1 / 16 : ℝ), min_le_right δ_f (δ_c / 2), hδc_pos]
      have hRinf_pos : 0 < R_in_fin := by dsimp [R_in_fin]; linarith
      have hRinf_le : R_in_fin ≤ R_in := by
        dsimp [R_in_fin, R_in, δ_f']
        linarith [min_le_left δ_f (δ_c / 2), min_le_right δ_f (δ_c / 2), min_le_left (min δ_f (δ_c / 2)) (1 / 16 : ℝ)]
      have hRinf_ltq : R_in_fin < 1 / 4 := lt_of_le_of_lt hRinf_le hRin_ltq
      -- Transport `B_std.D` to `bodyT.Terminal` via `bodyT_transport_ST`:
      obtain ⟨D_out, hDout_dif, hDout_germ, hDout_box_disj, hDout_box_half, hDout_box_pw, hBody_int_box⟩ :=
        bodyT_transport_ST hbodyT_eq B_std.D B_std.δ_o B_std.ε_o
          B_std.D_diffeo B_std.D_germ B_std.D_box_disj_supp B_std.D_box_sub_half
          B_std.D_box_pw_disj B_std.interior_sub_box
      refine ⟨{
        r₁ := r₁
        r₂ := r₂
        sites₁_eq := hSites₁
        siteEquiv₁ := siteEquiv₁
        siteEquiv₁_apply := hsiteEquiv₁_apply
        sites₂_eq := hSites₂
        siteEquiv₂ := siteEquiv₂
        siteEquiv₂_apply := fun _ _ _ => rfl
        E₂_s_im := fun j f => stage2OutImSign_ST (match f with | .first => false | .second => true) (E₁.oriPos j) s_im₁
        E₂_atlas := E₂_jf
        stage1_attaching_germ := hAtt_germ_id
        stage2_boundaryMatches := fun o => by
          have h := hAdm1.entry o; rw [hkid_eq o] at h; exact h
        stage2_disjoint_stage1 := fun o => by
          rw [← hkid_int o]; exact hAdm1.interior_disjoint o
        stage2_pw_disjoint := hInt_pw
        W := W_fin
        V := V_fin
        openW := hW_fin_open
        openV := hV_fin_open
        Φ := Φ_glued
        Φ_inv := Φ_inv_fin
        chart := chart_fin
        Φ_eq_chart_symm := fun _ => rfl
        Φ_inv_eq_chart := fun _ => rfl
        Φ_smooth := hΦ_glued_cd.mono hW_fin_sub
        Φ_inv_smooth := hinv_cd_fin
        Φ_bij := fun z hz => hΦ_glued_bij z (hW_fin_sub hz)
        V_sub_U := (image_mono hW_fin_sub).trans hΦ_glued_U
        support_sub_W := subset_union_left.trans hK_tot_sub_Wfin
        body_image_sub := by
          rintro _ ⟨x, hx, rfl⟩
          rw [hbodyT_supp_eq] at hx
          rcases hx with hx1 | hx2
          · rw [hΦ_glued_eq_body (hK_base_sub_Wbs (Or.inl hx1))]
            have hm : Φ₁ x ∈ E₁.Ψ '' C₁.zeroSection :=
              hΦ₁_img_E₁ ▸ mem_image_of_mem _ (hr₁_supp_eq ▸ hx1)
            exact (E₁_A9.zeroSection_sub_thickening.trans (subset_union_left.trans subset_union_left)) hm
          · obtain ⟨o, ho⟩ := mem_iUnion.mp hx2
            rw [hΦ_glued_eq_o o (hr₂_sub_Wos o ((r₂ o).nostrict ho))]
            have hsub := hΦ₂_img_sub o (mem_image_of_mem _ (((r₂ o).support_of_single_sheet (by simp)) ▸ (r₂ o).nostrict ho))
            rcases hsub with hs2 | htor
            · dsimp only [stage2SurfaceOf_ST] at hs2
              cases hf : o.1.2
              · rw [hf] at hs2
                exact Or.inl (Or.inr (mem_iUnion.mpr ⟨siteEquiv₁.symm o.1.1, hs2⟩))
              · rw [hf] at hs2
                exact Or.inr (mem_iUnion.mpr ⟨siteEquiv₁.symm o.1.1, hs2⟩)
            · refine Or.inl (Or.inl ?_)
              rw [G.stage1.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨siteEquiv₁.symm o.1.1, htor⟩)
        R_col := R_col
        R_col_gt_one := hRcol_gt1
        collar_sub_W := subset_union_right.trans hK_tot_sub_Wfin
        collar_disj_bodyInt := by
          rw [Set.disjoint_left]
          intro p hp_col hp_int
          have hp_box := hBody_int_box hp_int
          have hlt : ‖p.1‖ < 1 := mem_ball_zero_iff.mp hp_box.1
          linarith [hp_col.1]
        collar_image_eq := fun z h1 hR => by
          rw [hΦ_glued_eq_body (hK_base_sub_Wbs (Or.inr ⟨h1, hR, rfl⟩))]
          exact hCol_eq_base z h1 hR
        R_in := R_in_fin
        R_in_pos := hRinf_pos
        R_in_lt_quarter := hRinf_ltq
        t₀_in := t₀_fin
        t₀_in_lt := ht₀f_lt
        incoming_collar_eq := fun u v hlo hhi hv => by
          let z : complexTwoSpace := (oaiEuc2Iso u, R_in_fin • oaiEuc2Iso v)
          have hz1 : ‖z.1‖ = ‖u‖ := LinearIsometryEquiv.norm_map oaiEuc2Iso u
          have hz2 : ‖z.2‖ ≤ R_in_fin := by
            change ‖R_in_fin • oaiEuc2Iso v‖ ≤ R_in_fin
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRinf_pos, LinearIsometryEquiv.norm_map]
            nlinarith
          have hzf : z ∈ W_fin ∩ W_body_s := by
            apply hAnn_f z
            · rw [hz1]; dsimp [t₀_fin] at hlo; linarith [min_le_left δ_f (δ_c / 2), min_le_left (min δ_f (δ_c / 2)) (1 / 16 : ℝ)]
            · rw [hz1]; linarith
            · exact lt_of_le_of_lt hz2 (by dsimp [R_in_fin]; linarith [min_le_left δ_f (δ_c / 2), min_le_left (min δ_f (δ_c / 2)) (1 / 16 : ℝ)])
          have hb := hbox_mem z (by linarith) (by linarith) (hz2.trans hRinf_le)
          refine ⟨hzf.1, hb.2.2.2.1, ?_⟩
          rw [hΦ_glued_eq_body hzf.2]
          have h1' : Φ₁ z = E₁.Ψ (C₁.thickenedBase z) := by
            have := hb.2.2.2.2.1; rwa [hb.2.2.2.1] at this
          rw [h1']
          have hE := E₁_A9.outer_base_eq z.1 (by linarith) hb.2.1 z.2
            (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hb.2.2.1).trans_le (min_le_right _ _)))
          have hbridge : stage1NormBridge_ST s_im₁ θ₁ ‖z.1‖ z.2 = (2 * R_in_fin) • v := by
            rw [stage1NormBridge_ST_eq_outer s_im₁ θ₁ (by linarith), hθ₁ z.2]
            change (2 : ℝ) • oaiEuc2Iso.symm (R_in_fin • oaiEuc2Iso v) = (2 * R_in_fin) • v
            rw [map_smul, oaiEuc2Iso.symm_apply_apply, smul_smul]
          rw [hbridge] at hE
          dsimp only [Bool.false_eq_true, ↓reduceIte, id_eq] at hE
          have hsym_u : oaiEuc2Iso.symm z.1 = u := oaiEuc2Iso.symm_apply_apply u
          rw [hsym_u] at hE
          exact hE
        outletDisk := D_out
        outletDisk_diffeo := hDout_dif
        outletDisk_germ := hDout_germ
        outletDisk_disj_body := fun t =>
          (hDout_box_disj t).mono_left
            (image_mono (show zeroSlice (ball (0 : ℂ) 1) ⊆ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) B_std.ε_o from
              fun p hp => ⟨hp.1, by rw [hp.2]; exact mem_ball_self B_std.ε_o_pos⟩))
        outletDisk_disj_collar := fun t => by
          have hhalf := hDout_box_half t
          rw [Set.disjoint_left]
          rintro p ⟨x, hx, rfl⟩ hcol
          have hx_box : x ∈ ball (0 : ℂ) (1 + B_std.δ_o) ×ˢ ball (0 : ℂ) B_std.ε_o :=
            ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx.1, B_std.δ_o_pos]),
             by rw [hx.2]; exact mem_ball_self B_std.ε_o_pos⟩
          have hp_lt : ‖(D_out t x).1‖ < 1 / 2 := mem_ball_zero_iff.mp (hhalf ⟨x, hx_box, rfl⟩).1
          linarith [hcol.1]
        outletDisk_pw_disjoint := fun t₁ t₂ hne =>
          (hDout_box_pw hne).mono
            (image_mono (show zeroSlice (ball (0 : ℂ) 1) ⊆ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) B_std.ε_o from
              fun p hp => ⟨hp.1, by rw [hp.2]; exact mem_ball_self B_std.ε_o_pos⟩))
            (image_mono (show zeroSlice (ball (0 : ℂ) 1) ⊆ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) B_std.ε_o from
              fun p hp => ⟨hp.1, by rw [hp.2]; exact mem_ball_self B_std.ε_o_pos⟩))
        outlet_germ_atlas := fun j₁ f₁ j₂ f₂ => by
          intro o₁ o₂ t
          change Φ_glued ∘ ((r₂ o₁).outletCircle o₂).chart =ᶠ[𝓝ˢ attachingCircle] _
          have hΦ_eq_nhd : Φ_glued ∘ ((r₂ o₁).outletCircle o₂).chart =ᶠ[𝓝ˢ attachingCircle]
              Φ₂ o₁ ∘ ((r₂ o₁).outletCircle o₂).chart := by
            have hsub_o : ((r₂ o₁).outletCircle o₂).support ⊆ W_o_s o₁ :=
              (((r₂ o₁).tips o₂).trans (r₂ o₁).nostrict).trans (hr₂_sub_Wos o₁)
            rw [Filter.EventuallyEq, Filter.eventually_iff, mem_nhdsSet_iff_forall]
            intro x hx
            have hcont : ContinuousAt ((r₂ o₁).outletCircle o₂).chart x :=
              (((r₂ o₁).outletCircle o₂).diffeoOn.localDiffeoAt x hx).smoothAt.continuousAt
            have h1 : ((r₂ o₁).outletCircle o₂).chart ⁻¹' W_o_s o₁ ∈ 𝓝 x :=
              hcont.preimage_mem_nhds ((hWo_s_open o₁).mem_nhds (hsub_o (mem_image_of_mem _ hx)))
            filter_upwards [h1] with y hy
            exact hΦ_glued_eq_o o₁ hy
          refine hΦ_eq_nhd.trans ?_
          have htr : ∀ (o' : r₁.Outlet) (j' : Fin g₁) (f' : TorusFactor)
              (hj : siteEquiv₁.symm o'.1.1 = j') (hf : o'.1.2 = f')
              (l : Fin (stage2SurfaceOf_ST G j' f').toThickened.genus)
              (o₂' : (r₂ o').Outlet)
              (ho₂_val : o₂'.1.1.1 = oaiHandleSite_scaled_A9
                (stage2SurfaceOf_ST G j' f').toThickened.genus
                (stage2SurfaceOf_ST G j' f').genus_pos (1 / 8) (by norm_num) l)
              (ho₂_f : o₂'.1.2 = f₂),
              Φ₂ o' ∘ ((r₂ o').outletCircle o₂').chart =ᶠ[𝓝ˢ attachingCircle]
                (E₂_jf j' f').Ψ ∘
                  (oaiHandleSites_scaled_A9 (stage2SurfaceOf_ST G j' f').toThickened.genus
                    (stage2SurfaceOf_ST G j' f').genus_pos (1 / 8) (by norm_num) (by norm_num)).outletChart
                    (oaiHandleSite_scaled_A9 (stage2SurfaceOf_ST G j' f').toThickened.genus
                      (stage2SurfaceOf_ST G j' f').genus_pos (1 / 8) (by norm_num) l) f₂ 1 := by
            intro o' j' f' hj hf l o₂' ho₂_val ho₂_f
            subst hj; subst hf
            have hr := hΦ₂_out o' l f₂
            dsimp only at hr
            have hmem_l : oaiHandleSite_scaled_A9
                (stage2SurfaceOf_ST G (siteEquiv₁.symm o'.1.1) o'.1.2).toThickened.genus
                (stage2SurfaceOf_ST G (siteEquiv₁.symm o'.1.1) o'.1.2).genus_pos
                (1 / 8) (by norm_num) l ∈ (r₂ o').surface.sites.sites :=
              (hSites₂_raw o').symm ▸ (⟨l, rfl⟩ : oaiHandleSite_scaled_A9
                (stage2SurfaceOf_ST G (siteEquiv₁.symm o'.1.1) o'.1.2).toThickened.genus
                (stage2SurfaceOf_ST G (siteEquiv₁.symm o'.1.1) o'.1.2).genus_pos
                (1 / 8) (by norm_num) l ∈
                (oaiHandleSites_scaled_A9
                  (stage2SurfaceOf_ST G (siteEquiv₁.symm o'.1.1) o'.1.2).toThickened.genus
                  (stage2SurfaceOf_ST G (siteEquiv₁.symm o'.1.1) o'.1.2).genus_pos
                  (1 / 8) (by norm_num) (by norm_num)).sites)
            have ho₂_eq : (⟨oaiHandleSite_scaled_A9
                (stage2SurfaceOf_ST G (siteEquiv₁.symm o'.1.1) o'.1.2).toThickened.genus
                (stage2SurfaceOf_ST G (siteEquiv₁.symm o'.1.1) o'.1.2).genus_pos
                (1 / 8) (by norm_num) l, hmem_l⟩, f₂) = o₂'.1 :=
              Prod.ext (Subtype.ext ho₂_val.symm) ho₂_f.symm
            rw [TowerStage.outletCircle, ← ho₂_eq]
            exact hr
          exact htr o₁ j₁ f₁ (siteEquiv₁.symm_apply_apply j₁) rfl j₂ o₂ rfl rfl
      }⟩

end BodyStagesRealization

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.stage1NormBridge_ST_zero
#print axioms Poincare4DModern.Core.stage1NormBridge_ST_eq_in
#print axioms Poincare4DModern.Core.stage1NormBridge_ST_eq_outer
#print axioms Poincare4DModern.Core.stage1NormBridge_ST_norm
#print axioms Poincare4DModern.Core.stage1NormBridge_ST_norm_le_one
#print axioms Poincare4DModern.Core.stage1NormBridge_ST_contDiff
#print axioms Poincare4DModern.Core.stage1NormBridge_ST_bijective_fderiv
#print axioms Poincare4DModern.Core.exists_stage1NormBridge_oaiEuc2Iso_ST
#print axioms Poincare4DModern.Core.BodyStagesChart_ST.bodyTower_hasLevels
#print axioms Poincare4DModern.Core.BodyStagesChart_ST.bodyTower_admissible
#print axioms Poincare4DModern.Core.BodyStagesChart_ST.injOn_Φ
#print axioms Poincare4DModern.Core.BodyStagesChart_ST.Φ_mapsTo_V
#print axioms Poincare4DModern.Core.exists_bodyStagesChart_ST
