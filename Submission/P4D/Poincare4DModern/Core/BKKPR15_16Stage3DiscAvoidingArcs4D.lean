import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SpherePatch4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

section RadialShrinkAndDiscAvoidingArcs

lemma monotone_smoothTransition : Monotone Real.smoothTransition := by
  intro a b hab
  by_cases ha : a ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos ha]; exact Real.smoothTransition.nonneg b
  · by_cases hb : 1 ≤ b
    · rw [Real.smoothTransition.one_of_one_le hb]; exact Real.smoothTransition.le_one a
    · push Not at ha hb
      exact strictMonoOn_smoothTransition.monotoneOn ⟨ha.le, by linarith only [hab, hb]⟩ ⟨by linarith only [ha, hab], hb.le⟩ hab

lemma deriv_smoothTransition_nonneg (t : ℝ) : 0 ≤ deriv Real.smoothTransition t :=
  monotone_smoothTransition.deriv_nonneg

/-- Explicit `C^∞` radial diffeomorphism `u ↦ α(‖u‖²) • u` on `Euc 2` shrinking `closedBall 0 1`
onto `closedBall 0 ε` (`0 < ε < 1`) while fixing `{‖u‖ ≥ R_buf}` (`1 < R_buf`) identically! -/
def radialShrink2DScaleR (R_buf ε s : ℝ) : ℝ :=
  ε + (1 - ε) * Real.smoothTransition ((s - 1) / (R_buf ^ 2 - 1))

def radialShrink2DR (R_buf ε : ℝ) (u : Euc 2) : Euc 2 :=
  radialShrink2DScaleR R_buf ε (‖u‖ ^ 2) • u

lemma radialShrink2DR_contDiff (R_buf ε : ℝ) : ContDiff ℝ ∞ (radialShrink2DR R_buf ε) := by
  have hsq : ContDiff ℝ ∞ (fun u : Euc 2 => ‖u‖ ^ 2) := by
    simpa [real_inner_self_eq_norm_sq] using contDiff_id.inner (𝕜 := ℝ) contDiff_id
  have hsc : ContDiff ℝ ∞ (fun s : ℝ => radialShrink2DScaleR R_buf ε s) :=
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const (R_buf ^ 2 - 1))))
  exact (hsc.comp hsq).smul contDiff_id

lemma radialShrink2DR_on_unit {R_buf ε : ℝ} (hR1 : 1 < R_buf) {u : Euc 2} (hu : ‖u‖ ≤ 1) :
    radialShrink2DR R_buf ε u = ε • u := by
  unfold radialShrink2DR radialShrink2DScaleR
  have hsq : ‖u‖ ^ 2 ≤ 1 := by nlinarith only [norm_nonneg u, hu]
  have hden : 0 < R_buf ^ 2 - 1 := by nlinarith only [hR1]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [hsq]) hden.le),
    mul_zero, add_zero]

lemma radialShrink2DR_outside {R_buf ε : ℝ} (hR1 : 1 < R_buf) {u : Euc 2} (hu : R_buf ≤ ‖u‖) :
    radialShrink2DR R_buf ε u = u := by
  unfold radialShrink2DR radialShrink2DScaleR
  have hsq : R_buf ^ 2 ≤ ‖u‖ ^ 2 := by nlinarith only [norm_nonneg u, hu, hR1]
  have hden : 0 < R_buf ^ 2 - 1 := by nlinarith only [hR1]
  rw [Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr (by linarith only [hsq])),
    mul_one, add_sub_cancel, one_smul]

lemma radialShrink2DR_bijective {R_buf ε : ℝ} (hR1 : 1 < R_buf) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Function.Bijective (radialShrink2DR R_buf ε) := by
  have hden : 0 < R_buf ^ 2 - 1 := by nlinarith only [hR1]
  let g : ℝ → ℝ := fun r => r * radialShrink2DScaleR R_buf ε (r ^ 2)
  have hg_cont : Continuous g :=
    continuous_id.mul (continuous_const.add (continuous_const.mul
      (Real.smoothTransition.continuous.comp
        (((continuous_pow 2).sub continuous_const).div_const (R_buf ^ 2 - 1)))))
  have hsc_pos : ∀ s : ℝ, ε ≤ radialShrink2DScaleR R_buf ε s := fun s => by
    unfold radialShrink2DScaleR
    have hnn := Real.smoothTransition.nonneg ((s - 1) / (R_buf ^ 2 - 1))
    nlinarith only [hε1, hnn]
  have hsc_mono : Monotone (radialShrink2DScaleR R_buf ε) := fun a b hab => by
    unfold radialShrink2DScaleR
    have hm := monotone_smoothTransition (div_le_div_of_nonneg_right (sub_le_sub_right hab 1) hden.le)
    exact add_le_add_right (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hε1.le)) ε
  have hg_strict : StrictMonoOn g (Set.Ici (0 : ℝ)) := fun a ha b hb hab => by
    dsimp only [g]
    have ha0 : 0 ≤ a := ha
    have hb0 : 0 ≤ b := hb
    have ha2 : a ^ 2 ≤ b ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hab.le) (add_nonneg ha0 hb0)]
    have hm := hsc_mono ha2
    have hpos := hsc_pos (a ^ 2)
    exact (mul_lt_mul_of_pos_right hab (hε0.trans_le hpos)).trans_le (mul_le_mul_of_nonneg_left hm hb0)
  have hnorm : ∀ u : Euc 2, ‖radialShrink2DR R_buf ε u‖ = g ‖u‖ := fun u => by
    dsimp only [radialShrink2DR, g]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hε0 (hsc_pos _)), mul_comm]
  constructor
  · intro u₁ u₂ hEq
    have hn : g ‖u₁‖ = g ‖u₂‖ := by rw [← hnorm u₁, ← hnorm u₂, hEq]
    have hnr : ‖u₁‖ = ‖u₂‖ := hg_strict.injOn (norm_nonneg u₁) (norm_nonneg u₂) hn
    have hpos : radialShrink2DScaleR R_buf ε (‖u₁‖ ^ 2) ≠ 0 := (lt_of_lt_of_le hε0 (hsc_pos _)).ne'
    dsimp only [radialShrink2DR] at hEq
    rw [hnr] at hEq
    exact smul_right_injective (Euc 2) (by rwa [← hnr]) hEq
  · intro w
    by_cases hw : w = 0
    · exact ⟨0, by rw [hw]; simp [radialShrink2DR]⟩
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hg0 : g 0 = 0 := by simp [g]
      have hg_big : ‖w‖ ≤ g (‖w‖ / ε) := by
        dsimp only [g]
        have hpos := hsc_pos ((‖w‖ / ε) ^ 2)
        have h1 : (‖w‖ / ε) * ε = ‖w‖ := div_mul_cancel₀ ‖w‖ hε0.ne'
        nlinarith only [hwn, hε0, hpos, h1, div_nonneg hwn.le hε0.le]
      obtain ⟨r, ⟨hr0, _⟩, hgr⟩ := intermediate_value_Icc (div_nonneg hwn.le hε0.le) hg_cont.continuousOn
        ⟨by linarith only [hg0, hwn], hg_big⟩
      have hr_pos : 0 < r := by
        rcases eq_or_lt_of_le hr0 with rfl | hpos
        · rw [hg0] at hgr; linarith only [hgr, hwn]
        · exact hpos
      let u : Euc 2 := (r / ‖w‖) • w
      have hu_norm : ‖u‖ = r := by
        dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr_pos hwn), div_mul_cancel₀ _ hwn.ne']
      refine ⟨u, ?_⟩
      dsimp only [radialShrink2DR, u]
      rw [hu_norm, smul_smul]
      have hmul : radialShrink2DScaleR R_buf ε (r ^ 2) * (r / ‖w‖) = 1 := by
        have h1 : radialShrink2DScaleR R_buf ε (r ^ 2) * r = ‖w‖ := by rw [mul_comm]; exact hgr
        rw [mul_div_assoc', h1, div_self hwn.ne']
      rw [hmul, one_smul]

lemma radialShrink2DR_bijective_fderiv {R_buf ε : ℝ} (hR1 : 1 < R_buf) (hε0 : 0 < ε) (hε1 : ε < 1) (u : Euc 2) :
    Function.Bijective (fderiv ℝ (radialShrink2DR R_buf ε) u) := by
  have hden : 0 < R_buf ^ 2 - 1 := by nlinarith only [hR1]
  have hsc_cd : ContDiff ℝ ∞ (radialShrink2DScaleR R_buf ε) :=
    contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const (R_buf ^ 2 - 1))))
  have hsq_hd : HasFDerivAt (fun x : Euc 2 => ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u :=
    by simpa only [two_nsmul, two_smul] using (hasStrictFDerivAt_norm_sq u).hasFDerivAt
  have hsc_hd : HasFDerivAt (fun x : Euc 2 => radialShrink2DScaleR R_buf ε (‖x‖ ^ 2))
      (deriv (radialShrink2DScaleR R_buf ε) (‖u‖ ^ 2) • ((2 : ℝ) • innerSL ℝ u)) u :=
    by
      have h := ((hsc_cd.differentiable (by simp) (‖u‖ ^ 2)).hasDerivAt.hasFDerivAt).comp u hsq_hd
      have hEq : (ContinuousLinearMap.toSpanSingleton ℝ (deriv (radialShrink2DScaleR R_buf ε) (‖u‖ ^ 2))).comp ((2 : ℝ) • innerSL ℝ u) =
          deriv (radialShrink2DScaleR R_buf ε) (‖u‖ ^ 2) • ((2 : ℝ) • innerSL ℝ u) := by
        ext v
        simp [ContinuousLinearMap.comp_apply, mul_comm, mul_left_comm, mul_assoc]
      rw [hEq] at h
      exact h
  have hfd : HasFDerivAt (radialShrink2DR R_buf ε)
      ((deriv (radialShrink2DScaleR R_buf ε) (‖u‖ ^ 2) • ((2 : ℝ) • innerSL ℝ u)).smulRight u +
        radialShrink2DScaleR R_buf ε (‖u‖ ^ 2) • ContinuousLinearMap.id ℝ (Euc 2)) u :=
    by
      have h := hsc_hd.smul (hasFDerivAt_id (𝕜 := ℝ) u)
      rw [add_comm] at h
      exact h
  have hsc_pos : ε ≤ radialShrink2DScaleR R_buf ε (‖u‖ ^ 2) := by
    unfold radialShrink2DScaleR; nlinarith only [hε1, Real.smoothTransition.nonneg ((‖u‖ ^ 2 - 1) / (R_buf ^ 2 - 1))]
  have hsc_deriv_nn : 0 ≤ deriv (radialShrink2DScaleR R_buf ε) (‖u‖ ^ 2) := by
    have hmono : Monotone (radialShrink2DScaleR R_buf ε) := fun a b hab => by
      unfold radialShrink2DScaleR
      exact add_le_add_right (mul_le_mul_of_nonneg_left
        (monotone_smoothTransition (div_le_div_of_nonneg_right (sub_le_sub_right hab 1) hden.le))
        (sub_nonneg.mpr hε1.le)) ε
    exact hmono.deriv_nonneg
  have hinj : Function.Injective (fderiv ℝ (radialShrink2DR R_buf ε) u) := by
    rw [hfd.fderiv]
    intro v₁ v₂ hEq
    have h0 : ((deriv (radialShrink2DScaleR R_buf ε) (‖u‖ ^ 2) • ((2 : ℝ) • innerSL ℝ u)).smulRight u +
        radialShrink2DScaleR R_buf ε (‖u‖ ^ 2) • ContinuousLinearMap.id ℝ (Euc 2)) (v₁ - v₂) = 0 := by
      rw [map_sub, hEq, sub_self]
    let v := v₁ - v₂
    have hip := congrArg (fun w : Euc 2 => ⟪w, v⟫) h0
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, innerSL_apply_apply, ContinuousLinearMap.id_apply,
      inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, inner_zero_left,
      starRingEnd_apply, star_trivial, smul_eq_mul] at hip
    change _ * (2 * ⟪u,v⟫) * ⟪u,v⟫ + _ * ⟪v,v⟫ = 0 at hip
    rw [real_inner_self_eq_norm_sq] at hip
    have hterm_nn : 0 ≤ deriv (radialShrink2DScaleR R_buf ε) (‖u‖ ^ 2) * (2 * ⟪u, v⟫) * ⟪u, v⟫ := by
      have : deriv (radialShrink2DScaleR R_buf ε) (‖u‖ ^ 2) * (2 * ⟪u, v⟫) * ⟪u, v⟫ =
          2 * deriv (radialShrink2DScaleR R_buf ε) (‖u‖ ^ 2) * ⟪u, v⟫ ^ 2 := by ring
      rw [this]; nlinarith only [hsc_deriv_nn, sq_nonneg ⟪u, v⟫]
    have hv_zero : ‖v‖ = 0 := by
      have hv2 : ‖v‖ ^ 2 ≤ 0 := by
        by_contra hpos
        push Not at hpos
        have hpos' : 0 < radialShrink2DScaleR R_buf ε (‖u‖ ^ 2) * ‖v‖ ^ 2 :=
          mul_pos (lt_of_lt_of_le hε0 hsc_pos) hpos
        linarith only [hip,hterm_nn,hpos']
      nlinarith only [hv2, norm_nonneg v]
    exact sub_eq_zero.mp (norm_eq_zero.mp hv_zero)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Package `radialShrink2DR R_buf ε` as a global `C^∞` diffeomorphism `Euc 2 ≃ₜ Euc 2` with `ContDiff ∞` inverse. -/
theorem exists_radialShrink2DR_diffeo {R_buf ε : ℝ} (hR1 : 1 < R_buf) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Φ : Euc 2 ≃ₜ Euc 2,
      (∀ u, Φ u = radialShrink2DR R_buf ε u) ∧
      ContDiff ℝ ∞ Φ ∧
      ContDiff ℝ ∞ Φ.symm ∧
      (∀ u, R_buf ≤ ‖u‖ → Φ u = u ∧ Φ.symm u = u) ∧
      (∀ u, ‖u‖ ≤ 1 → ‖Φ u‖ ≤ ε) := by
  let e : Euc 2 ≃ Euc 2 := Equiv.ofBijective (radialShrink2DR R_buf ε) (radialShrink2DR_bijective hR1 hε0 hε1)
  have he_cd : ContDiff ℝ ∞ e := radialShrink2DR_contDiff R_buf ε
  have hinv_at : ∀ w : Euc 2, ContDiffAt ℝ ∞ e.symm w := fun w => by
    let u := e.symm w
    have hbij := radialShrink2DR_bijective_fderiv hR1 hε0 hε1 u
    let L : Euc 2 ≃L[ℝ] Euc 2 := (LinearEquiv.ofBijective (fderiv ℝ (radialShrink2DR R_buf ε) u).toLinearMap hbij).toContinuousLinearEquiv
    have hfd : HasFDerivAt (radialShrink2DR R_buf ε) (L : Euc 2 →L[ℝ] Euc 2) u := by
      have : (L : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ (radialShrink2DR R_buf ε) u := ContinuousLinearMap.ext fun _ => rfl
      rw [this]; exact (he_cd.differentiable (by simp) u).hasFDerivAt
    let ph := (he_cd.contDiffAt (x := u)).toOpenPartialHomeomorph (radialShrink2DR R_buf ε) hfd (by simp)
    have hph_cd : ContDiffAt ℝ ∞ ph.symm (radialShrink2DR R_buf ε u) :=
      (he_cd.contDiffAt (x := u)).to_localInverse hfd (by simp)
    have huw : radialShrink2DR R_buf ε u = w := e.apply_symm_apply w
    have hsrc : w ∈ ph.target := huw ▸ (he_cd.contDiffAt (x := u)).image_mem_toOpenPartialHomeomorph_target hfd (by simp)
    have hev : e.symm =ᶠ[𝓝 w] ph.symm := by
      filter_upwards [ph.open_target.mem_nhds hsrc] with y hy
      have h1 : radialShrink2DR R_buf ε (ph.symm y) = y := ph.right_inv hy
      exact e.injective ((e.apply_symm_apply y).trans h1.symm)
    exact (huw ▸ hph_cd).congr_of_eventuallyEq hev
  have hinv_cd : ContDiff ℝ ∞ e.symm := contDiff_iff_contDiffAt.mpr hinv_at
  let Φ : Euc 2 ≃ₜ Euc 2 :=
    { toEquiv := e
      continuous_toFun := he_cd.continuous
      continuous_invFun := hinv_cd.continuous }
  refine ⟨Φ, fun _ => rfl, he_cd, hinv_cd, fun u hu => ?_, fun u hu => ?_⟩
  · have h1 : Φ u = u := radialShrink2DR_outside hR1 hu
    exact ⟨h1, (congrArg Φ.symm h1.symm).trans (Φ.symm_apply_apply u)⟩
  · change ‖radialShrink2DR R_buf ε u‖ ≤ ε
    rw [radialShrink2DR_on_unit hR1 hu, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
    nlinarith only [hε0, hu]

def radialShrink2DScale (ε s : ℝ) : ℝ := radialShrink2DScaleR (3 / 2) ε s
def radialShrink2D (ε : ℝ) (u : Euc 2) : Euc 2 := radialShrink2DR (3 / 2) ε u

theorem exists_radialShrink2D_diffeo {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Φ : Euc 2 ≃ₜ Euc 2,
      (∀ u, Φ u = radialShrink2D ε u) ∧
      ContDiff ℝ ∞ Φ ∧
      ContDiff ℝ ∞ Φ.symm ∧
      (∀ u, 3 / 2 ≤ ‖u‖ → Φ u = u ∧ Φ.symm u = u) ∧
      (∀ u, ‖u‖ ≤ 1 → ‖Φ u‖ ≤ ε) :=
  exists_radialShrink2DR_diffeo (by norm_num) hε0 hε1

/-- **Embedded Closed 2-Disc Chart in `Euc 2`** (used to track unmodified original domains on
`OpenD2` and `SphereS2`): `φ` embeds `ball 0 2` smoothly into `OpenD2` (or `Euc 2`), with the
modified region being `φ '' closedBall 0 1` and its buffer `φ '' closedBall 0 (3/2)`. -/
structure EmbeddedDisc2D where
  φ : Euc 2 → Euc 2
  φ_inv : Euc 2 → Euc 2
  openImg : Set (Euc 2)
  isOpen_img : IsOpen openImg
  cd_φ : ContDiffOn ℝ ∞ φ (Metric.ball (0 : Euc 2) 2)
  cd_inv : ContDiffOn ℝ ∞ φ_inv openImg
  maps_to : φ '' Metric.ball (0 : Euc 2) 2 = openImg
  left_inv : ∀ u ∈ Metric.ball (0 : Euc 2) 2, φ_inv (φ u) = u
  right_inv : ∀ y ∈ openImg, φ (φ_inv y) = y

def EmbeddedDisc2D.disc (D : EmbeddedDisc2D) : Set (Euc 2) :=
  D.φ '' Metric.closedBall (0 : Euc 2) 1

def EmbeddedDisc2D.bufferR (D : EmbeddedDisc2D) (R_buf : ℝ) : Set (Euc 2) :=
  D.φ '' Metric.closedBall (0 : Euc 2) R_buf

def EmbeddedDisc2D.buffer (D : EmbeddedDisc2D) : Set (Euc 2) :=
  D.bufferR (3 / 2)

def EmbeddedDisc2D.center (D : EmbeddedDisc2D) : Euc 2 :=
  D.φ 0

/-- Construct an `EmbeddedDisc2D` from a round ball `closedBall c rad` (`0 < rad`). -/
def EmbeddedDisc2D.ofRoundBall (c : Euc 2) {rad : ℝ} (hrad : 0 < rad) : EmbeddedDisc2D where
  φ := fun u => c + rad • u
  φ_inv := fun y => rad⁻¹ • (y - c)
  openImg := Metric.ball c (2 * rad)
  isOpen_img := Metric.isOpen_ball
  cd_φ := (contDiff_const.add (contDiff_id.const_smul rad)).contDiffOn
  cd_inv := ((contDiff_id.sub contDiff_const).const_smul rad⁻¹).contDiffOn
  maps_to := by
    ext y; constructor
    · rintro ⟨u, hu, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hrad]
      rw [mem_ball_zero_iff] at hu; nlinarith only [hrad, hu]
    · intro hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      refine ⟨rad⁻¹ • (y - c), ?_, by dsimp only; rw [smul_smul, mul_inv_cancel₀ hrad.ne', one_smul, add_sub_cancel]⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrad, inv_mul_lt_iff₀ hrad]
      linarith only [hy]
  left_inv := fun u _ => by rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hrad.ne', one_smul]
  right_inv := fun y _ => by rw [smul_smul, mul_inv_cancel₀ hrad.ne', one_smul, add_sub_cancel]

/-- Construct an `EmbeddedDisc2D` from a global `C^∞` diffeomorphism `Ψ : Euc 2 ≃ₜ Euc 2`
precomposed with an affine ellipse `v ↦ c + (a * v 0, b * v 1)`. -/
def EmbeddedDisc2D.ofGlobalDiffeoEllipse (Ψ : Euc 2 ≃ₜ Euc 2) (hΨ_cd : ContDiff ℝ ∞ Ψ)
    (hΨinv_cd : ContDiff ℝ ∞ Ψ.symm) (c : Euc 2) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    EmbeddedDisc2D where
  φ := fun u => Ψ (c + WithLp.toLp 2 ![a * u 0, b * u 1])
  φ_inv := fun y => WithLp.toLp 2 ![((Ψ.symm y - c) 0) / a, ((Ψ.symm y - c) 1) / b]
  openImg := (fun y : Euc 2 => WithLp.toLp 2 ![((Ψ.symm y - c) 0) / a, ((Ψ.symm y - c) 1) / b]) ⁻¹' Metric.ball (0 : Euc 2) 2
  isOpen_img := by
    have hcd : ContDiff ℝ ∞ (fun y : Euc 2 => WithLp.toLp 2 ![((Ψ.symm y - c) 0) / a, ((Ψ.symm y - c) 1) / b]) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
      fin_cases k
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (hΨinv_cd.sub contDiff_const)).div_const a
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (hΨinv_cd.sub contDiff_const)).div_const b
    exact Metric.isOpen_ball.preimage hcd.continuous
  cd_φ := by
    have hlin : ContDiff ℝ ∞ (fun u : Euc 2 => c + WithLp.toLp 2 ![a * u 0, b * u 1]) := by
      refine contDiff_const.add ((EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_))
      fin_cases k
      · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    exact (hΨ_cd.comp hlin).contDiffOn
  cd_inv := by
    have hcd : ContDiff ℝ ∞ (fun y : Euc 2 => WithLp.toLp 2 ![((Ψ.symm y - c) 0) / a, ((Ψ.symm y - c) 1) / b]) := by
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
      fin_cases k
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (hΨinv_cd.sub contDiff_const)).div_const a
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (hΨinv_cd.sub contDiff_const)).div_const b
    exact hcd.contDiffOn
  maps_to := by
    ext y; constructor
    · rintro ⟨u, hu, rfl⟩
      rw [Set.mem_preimage]
      have heq : WithLp.toLp 2 ![((Ψ.symm (Ψ (c + WithLp.toLp 2 ![a * u 0, b * u 1])) - c) 0) / a,
          ((Ψ.symm (Ψ (c + WithLp.toLp 2 ![a * u 0, b * u 1])) - c) 1) / b] = u := by
        rw [Ψ.symm_apply_apply, add_sub_cancel_left]
        ext k; fin_cases k
        · change (a * u 0) / a = u 0; exact mul_div_cancel_left₀ _ ha.ne'
        · change (b * u 1) / b = u 1; exact mul_div_cancel_left₀ _ hb.ne'
      rwa [heq]
    · intro hy
      refine ⟨WithLp.toLp 2 ![((Ψ.symm y - c) 0) / a, ((Ψ.symm y - c) 1) / b], hy, ?_⟩
      have heq : c + WithLp.toLp 2 ![a * (((Ψ.symm y - c) 0) / a), b * (((Ψ.symm y - c) 1) / b)] = Ψ.symm y := by
        ext k; fin_cases k
        · change c 0 + a * (((Ψ.symm y - c) 0) / a) = (Ψ.symm y) 0
          rw [mul_div_cancel₀ _ ha.ne']; simp [PiLp.sub_apply]
        · change c 1 + b * (((Ψ.symm y - c) 1) / b) = (Ψ.symm y) 1
          rw [mul_div_cancel₀ _ hb.ne']; simp [PiLp.sub_apply]
      change Ψ (c + WithLp.toLp 2 ![a * (((Ψ.symm y - c) 0) / a), b * (((Ψ.symm y - c) 1) / b)]) = y
      rw [heq, Ψ.apply_symm_apply]
  left_inv := fun u _ => by
    rw [Ψ.symm_apply_apply, add_sub_cancel_left]
    ext k; fin_cases k
    · change (a * u 0) / a = u 0; exact mul_div_cancel_left₀ _ ha.ne'
    · change (b * u 1) / b = u 1; exact mul_div_cancel_left₀ _ hb.ne'
  right_inv := fun y _ => by
    have heq : c + WithLp.toLp 2 ![a * (((Ψ.symm y - c) 0) / a), b * (((Ψ.symm y - c) 1) / b)] = Ψ.symm y := by
      ext k; fin_cases k
      · change c 0 + a * (((Ψ.symm y - c) 0) / a) = (Ψ.symm y) 0
        rw [mul_div_cancel₀ _ ha.ne']; simp [PiLp.sub_apply]
      · change c 1 + b * (((Ψ.symm y - c) 1) / b) = (Ψ.symm y) 1
        rw [mul_div_cancel₀ _ hb.ne']; simp [PiLp.sub_apply]
    change Ψ (c + WithLp.toLp 2 ![a * (((Ψ.symm y - c) 0) / a), b * (((Ψ.symm y - c) 1) / b)]) = y
    rw [heq, Ψ.apply_symm_apply]

/-- Shrink a single `EmbeddedDisc2D` into `D.φ '' closedBall 0 ε` via a global `C^∞` diffeomorphism
of `Euc 2` supported inside `D.bufferR R_buf` (`1 < R_buf < 2`)! -/
theorem EmbeddedDisc2D.exists_shrink_diffeo_in (D : EmbeddedDisc2D) {R_buf ε : ℝ}
    (hR1 : 1 < R_buf) (hR2 : R_buf < 2) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Ψ : Euc 2 ≃ₜ Euc 2,
      ContDiff ℝ ∞ Ψ ∧
      ContDiff ℝ ∞ Ψ.symm ∧
      (∀ y, y ∉ D.bufferR R_buf → Ψ y = y ∧ Ψ.symm y = y) ∧
      (∀ y ∈ D.disc, Ψ y ∈ D.φ '' Metric.closedBall (0 : Euc 2) ε) := by
  classical
  have hden : 0 < R_buf ^ 2 - 1 := by nlinarith only [hR1]
  obtain ⟨Φ, hΦ_eq, hΦ_cd, hΦinv_cd, hΦ_out, hΦ_in⟩ := exists_radialShrink2DR_diffeo hR1 hε0 hε1
  have hΦ_ball2 : ∀ u ∈ Metric.ball (0 : Euc 2) 2, Φ u ∈ Metric.ball (0 : Euc 2) 2 := fun u hu => by
    rw [mem_ball_zero_iff] at hu ⊢
    by_cases h : R_buf ≤ ‖u‖
    · rw [(hΦ_out u h).1]; exact hu
    · push Not at h
      rw [hΦ_eq]; dsimp only [radialShrink2DR]
      rw [norm_smul, Real.norm_eq_abs]
      have hsc_le : radialShrink2DScaleR R_buf ε (‖u‖ ^ 2) ≤ 1 := by
        unfold radialShrink2DScaleR
        nlinarith only [hε1, Real.smoothTransition.le_one ((‖u‖ ^ 2 - 1) / (R_buf ^ 2 - 1))]
      have hsc_pos : 0 < radialShrink2DScaleR R_buf ε (‖u‖ ^ 2) := by
        unfold radialShrink2DScaleR
        nlinarith only [hε0, hε1, Real.smoothTransition.nonneg ((‖u‖ ^ 2 - 1) / (R_buf ^ 2 - 1))]
      rw [abs_of_pos hsc_pos]; nlinarith only [h, hR2, hsc_le, norm_nonneg u]
  have hΦinv_ball2 : ∀ w ∈ Metric.ball (0 : Euc 2) 2, Φ.symm w ∈ Metric.ball (0 : Euc 2) 2 := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    by_cases h : R_buf ≤ ‖w‖
    · rw [(hΦ_out w h).2]; exact hw
    · push Not at h
      by_contra hge; push Not at hge
      have h1 := (hΦ_out (Φ.symm w) (by linarith only [hge, hR2])).1
      rw [Φ.apply_symm_apply] at h1
      rw [← h1] at hge; linarith only [hge,hw]
  let f : Euc 2 → Euc 2 := fun y => if y ∈ D.openImg then D.φ (Φ (D.φ_inv y)) else y
  let g : Euc 2 → Euc 2 := fun y => if y ∈ D.openImg then D.φ (Φ.symm (D.φ_inv y)) else y
  have hbuf_cpt : IsCompact (D.bufferR R_buf) :=
    (isCompact_closedBall (0 : Euc 2) R_buf).image_of_continuousOn
      (D.cd_φ.continuousOn.mono (Metric.closedBall_subset_ball hR2))
  have hbuf_sub : D.bufferR R_buf ⊆ D.openImg := by
    rw [← D.maps_to]; exact Set.image_mono (Metric.closedBall_subset_ball hR2)
  have hf_out : ∀ y, y ∉ D.bufferR R_buf → f y = y := fun y hy => by
    dsimp only [f]; split_ifs with h
    · have hu_mem : D.φ_inv y ∈ Metric.ball (0 : Euc 2) 2 := by
        rw [← D.maps_to] at h; rcases h with ⟨u, hu, rfl⟩; rw [D.left_inv u hu]; exact hu
      have hu_ge : R_buf ≤ ‖D.φ_inv y‖ := by
        by_contra hlt; push Not at hlt
        exact hy ⟨D.φ_inv y, mem_closedBall_zero_iff.mpr hlt.le, D.right_inv y h⟩
      rw [(hΦ_out _ hu_ge).1, D.right_inv y h]
    · rfl
  have hg_out : ∀ y, y ∉ D.bufferR R_buf → g y = y := fun y hy => by
    dsimp only [g]; split_ifs with h
    · have hu_mem : D.φ_inv y ∈ Metric.ball (0 : Euc 2) 2 := by
        rw [← D.maps_to] at h; rcases h with ⟨u, hu, rfl⟩; rw [D.left_inv u hu]; exact hu
      have hu_ge : R_buf ≤ ‖D.φ_inv y‖ := by
        by_contra hlt; push Not at hlt
        exact hy ⟨D.φ_inv y, mem_closedBall_zero_iff.mpr hlt.le, D.right_inv y h⟩
      rw [(hΦ_out _ hu_ge).2, D.right_inv y h]
    · rfl
  have hgf : ∀ y, g (f y) = y := fun y => by
    by_cases h : y ∈ D.openImg
    · have hu : D.φ_inv y ∈ Metric.ball (0 : Euc 2) 2 := by
        rw [← D.maps_to] at h; rcases h with ⟨u, hu, rfl⟩; rw [D.left_inv u hu]; exact hu
      have hfy_in : f y ∈ D.openImg := by
        dsimp only [f]; rw [if_pos h, ← D.maps_to]; exact ⟨Φ (D.φ_inv y), hΦ_ball2 _ hu, rfl⟩
      have hfy : f y = D.φ (Φ (D.φ_inv y)) := by dsimp only [f]; rw [if_pos h]
      change (if f y ∈ D.openImg then D.φ (Φ.symm (D.φ_inv (f y))) else f y) = y
      rw [if_pos hfy_in,hfy,D.left_inv _ (hΦ_ball2 _ hu),
        Φ.symm_apply_apply, D.right_inv y h]
    · have hnot : y ∉ D.bufferR R_buf := fun hb => h (hbuf_sub hb)
      rw [hf_out y hnot, hg_out y hnot]
  have hfg : ∀ y, f (g y) = y := fun y => by
    by_cases h : y ∈ D.openImg
    · have hu : D.φ_inv y ∈ Metric.ball (0 : Euc 2) 2 := by
        rw [← D.maps_to] at h; rcases h with ⟨u, hu, rfl⟩; rw [D.left_inv u hu]; exact hu
      have hgy_in : g y ∈ D.openImg := by
        dsimp only [g]; rw [if_pos h, ← D.maps_to]; exact ⟨Φ.symm (D.φ_inv y), hΦinv_ball2 _ hu, rfl⟩
      have hgy : g y = D.φ (Φ.symm (D.φ_inv y)) := by dsimp only [g]; rw [if_pos h]
      change (if g y ∈ D.openImg then D.φ (Φ (D.φ_inv (g y))) else g y) = y
      rw [if_pos hgy_in,hgy,D.left_inv _ (hΦinv_ball2 _ hu),
        Φ.apply_symm_apply, D.right_inv y h]
    · have hnot : y ∉ D.bufferR R_buf := fun hb => h (hbuf_sub hb)
      rw [hg_out y hnot, hf_out y hnot]
  have hf_cd : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases h : y ∈ D.openImg
    · have hcd : ContDiffOn ℝ ∞ (fun z => D.φ (Φ (D.φ_inv z))) D.openImg :=
        D.cd_φ.comp (hΦ_cd.comp_contDiffOn D.cd_inv) fun z hz => by
          rw [← D.maps_to] at hz; rcases hz with ⟨u, hu, rfl⟩; rw [D.left_inv u hu]; exact hΦ_ball2 u hu
      exact (hcd.contDiffAt (D.isOpen_img.mem_nhds h)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (D.isOpen_img.mem_nhds h) fun z hz => by dsimp only [f]; exact if_pos hz)
    · have hnot : y ∉ D.bufferR R_buf := fun hb => h (hbuf_sub hb)
      exact contDiffAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hbuf_cpt.isClosed.isOpen_compl.mem_nhds hnot) fun z hz => hf_out z hz)
  have hg_cd : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases h : y ∈ D.openImg
    · have hcd : ContDiffOn ℝ ∞ (fun z => D.φ (Φ.symm (D.φ_inv z))) D.openImg :=
        D.cd_φ.comp (hΦinv_cd.comp_contDiffOn D.cd_inv) fun z hz => by
          rw [← D.maps_to] at hz; rcases hz with ⟨u, hu, rfl⟩; rw [D.left_inv u hu]; exact hΦinv_ball2 u hu
      exact (hcd.contDiffAt (D.isOpen_img.mem_nhds h)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (D.isOpen_img.mem_nhds h) fun z hz => by dsimp only [g]; exact if_pos hz)
    · have hnot : y ∉ D.bufferR R_buf := fun hb => h (hbuf_sub hb)
      exact contDiffAt_id.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hbuf_cpt.isClosed.isOpen_compl.mem_nhds hnot) fun z hz => hg_out z hz)
  refine ⟨⟨⟨f, g, hgf, hfg⟩, hf_cd.continuous, hg_cd.continuous⟩, hf_cd, hg_cd,
    fun y hy => ⟨hf_out y hy, hg_out y hy⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 := Metric.closedBall_subset_ball (by norm_num) hu
  have hmem : D.φ u ∈ D.openImg := by rw [← D.maps_to]; exact ⟨u, hu2, rfl⟩
  change f (D.φ u) ∈ _
  dsimp only [f]; rw [if_pos hmem, D.left_inv u hu2]
  exact ⟨Φ u, mem_closedBall_zero_iff.mpr (hΦ_in u (mem_closedBall_zero_iff.mp hu)), rfl⟩

/-- Shrink a single `EmbeddedDisc2D` into `D.φ '' closedBall 0 ε` with support in `D.buffer`. -/
theorem EmbeddedDisc2D.exists_shrink_diffeo (D : EmbeddedDisc2D) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Ψ : Euc 2 ≃ₜ Euc 2,
      ContDiff ℝ ∞ Ψ ∧
      ContDiff ℝ ∞ Ψ.symm ∧
      (∀ y, y ∉ D.buffer → Ψ y = y ∧ Ψ.symm y = y) ∧
      (∀ y ∈ D.disc, Ψ y ∈ D.φ '' Metric.closedBall (0 : Euc 2) ε) :=
  D.exists_shrink_diffeo_in (by norm_num) (by norm_num) hε0 hε1

set_option maxHeartbeats 2000000 in
/-- **Guiding Arc in `OpenD2` Avoiding Both a Finite Point Set `Z` AND Any Finite Pairwise Disjoint
Family of Smooth Closed 2-Discs `D_0, ..., D_{N-1}` (NO Pre-Disjoint Buffer Hypothesis Needed!)**:
Automatically finds a tight buffer radius `R_buf ∈ (1, 2)` around each compact `(D r).disc`! -/
theorem exists_arc_avoiding_disjoint_closedDiscs_openD2 {N : ℕ}
    (a b : Euc 2) (hab : a ≠ b) (ha : a ∈ OpenD2) (hb : b ∈ OpenD2)
    {Z : Set (Euc 2)} (hZ : Z.Finite) (haZ : a ∉ Z) (hbZ : b ∉ Z)
    (D : Fin N → EmbeddedDisc2D)
    (hD_sub : ∀ r, (D r).disc ⊆ OpenD2)
    (hD_pw : Pairwise fun r₁ r₂ => Disjoint (D r₁).disc (D r₂).disc)
    (hD_ab : ∀ r, a ∉ (D r).disc ∧ b ∉ (D r).disc)
    (hD_Z : ∀ r, Disjoint (D r).disc Z) :
    ∃ (Ψ : Euc 2 ≃ₜ Euc 2) (y_arc δ : ℝ),
      0 < δ ∧
      ContDiff ℝ ∞ Ψ ∧
      ContDiff ℝ ∞ Ψ.symm ∧
      (∀ u, ‖u‖ ≥ 1 → Ψ u = u ∧ Ψ.symm u = u) ∧
      Ψ (WithLp.toLp 2 ![-(1 / 4 : ℝ), y_arc]) = a ∧
      Ψ (WithLp.toLp 2 ![(1 / 4 : ℝ), y_arc]) = b ∧
      (∀ u : Euc 2, |u 0| ≤ 1 / 4 + δ → |u 1 - y_arc| ≤ δ →
        Ψ u ∈ OpenD2 ∧ Ψ u ∉ Z ∧ ∀ r : Fin N, Ψ u ∉ (D r).disc) := by
  classical
  have hD_cpt : ∀ r : Fin N, IsCompact (D r).disc := fun r =>
    (isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
      ((D r).cd_φ.continuousOn.mono (Metric.closedBall_subset_ball (by norm_num)))
  -- Find a single tight buffer radius `R_buf ∈ (1, 2)` whose buffers `(D r).bufferR R_buf` are
  -- pairwise disjoint, inside `OpenD2`, and avoid `a, b, Z`!
  have hRbuf_ex : ∃ R_buf : ℝ, 1 < R_buf ∧ R_buf < 2 ∧
      (∀ r, (D r).bufferR R_buf ⊆ OpenD2) ∧
      (Pairwise fun r₁ r₂ => Disjoint ((D r₁).bufferR R_buf) ((D r₂).bufferR R_buf)) ∧
      (∀ r, a ∉ (D r).bufferR R_buf ∧ b ∉ (D r).bufferR R_buf) ∧
      (∀ r, Disjoint ((D r).bufferR R_buf) Z) := by
    let U_safe : Set (Euc 2) := OpenD2 \ (Z ∪ {a, b})
    have hUsafe_open : IsOpen U_safe :=
      Metric.isOpen_ball.sdiff ((hZ.union ((Set.finite_singleton a).union (Set.finite_singleton b))).isClosed)
    have hD_in_safe : ∀ r : Fin N, (D r).disc ⊆ U_safe := fun r y hy =>
      ⟨hD_sub r hy, fun hbad => hbad.elim (fun hZ' => Set.disjoint_left.mp (hD_Z r) hy hZ')
        (fun hab' => hab'.elim (fun ha' => (hD_ab r).1 (ha' ▸ hy)) (fun hb' => (hD_ab r).2 (hb' ▸ hy)))⟩
    -- Pairwise separation + open margin via `exists_thickening_subset_open`
    have hW_ex : ∀ r : Fin N, ∃ d : ℝ, 0 < d ∧
        Metric.thickening d (D r).disc ⊆ U_safe ∧
        ∀ r' : Fin N, r' ≠ r → Disjoint (Metric.thickening d (D r).disc) (D r').disc := fun r => by
      let O_r : Set (Euc 2) := U_safe ∩ (⋃ r' : {r' : Fin N // r' ≠ r}, (D r'.1).disc)ᶜ
      have hOr_open : IsOpen O_r :=
        hUsafe_open.inter (isClosed_iUnion_of_finite fun r' : {r' : Fin N // r' ≠ r} => (hD_cpt r'.1).isClosed).isOpen_compl
      have hsub : (D r).disc ⊆ O_r := fun y hy => ⟨hD_in_safe r hy, fun hmem => by
        rcases Set.mem_iUnion.mp hmem with ⟨⟨r', hne⟩, hr'⟩
        exact Set.disjoint_left.mp (hD_pw hne) hr' hy⟩
      obtain ⟨d, hd0, hdsub⟩ := (hD_cpt r).exists_thickening_subset_open hOr_open hsub
      refine ⟨d, hd0, hdsub.trans Set.inter_subset_left, fun r' hne => ?_⟩
      rw [Set.disjoint_left]; intro y hy1 hy2
      exact (hdsub hy1).2 (Set.mem_iUnion.mpr ⟨⟨r', hne⟩, hy2⟩)
    choose d_r hdr0 hdr_safe hdr_disj using hW_ex
    by_cases hN0 : N = 0
    · subst hN0
      exact ⟨3 / 2, by norm_num, by norm_num, fun r => Fin.elim0 r, fun r => Fin.elim0 r,
        fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
    · have hfin_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hN0⟩, Finset.mem_univ _⟩
      let d_min : ℝ := (Finset.univ.image d_r).min' (hfin_ne.image _)
      have hdmin_pos : 0 < d_min := by
        rw [Finset.lt_min'_iff]; intro _ hx; rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact hdr0 r
      have hW_pw : Pairwise fun r₁ r₂ : Fin N =>
          Disjoint (Metric.thickening (d_min / 3) (D r₁).disc) (Metric.thickening (d_min / 3) (D r₂).disc) := by
        intro r₁ r₂ hne
        rw [Set.disjoint_left]; intro z hz1 hz2
        rcases Metric.mem_thickening_iff.mp hz1 with ⟨x, hx, hzx⟩
        rcases Metric.mem_thickening_iff.mp hz2 with ⟨y, hy, hzy⟩
        have hle1 : d_min ≤ d_r r₁ := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨r₁, Finset.mem_univ _, rfl⟩)
        have hxy : dist y x < d_r r₁ := (dist_triangle_right y x z).trans_lt (by rw [dist_comm y z,dist_comm x z]; linarith only [hzx, hzy, hle1, hdmin_pos])
        exact Set.disjoint_left.mp (hdr_disj r₁ r₂ hne.symm)
          (Metric.mem_thickening_iff.mpr ⟨x, hx, hxy⟩) hy
      have hη_ex : ∀ r : Fin N, ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
          ∀ u ∈ Metric.closedBall (0 : Euc 2) (1 + η), (D r).φ u ∈ Metric.thickening (d_min / 3) (D r).disc := fun r => by
        have hopen : IsOpen ((D r).φ ⁻¹' Metric.thickening (d_min / 3) (D r).disc ∩ Metric.ball (0 : Euc 2) 2) := by
          have hc := (D r).cd_φ.continuousOn.isOpen_inter_preimage Metric.isOpen_ball
            (Metric.isOpen_thickening (δ := d_min / 3) (E := (D r).disc))
          rwa [Set.inter_comm] at hc
        have hsub : Metric.closedBall (0 : Euc 2) 1 ⊆
            (D r).φ ⁻¹' Metric.thickening (d_min / 3) (D r).disc ∩ Metric.ball (0 : Euc 2) 2 := fun u hu =>
          ⟨Metric.self_subset_thickening (by positivity) _ ⟨u, hu, rfl⟩, Metric.closedBall_subset_ball (by norm_num) hu⟩
        obtain ⟨ρ, hρ0, hρsub⟩ := (isCompact_closedBall (0 : Euc 2) 1).exists_thickening_subset_open hopen hsub
        refine ⟨min (ρ / 2) (1 / 4), lt_min (by positivity) (by norm_num),
          (min_le_right _ _).trans_lt (by norm_num), fun u hu => ?_⟩
        rw [mem_closedBall_zero_iff] at hu
        have hu_th : u ∈ Metric.thickening ρ (Metric.closedBall (0 : Euc 2) 1) := by
          by_cases hle1 : ‖u‖ ≤ 1
          · exact Metric.self_subset_thickening hρ0 _ (mem_closedBall_zero_iff.mpr hle1)
          · push Not at hle1
            let u₀ : Euc 2 := (‖u‖⁻¹) • u
            have hu₀_mem : u₀ ∈ Metric.closedBall (0 : Euc 2) 1 := by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith only [hle1]),
                inv_mul_cancel₀ (by linarith only [hle1])]
            refine Metric.mem_thickening_iff.mpr ⟨u₀, hu₀_mem, ?_⟩
            rw [dist_eq_norm]
            have hdiff : u - u₀ = (1 - ‖u‖⁻¹) • u := by dsimp [u₀]; rw [sub_smul, one_smul]
            rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hle1.le)),
              sub_mul, one_mul, inv_mul_cancel₀ (by linarith only [hle1])]
            have hmin : min (ρ / 2) (1 / 4) ≤ ρ / 2 := min_le_left _ _
            linarith only [hu, hmin, hρ0]
        exact (hρsub hu_th).1
      choose η_r hηr0 hηr1 hηr_maps using hη_ex
      let η_min : ℝ := (Finset.univ.image η_r).min' (hfin_ne.image _)
      have hηmin_pos : 0 < η_min := by
        rw [Finset.lt_min'_iff]; intro _ hx; rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact hηr0 r
      have hηmin_lt : η_min < 1 / 2 := by
        have hmem := Finset.min'_mem (Finset.univ.image η_r) (hfin_ne.image _)
        rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩
        change (Finset.univ.image η_r).min' (hfin_ne.image _) < 1 / 2
        rw [← hr]; exact hηr1 r
      have hbuf_in_W : ∀ r : Fin N, (D r).bufferR (1 + η_min) ⊆ Metric.thickening (d_min / 3) (D r).disc := by
        rintro r _ ⟨u, hu, rfl⟩
        have hle : η_min ≤ η_r r := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
        exact hηr_maps r u (Metric.closedBall_subset_closedBall (by linarith only [hle]) hu)
      have hW_in_safe : ∀ r : Fin N, Metric.thickening (d_min / 3) (D r).disc ⊆ U_safe := fun r => by
        have hle : d_min ≤ d_r r := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)
        exact (Metric.thickening_mono (by linarith only [hle, hdmin_pos]) _).trans (hdr_safe r)
      refine ⟨1 + η_min, by linarith only [hηmin_pos], by linarith only [hηmin_lt],
        fun r => (hbuf_in_W r).trans ((hW_in_safe r).trans Set.diff_subset),
        fun r₁ r₂ hne => (hW_pw hne).mono (hbuf_in_W r₁) (hbuf_in_W r₂),
        fun r => ⟨fun ha' => (hW_in_safe r (hbuf_in_W r ha')).2 (Or.inr (Or.inl rfl)),
                  fun hb' => (hW_in_safe r (hbuf_in_W r hb')).2 (Or.inr (Or.inr rfl))⟩,
        fun r => Set.disjoint_left.mpr fun y hy hZ' => (hW_in_safe r (hbuf_in_W r hy)).2 (Or.inl hZ')⟩
  obtain ⟨R_buf, hR1, hR2, hD_buf_sub, hD_buf_pw, hD_buf_ab, hD_buf_Z⟩ := hRbuf_ex
  let Z_all : Set (Euc 2) := Z ∪ Set.range (fun r : Fin N => (D r).center)
  have hZall_fin : Z_all.Finite := hZ.union (Set.finite_range _)
  have hcenter_in_buf : ∀ r : Fin N, (D r).center ∈ (D r).bufferR R_buf := fun r =>
    ⟨0, Metric.mem_closedBall_self (by linarith only [hR1]), rfl⟩
  have ha_Zall : a ∉ Z_all := fun h => h.elim haZ fun ⟨r, hr⟩ => (hD_buf_ab r).1 (hr ▸ hcenter_in_buf r)
  have hb_Zall : b ∉ Z_all := fun h => h.elim hbZ fun ⟨r, hr⟩ => (hD_buf_ab r).2 (hr ▸ hcenter_in_buf r)
  obtain ⟨Ψ₀, y_arc_f, δ, hδ0, hΨ₀_cd, hΨ₀inv_cd, hΨ₀_out, hΨ₀_a, hΨ₀_b, hΨ₀_strip, _⟩ :=
    exists_pairwiseDisjoint_arcs_in_openD2 (m := 1) (fun _ => a) (fun _ => b) hZall_fin
      (fun _ => ha) (fun _ => hb) (fun _ => ha_Zall) (fun _ => hb_Zall)
      (fun i j _ => Subsingleton.elim i j) (fun i j _ => Subsingleton.elim i j)
      (fun _ _ => hab)
  let y_arc : ℝ := y_arc_f 0
  let R_box : Set (Euc 2) := {u : Euc 2 | |u 0| ≤ 1 / 4 + δ ∧ |u 1 - y_arc| ≤ δ}
  have hR_cpt : IsCompact R_box := by
    have hcl : IsClosed R_box :=
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs continuous_const)
    have hbd : R_box ⊆ Metric.closedBall (0 : Euc 2) (1 / 4 + δ + |y_arc| + δ) := by
      intro u ⟨h0, h1⟩; rw [mem_closedBall_zero_iff]
      have hu1 : |u 1| ≤ |y_arc| + δ :=
        (by simpa only [add_sub_cancel] using abs_add_le y_arc (u 1 - y_arc) : |u 1| ≤ |y_arc| + |u 1 - y_arc|).trans
          (by linarith only [h1])
      have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have h0s : u 0 ^ 2 ≤ (1 / 4 + δ) ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith only [abs_nonneg (u 0), hδ0]) h0
      have h1s : u 1 ^ 2 ≤ (|y_arc| + δ) ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith only [abs_nonneg (u 1), abs_nonneg y_arc, hδ0]) hu1
      nlinarith only [norm_nonneg u, hsq, h0s, h1s, hδ0, abs_nonneg y_arc]
    exact (isCompact_closedBall (0 : Euc 2) _).of_isClosed_subset hcl hbd
  let K_arc : Set (Euc 2) := Ψ₀ '' R_box
  have hKarc_cpt : IsCompact K_arc := hR_cpt.image hΨ₀_cd.continuous
  have hε_ex : ∀ r : Fin N, ∃ ε_r : ℝ, 0 < ε_r ∧ ε_r < 1 ∧
      Disjoint ((D r).φ '' Metric.closedBall (0 : Euc 2) ε_r) K_arc := by
    intro r
    have hnot : (D r).center ∉ K_arc := by
      rintro ⟨u, ⟨hu0, hu1⟩, hEq⟩
      exact (hΨ₀_strip 0 u hu0 hu1).2 (Or.inr ⟨r, hEq.symm⟩)
    have hopen : IsOpen ((D r).φ ⁻¹' K_arcᶜ ∩ Metric.ball (0 : Euc 2) 2) := by
      have hc := (D r).cd_φ.continuousOn.isOpen_inter_preimage Metric.isOpen_ball hKarc_cpt.isClosed.isOpen_compl
      rwa [Set.inter_comm] at hc
    obtain ⟨ρ, hρ0, hρsub⟩ := Metric.isOpen_iff.mp hopen 0 ⟨hnot, Metric.mem_ball_self (by norm_num)⟩
    refine ⟨min (ρ / 2) (1 / 2), lt_min (by positivity) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ hK
    have hv_ball : v ∈ Metric.ball (0 : Euc 2) ρ := by
      rw [mem_ball_zero_iff]; rw [mem_closedBall_zero_iff] at hv
      exact hv.trans_lt ((min_le_left _ _).trans_lt (by linarith only [hρ0]))
    exact (hρsub hv_ball).1 hK
  choose ε_r hεr0 hεr1 hεr_disj using hε_ex
  have hshr_ex : ∀ r : Fin N, ∃ Ψ_r : Euc 2 ≃ₜ Euc 2,
      ContDiff ℝ ∞ Ψ_r ∧ ContDiff ℝ ∞ Ψ_r.symm ∧
      (∀ y, y ∉ (D r).bufferR R_buf → Ψ_r y = y ∧ Ψ_r.symm y = y) ∧
      (∀ y ∈ (D r).disc, Ψ_r y ∈ (D r).φ '' Metric.closedBall (0 : Euc 2) (ε_r r)) :=
    fun r => (D r).exists_shrink_diffeo_in hR1 hR2 (hεr0 r) (hεr1 r)
  choose Ψ_r hΨr_cd hΨrinv_cd hΨr_out hΨr_in using hshr_ex
  let compN : ∀ n : ℕ, n ≤ N → {Φ : Euc 2 ≃ₜ Euc 2 //
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
      (∀ y, (∀ r : Fin N, r.1 < n → y ∉ (D r).bufferR R_buf) → Φ y = y ∧ Φ.symm y = y) ∧
      (∀ r : Fin N, r.1 < n → ∀ y ∈ (D r).bufferR R_buf, Φ y = Ψ_r r y ∧ Φ.symm y = (Ψ_r r).symm y)} := by
    intro n
    induction n with
    | zero =>
      intro _; exact ⟨Homeomorph.refl _, contDiff_id, contDiff_id, fun _ _ => ⟨rfl, rfl⟩, fun r hr => absurd hr (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hkN
      obtain ⟨Φk, hΦk_cd, hΦkinv_cd, hΦk_out, hΦk_in⟩ := ih (Nat.le_of_succ_le hkN)
      let r₀ : Fin N := ⟨k, hkN⟩
      let Φ' : Euc 2 ≃ₜ Euc 2 := Φk.trans (Ψ_r r₀)
      refine ⟨Φ', (hΨr_cd r₀).comp hΦk_cd, hΦkinv_cd.comp (hΨrinv_cd r₀), ?_, ?_⟩
      · intro y hy
        have hyk := hΦk_out y fun r hr => hy r (Nat.lt_succ_of_lt hr)
        have hyr₀ := hΨr_out r₀ y (hy r₀ (Nat.lt_succ_self k))
        exact ⟨by dsimp [Φ']; rw [hyk.1, hyr₀.1], by dsimp [Φ']; rw [hyr₀.2, hyk.2]⟩
      · intro r hr y hy
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
        · have hne : r ≠ r₀ := fun h => by subst h; exact Nat.lt_irrefl _ hlt
          have hy_not_r₀ : y ∉ (D r₀).bufferR R_buf := Set.disjoint_left.mp (hD_buf_pw hne) hy
          have hΨry_in_buf : Ψ_r r y ∈ (D r).bufferR R_buf := by
            by_contra hnot
            have hfix := (hΨr_out r (Ψ_r r y) hnot).2
            rw [(Ψ_r r).symm_apply_apply] at hfix
            exact hnot (hfix ▸ hy)
          have hΨry_not_r₀ : Ψ_r r y ∉ (D r₀).bufferR R_buf := Set.disjoint_left.mp (hD_buf_pw hne) hΨry_in_buf
          have hfk := hΦk_in r hlt y hy
          exact ⟨by dsimp [Φ']; rw [hfk.1, (hΨr_out r₀ _ hΨry_not_r₀).1],
                 by dsimp [Φ']; rw [(hΨr_out r₀ y hy_not_r₀).2, hfk.2]⟩
        · have hr_eq : r = r₀ := Fin.ext heq; subst r
          have hy_not_prev : ∀ r' : Fin N, r'.1 < k → y ∉ (D r').bufferR R_buf := fun r' hr' =>
            Set.disjoint_left.mp (hD_buf_pw (fun h => by subst h; exact Nat.lt_irrefl _ hr')) hy
          have hΨinv_in_buf : (Ψ_r r₀).symm y ∈ (D r₀).bufferR R_buf := by
            by_contra hnot
            have hfix := (hΨr_out r₀ ((Ψ_r r₀).symm y) hnot).1
            rw [(Ψ_r r₀).apply_symm_apply] at hfix
            exact hnot (hfix ▸ hy)
          have hΨinv_not_prev : ∀ r' : Fin N, r'.1 < k → (Ψ_r r₀).symm y ∉ (D r').bufferR R_buf := fun r' hr' =>
            Set.disjoint_left.mp (hD_buf_pw (fun h => by subst h; exact Nat.lt_irrefl _ hr')) hΨinv_in_buf
          exact ⟨by dsimp [Φ']; rw [(hΦk_out y hy_not_prev).1],
                 by dsimp [Φ']; exact (hΦk_out _ hΨinv_not_prev).2⟩
  obtain ⟨Φ_tot, hΦtot_cd, hΦtotinv_cd, hΦtot_out, hΦtot_in⟩ := compN N le_rfl
  let Ψ : Euc 2 ≃ₜ Euc 2 := Ψ₀.trans Φ_tot.symm
  refine ⟨Ψ, y_arc, δ, hδ0, hΦtotinv_cd.comp hΨ₀_cd, hΨ₀inv_cd.comp hΦtot_cd, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have hnot : ∀ r : Fin N, r.1 < N → u ∉ (D r).bufferR R_buf := fun r _ hmem => by
      have := mem_ball_zero_iff.mp (hD_buf_sub r hmem); linarith only [this, hu]
    have h1 := hΨ₀_out u hu
    have h2 := hΦtot_out u hnot
    exact ⟨by dsimp [Ψ]; rw [h1.1, h2.2], by dsimp [Ψ]; rw [h2.1, h1.2]⟩
  · dsimp [Ψ]; rw [hΨ₀_a 0, (hΦtot_out a fun r _ => (hD_buf_ab r).1).2]
  · dsimp [Ψ]; rw [hΨ₀_b 0, (hΦtot_out b fun r _ => (hD_buf_ab r).2).2]
  · intro u hu0 hu1
    have h0 := hΨ₀_strip 0 u hu0 hu1
    refine ⟨?_, ?_, ?_⟩
    · by_cases hbuf : ∃ r : Fin N, Ψ₀ u ∈ (D r).bufferR R_buf
      · rcases hbuf with ⟨r, hr⟩
        have hin : Φ_tot.symm (Ψ₀ u) ∈ (D r).bufferR R_buf := by
          rw [(hΦtot_in r r.2 (Ψ₀ u) hr).2]
          by_contra hnot
          have h1 := (hΨr_out r ((Ψ_r r).symm (Ψ₀ u)) hnot).1
          rw [(Ψ_r r).apply_symm_apply] at h1; exact hnot (h1 ▸ hr)
        exact hD_buf_sub r hin
      · push Not at hbuf
        dsimp [Ψ]; rw [(hΦtot_out (Ψ₀ u) fun r _ => hbuf r).2]; exact h0.1
    · intro hZmem
      have hnot : ∀ r : Fin N, r.1 < N → Ψ u ∉ (D r).bufferR R_buf := fun r _ hmem =>
        Set.disjoint_left.mp (hD_buf_Z r) hmem hZmem
      have hEq : Ψ₀ u = Ψ u := by
        have h1 := (hΦtot_out (Ψ u) hnot).1
        dsimp [Ψ] at h1; rw [Φ_tot.apply_symm_apply] at h1; exact h1
      exact h0.2 (Or.inl (hEq ▸ hZmem))
    · intro r hmem
      have hbuf : Ψ u ∈ (D r).bufferR R_buf := by
        rcases hmem with ⟨v, hv, heq⟩
        exact ⟨v, Metric.closedBall_subset_closedBall hR1.le hv, heq⟩
      have hval := (hΦtot_in r r.2 (Ψ u) hbuf).1
      have hψ : Φ_tot (Ψ u) = Ψ₀ u := Φ_tot.apply_symm_apply _
      rw [hψ] at hval
      have hshr := hΨr_in r (Ψ u) hmem
      rw [← hval] at hshr
      exact Set.disjoint_left.mp (hεr_disj r) hshr ⟨u, ⟨hu0, hu1⟩, rfl⟩

/-- **Guiding Arc in `OpenD2` Avoiding Both a Finite Point Set `Z` AND Any Finite Pairwise Disjoint
Family of Smooth Closed 2-Discs `D_0, ..., D_{N-1}`** (with buffers inside `OpenD2` avoiding `a, b`). -/
theorem exists_arc_avoiding_disjoint_2discs_openD2 {N : ℕ}
    (a b : Euc 2) (hab : a ≠ b) (ha : a ∈ OpenD2) (hb : b ∈ OpenD2)
    {Z : Set (Euc 2)} (hZ : Z.Finite) (haZ : a ∉ Z) (hbZ : b ∉ Z)
    (D : Fin N → EmbeddedDisc2D)
    (hD_buf_sub : ∀ r, (D r).buffer ⊆ OpenD2)
    (hD_buf_pw : Pairwise fun r₁ r₂ => Disjoint (D r₁).buffer (D r₂).buffer)
    (hD_buf_ab : ∀ r, a ∉ (D r).buffer ∧ b ∉ (D r).buffer)
    (hD_buf_Z : ∀ r, Disjoint (D r).buffer Z) :
    ∃ (Ψ : Euc 2 ≃ₜ Euc 2) (y_arc δ : ℝ),
      0 < δ ∧
      ContDiff ℝ ∞ Ψ ∧
      ContDiff ℝ ∞ Ψ.symm ∧
      (∀ u, ‖u‖ ≥ 1 → Ψ u = u ∧ Ψ.symm u = u) ∧
      Ψ (WithLp.toLp 2 ![-(1 / 4 : ℝ), y_arc]) = a ∧
      Ψ (WithLp.toLp 2 ![(1 / 4 : ℝ), y_arc]) = b ∧
      (∀ u : Euc 2, |u 0| ≤ 1 / 4 + δ → |u 1 - y_arc| ≤ δ →
        Ψ u ∈ OpenD2 ∧ Ψ u ∉ Z ∧ ∀ r : Fin N, Ψ u ∉ (D r).disc) := by
  have hsub : ∀ r, (D r).disc ⊆ (D r).buffer := fun r =>
    Set.image_mono (Metric.closedBall_subset_closedBall (by norm_num))
  exact exists_arc_avoiding_disjoint_closedDiscs_openD2 a b hab ha hb hZ haZ hbZ D
    (fun r => (hsub r).trans (hD_buf_sub r))
    (fun r₁ r₂ hne => (hD_buf_pw hne).mono (hsub r₁) (hsub r₂))
    (fun r => ⟨fun h => (hD_buf_ab r).1 (hsub r h), fun h => (hD_buf_ab r).2 (hsub r h)⟩)
    (fun r => (hD_buf_Z r).mono_left (hsub r))

/-- **Guiding Arc on `SphereS2` Avoiding Both a Finite Point Set `Z` AND Any Finite Pairwise Disjoint
Family of Smooth Closed 2-Discs inside a Stereographic Chart (NO Pre-Disjoint Buffer Needed!)** -/
theorem exists_arc_avoiding_disjoint_closedDiscs_sphereS2 {N : ℕ}
    (a b : SphereS2) (hab : a ≠ b)
    {Z : Set SphereS2} (hZ : Z.Finite) (haZ : a ∉ Z) (hbZ : b ∉ Z)
    (p_north : SphereS2) (R : ℝ) (hR : 0 < R)
    (ha_ne : a.1 ≠ -p_north.1) (hb_ne : b.1 ≠ -p_north.1)
    (ha_lt : ‖sphereUPlus ⟨sphereReflectTo p_north a.1, sphereReflectTo_mem_sphere p_north a.2⟩‖ < R)
    (hb_lt : ‖sphereUPlus ⟨sphereReflectTo p_north b.1, sphereReflectTo_mem_sphere p_north b.2⟩‖ < R)
    (D : Fin N → EmbeddedDisc2D)
    (hD_sub : ∀ r, (D r).disc ⊆ OpenD2)
    (hD_pw : Pairwise fun r₁ r₂ => Disjoint (D r₁).disc (D r₂).disc)
    (hD_ab : ∀ r,
      R⁻¹ • sphereUPlus ⟨sphereReflectTo p_north a.1, sphereReflectTo_mem_sphere p_north a.2⟩ ∉ (D r).disc ∧
      R⁻¹ • sphereUPlus ⟨sphereReflectTo p_north b.1, sphereReflectTo_mem_sphere p_north b.2⟩ ∉ (D r).disc)
    (hD_Z : ∀ r, ∀ z ∈ Z, z.1 ≠ -p_north.1 →
      R⁻¹ • sphereUPlus ⟨sphereReflectTo p_north z.1, sphereReflectTo_mem_sphere p_north z.2⟩ ∉ (D r).disc) :
    ∃ (Ψ : Euc 2 ≃ₜ Euc 2) (y_arc δ : ℝ),
      0 < δ ∧
      ContDiff ℝ ∞ Ψ ∧
      ContDiff ℝ ∞ Ψ.symm ∧
      (∀ u, ‖u‖ ≥ 1 → Ψ u = u ∧ Ψ.symm u = u) ∧
      sphereReflectTo p_north (sphereS2HemispherePlus (R • Ψ (WithLp.toLp 2 ![-(1 / 4 : ℝ), y_arc]))) = a.1 ∧
      sphereReflectTo p_north (sphereS2HemispherePlus (R • Ψ (WithLp.toLp 2 ![(1 / 4 : ℝ), y_arc]))) = b.1 ∧
      (∀ u : Euc 2, |u 0| ≤ 1 / 4 + δ → |u 1 - y_arc| ≤ δ →
        (⟨sphereReflectTo p_north (sphereS2HemispherePlus (R • Ψ u)),
          sphereReflectTo_mem_sphere p_north (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) ∉ Z ∧
        ∀ r : Fin N, Ψ u ∉ (D r).disc) := by
  classical
  let toU : SphereS2 → Euc 2 := fun y =>
    R⁻¹ • sphereUPlus ⟨sphereReflectTo p_north y.1, sphereReflectTo_mem_sphere p_north y.2⟩
  have htoU_inv : ∀ y : SphereS2, y.1 ≠ -p_north.1 →
      sphereReflectTo p_north (sphereS2HemispherePlus (R • toU y)) = y.1 := fun y hy => by
    dsimp only [toU]
    rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    have hgt := sphereReflectTo_coord2_gt_neg_one hy
    rw [sphereS2HemispherePlus_uPlus hgt, sphereReflectTo_involutive]
  let a2 : Euc 2 := toU a
  let b2 : Euc 2 := toU b
  have hab2 : a2 ≠ b2 := by
    intro h
    apply hab
    apply Subtype.ext
    change toU a = toU b at h
    calc
      a.1 = sphereReflectTo p_north (sphereS2HemispherePlus (R • toU a)) := (htoU_inv a ha_ne).symm
      _ = sphereReflectTo p_north (sphereS2HemispherePlus (R • toU b)) := by rw [h]
      _ = b.1 := htoU_inv b hb_ne
  have ha2_open : a2 ∈ OpenD2 := by
    rw [mem_ball_zero_iff]; dsimp only [a2, toU]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_lt_iff₀ hR, mul_one]; exact ha_lt
  have hb2_open : b2 ∈ OpenD2 := by
    rw [mem_ball_zero_iff]; dsimp only [b2, toU]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_lt_iff₀ hR, mul_one]; exact hb_lt
  let Z2 : Set (Euc 2) := toU '' {z ∈ Z | z.1 ≠ -p_north.1}
  have hZ2_fin : Z2.Finite := (hZ.subset fun _ h => (by exact h.1)).image toU
  have ha2_Z2 : a2 ∉ Z2 := by
    rintro ⟨z, ⟨hzZ, hzne⟩, hEq⟩
    exact haZ ((Subtype.ext ((htoU_inv z hzne).symm.trans (by rw [hEq]; exact htoU_inv a ha_ne))) ▸ hzZ)
  have hb2_Z2 : b2 ∉ Z2 := by
    rintro ⟨z, ⟨hzZ, hzne⟩, hEq⟩
    exact hbZ ((Subtype.ext ((htoU_inv z hzne).symm.trans (by rw [hEq]; exact htoU_inv b hb_ne))) ▸ hzZ)
  have hD_Z2 : ∀ r : Fin N, Disjoint (D r).disc Z2 := fun r => by
    rw [Set.disjoint_right]; rintro _ ⟨z, ⟨hzZ, hzne⟩, rfl⟩; exact hD_Z r z hzZ hzne
  obtain ⟨Ψ, y_arc, δ, hδ0, hΨ_cd, hΨinv_cd, hΨ_out, hΨ_a, hΨ_b, hΨ_strip⟩ :=
    exists_arc_avoiding_disjoint_closedDiscs_openD2 a2 b2 hab2 ha2_open hb2_open hZ2_fin ha2_Z2 hb2_Z2
      D hD_sub hD_pw hD_ab hD_Z2
  refine ⟨Ψ, y_arc, δ, hδ0, hΨ_cd, hΨinv_cd, hΨ_out,
    by rw [hΨ_a]; exact htoU_inv a ha_ne,
    by rw [hΨ_b]; exact htoU_inv b hb_ne, fun u hu0 hu1 => ?_⟩
  have hs := hΨ_strip u hu0 hu1
  refine ⟨?_, hs.2.2⟩
  intro hZmem
  let y : SphereS2 := ⟨sphereReflectTo p_north (sphereS2HemispherePlus (R • Ψ u)),
    sphereReflectTo_mem_sphere p_north (sphereS2HemispherePlus_mem_sphere _)⟩
  have hy_ne : y.1 ≠ -p_north.1 := fun h => by
    have h1 := congrArg (sphereReflectTo p_north) h
    dsimp only [y] at h1
    rw [sphereReflectTo_involutive, sphereReflectTo_neg_self] at h1
    have hc := congrArg (fun v : Euc 3 => v 2) h1
    have hgt := hemispherePlus_coord2_gt_neg_one (R • Ψ u)
    have hneg : (WithLp.toLp 2 ![(0 : ℝ), 0, -1] : Euc 3) 2 = -1 := rfl
    linarith only [hc, hgt, hneg]
  have htoU_y : toU y = Ψ u := by
    dsimp only [toU, y]
    have h1 : (⟨sphereReflectTo p_north (sphereReflectTo p_north (sphereS2HemispherePlus (R • Ψ u))),
        sphereReflectTo_mem_sphere p_north (sphereReflectTo_mem_sphere p_north (sphereS2HemispherePlus_mem_sphere _))⟩ : SphereS2) =
        ⟨sphereS2HemispherePlus (R • Ψ u), sphereS2HemispherePlus_mem_sphere _⟩ :=
      Subtype.ext (sphereReflectTo_involutive _ _)
    rw [h1, sphereUPlus_sphereS2HemispherePlus, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  exact hs.2.1 ⟨y, ⟨hZmem, hy_ne⟩, htoU_y⟩

/-- **Guiding Arc on `SphereS2` Avoiding Both a Finite Point Set `Z` AND Any Finite Pairwise Disjoint
Family of Smooth Closed 2-Discs inside a Stereographic Chart**! -/
theorem exists_arc_avoiding_disjoint_2discs_sphereS2 {N : ℕ}
    (a b : SphereS2) (hab : a ≠ b)
    {Z : Set SphereS2} (hZ : Z.Finite) (haZ : a ∉ Z) (hbZ : b ∉ Z)
    (p_north : SphereS2) (R : ℝ) (hR : 0 < R)
    (ha_ne : a.1 ≠ -p_north.1) (hb_ne : b.1 ≠ -p_north.1)
    (ha_lt : ‖sphereUPlus ⟨sphereReflectTo p_north a.1, sphereReflectTo_mem_sphere p_north a.2⟩‖ < R)
    (hb_lt : ‖sphereUPlus ⟨sphereReflectTo p_north b.1, sphereReflectTo_mem_sphere p_north b.2⟩‖ < R)
    (D : Fin N → EmbeddedDisc2D)
    (hD_buf_sub : ∀ r, (D r).buffer ⊆ OpenD2)
    (hD_buf_pw : Pairwise fun r₁ r₂ => Disjoint (D r₁).buffer (D r₂).buffer)
    (hD_buf_ab : ∀ r,
      R⁻¹ • sphereUPlus ⟨sphereReflectTo p_north a.1, sphereReflectTo_mem_sphere p_north a.2⟩ ∉ (D r).buffer ∧
      R⁻¹ • sphereUPlus ⟨sphereReflectTo p_north b.1, sphereReflectTo_mem_sphere p_north b.2⟩ ∉ (D r).buffer)
    (hD_buf_Z : ∀ r, ∀ z ∈ Z, z.1 ≠ -p_north.1 →
      R⁻¹ • sphereUPlus ⟨sphereReflectTo p_north z.1, sphereReflectTo_mem_sphere p_north z.2⟩ ∉ (D r).buffer) :
    ∃ (Ψ : Euc 2 ≃ₜ Euc 2) (y_arc δ : ℝ),
      0 < δ ∧
      ContDiff ℝ ∞ Ψ ∧
      ContDiff ℝ ∞ Ψ.symm ∧
      (∀ u, ‖u‖ ≥ 1 → Ψ u = u ∧ Ψ.symm u = u) ∧
      sphereReflectTo p_north (sphereS2HemispherePlus (R • Ψ (WithLp.toLp 2 ![-(1 / 4 : ℝ), y_arc]))) = a.1 ∧
      sphereReflectTo p_north (sphereS2HemispherePlus (R • Ψ (WithLp.toLp 2 ![(1 / 4 : ℝ), y_arc]))) = b.1 ∧
      (∀ u : Euc 2, |u 0| ≤ 1 / 4 + δ → |u 1 - y_arc| ≤ δ →
        (⟨sphereReflectTo p_north (sphereS2HemispherePlus (R • Ψ u)),
          sphereReflectTo_mem_sphere p_north (sphereS2HemispherePlus_mem_sphere _)⟩ : SphereS2) ∉ Z ∧
        ∀ r : Fin N, Ψ u ∉ (D r).disc) := by
  have hsub : ∀ r, (D r).disc ⊆ (D r).buffer := fun r =>
    Set.image_mono (Metric.closedBall_subset_closedBall (by norm_num))
  exact exists_arc_avoiding_disjoint_closedDiscs_sphereS2 a b hab hZ haZ hbZ p_north R hR
    ha_ne hb_ne ha_lt hb_lt D
    (fun r => (hsub r).trans (hD_buf_sub r))
    (fun r₁ r₂ hne => (hD_buf_pw hne).mono (hsub r₁) (hsub r₂))
    (fun r => ⟨fun h => (hD_buf_ab r).1 (hsub r h), fun h => (hD_buf_ab r).2 (hsub r h)⟩)
    (fun r z hz hzne h => hD_buf_Z r z hz hzne (hsub r h))

#print axioms exists_arc_avoiding_disjoint_2discs_openD2
#print axioms exists_arc_avoiding_disjoint_2discs_sphereS2

end RadialShrinkAndDiscAvoidingArcs

end Poincare4DModern.Core
