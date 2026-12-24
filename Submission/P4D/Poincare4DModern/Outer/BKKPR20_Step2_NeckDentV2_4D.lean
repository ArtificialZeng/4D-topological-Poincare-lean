import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_FramedNeckSlidePart2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Corrected combined dent-and-expand geometry. The dent support extends past
the expansion-only radius 99/64, so the combined support uses 7/4. Transition
skirt points have positive third radial coordinate; noncap upper points outside
the dent box are fixed and strictly outside the target radius 3/2. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold InnerProductSpace

private lemma euc3_norm_sq_coords_v2 (v : Euc 3) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma euc2_norm_sq_coords_v2 (v : Euc 2) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Along a ray from the center of the dent, the points still inside a radial
sphere of radius larger than the center's norm are exactly the ray prefix
ending at `beltRayRadius`. -/
lemma beltRayRadius_iff_radialNormSq_v2
    {R : ℝ} (hR : 47 / 32 < R) {ω : Euc 3} (hω : ‖ω‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) :
    ‖(WithLp.toLp 2 ![0, 0, 47 / 32] : Euc 3) + r • ω‖ ^ 2 ≤ R ^ 2 ↔
      r ≤ beltRayRadius R (ω 2) := by
  let pc : Euc 3 := WithLp.toLp 2 ![0, 0, 47 / 32]
  let b := beltRayRadius R (ω 2)
  change ‖pc + r • ω‖ ^ 2 ≤ R ^ 2 ↔ r ≤ b
  have hωsq : ω 0 ^ 2 + ω 1 ^ 2 + ω 2 ^ 2 = 1 := by
    have h := euc3_norm_sq_coords_v2 ω
    rw [hω, one_pow] at h
    exact h.symm
  have hnorm : ∀ t : ℝ, ‖pc + t • ω‖ ^ 2 =
      (47 / 32 : ℝ) ^ 2 + 2 * (47 / 32) * ω 2 * t + t ^ 2 := fun t => by
    rw [euc3_norm_sq_coords_v2]
    simp only [pc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, zero_add]
    linear_combination t ^ 2 * hωsq
  have hb_norm : ‖pc + b • ω‖ = R := beltRayRadius_sq_eq hR ω hω
  have hb_sq : (47 / 32 : ℝ) ^ 2 + 2 * (47 / 32) * ω 2 * b + b ^ 2 = R ^ 2 := by
    rw [← hnorm b, hb_norm]
  have hR_sq : (47 / 32 : ℝ) ^ 2 < R ^ 2 := by nlinarith
  have hsqrt : -(47 / 32 : ℝ) * ω 2 <
      Real.sqrt (((47 / 32 : ℝ) * ω 2) ^ 2 + (R ^ 2 - (47 / 32 : ℝ) ^ 2)) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hbpos : 0 < b + 2 * (47 / 32 : ℝ) * ω 2 := by
    dsimp only [b, beltRayRadius]
    linarith
  have hfactor : 0 < r + b + 2 * (47 / 32 : ℝ) * ω 2 := by linarith
  rw [hnorm r]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have hp := mul_pos (sub_pos.mpr hn) hfactor
    nlinarith [hb_sq]
  · intro h
    have hp := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hfactor.le
    nlinarith [hb_sq]

set_option maxHeartbeats 1800000 in
/-- Corrected simultaneous cap/skirt geometry for one and the same combined
isotopy. The skirt includes both points expanded by the radial isotopy and
points already outside its compact support. Noncap upper points are fixed
exactly, so cannot meet the target belt at radial norm 3/2. -/
theorem dent_beltExpand_exact_geometry_4d_v2 :
    ∃ Φ : SmoothAmbientIsotopy4D beltEucDom,
      (∀ t (x : Euc4), ((7 / 4 : ℝ) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∨ Real.pi / 4 < |x 3|) →
        Φ.toAmbient.homeo t x = x) ∧
      (∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256),
        Φ.toAmbient.homeo 1 (WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0]) =
          WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0, (3 / 2 : ℝ) * capRayMap u 1,
            (3 / 2 : ℝ) * capRayMap u 2, 0]) ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) (1 / 16), (3 / 256 : ℝ) ≤ ‖u‖ →
        let y := Φ.toAmbient.homeo 1 (WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0])
        (3 / 2 : ℝ) ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ∧
        y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ≤ (7 / 4 : ℝ) ^ 2 ∧
        y 3 = 0 ∧ 0 < y 2) ∧
      (∀ x : Euc4, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (7 / 4 : ℝ) ^ 2 → |x 3| ≤ 1 / 4 →
        (13 / 8 : ℝ) ≤ x 2 → ((1 / 16 : ℝ) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 ∨ 105 / 64 < x 2) →
        let y := Φ.toAmbient.homeo 1 x
        (3 / 2 : ℝ) ^ 2 < y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ∧
        y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ≤ (7 / 4 : ℝ) ^ 2 ∧
        y 3 = x 3 ∧ 0 < y 2 ∧ y = x) := by
  have hU_dent : {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 3 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 ∧
      23 / 16 ≤ x 2 ∧ x 2 ≤ 105 / 64} ⊆ beltEucDom := fun x ⟨htr, hlo, hhi⟩ => by
    have h01 : x 0 ^ 2 + x 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 3)]
    have h3s : x 3 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h3a : |x 3| ≤ 1 / 16 := by rw [← sq_abs] at h3s; nlinarith [abs_nonneg (x 3)]
    have h2s : x 2 ^ 2 ≤ (105 / 64 : ℝ) ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ (105 / 64 : ℝ) + x 2 by linarith)]
    exact ⟨by nlinarith, by linarith [Real.two_le_pi]⟩
  have hU_exp : {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2 ∧ |x 3| ≤ Real.pi / 4} ⊆ beltEucDom :=
    fun x ⟨h1, h2⟩ => ⟨by nlinarith, by linarith [Real.pi_pos]⟩
  obtain ⟨Φ_dent, hdent_out, hdent_flat⟩ := exists_dentIsotopy4D hU_dent
  obtain ⟨Φ_exp, hexp_out, hexp_sph, hexp_ray⟩ := exists_smoothBeltExpand4D hU_exp
  let Φ_3 := Φ_dent.comp Φ_exp
  have h3_out : ∀ t (x : Euc4), ((7 / 4 : ℝ) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∨ Real.pi / 4 < |x 3|) →
      Φ_3.toAmbient.homeo t x = x := by
    intro t x hx
    have hd : ∀ s, Φ_dent.toAmbient.homeo s x = x := fun s => hdent_out s x (by
      by_contra h; push Not at h
      have h01 : x 0 ^ 2 + x 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 3)]
      have h3s : x 3 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have h3a : |x 3| ≤ 1 / 16 := by rw [← sq_abs] at h3s; nlinarith [abs_nonneg (x 3)]
      have h2s : x 2 ^ 2 ≤ (105 / 64 : ℝ) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h.2.2) (show 0 ≤ (105 / 64 : ℝ) + x 2 by linarith [h.2.1])]
      rcases hx with hx1 | hx2
      · nlinarith
      · linarith [Real.two_le_pi])
    have he : ∀ s, Φ_exp.toAmbient.homeo s x = x := fun s => hexp_out s x
      (by rcases hx with hx1 | hx2; exact Or.inl (by linarith [hx1]); exact Or.inr hx2)
    change (Φ_dent.comp Φ_exp).toAmbient.homeo t x = x
    rw [SmoothAmbientIsotopy4D.comp_apply]
    split_ifs
    · exact hd _
    · rw [hd 1, he]
  have h3_cap : ∀ u : Euc 2, u 0 ^ 2 + u 1 ^ 2 ≤ (7 / 512 : ℝ) ^ 2 →
      Φ_3.toAmbient.homeo 1 (WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0]) =
        WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0, (3 / 2 : ℝ) * capRayMap u 1,
          (3 / 2 : ℝ) * capRayMap u 2, 0] := by
    intro u hu'
    change (Φ_dent.comp Φ_exp).toAmbient.homeo 1 _ = _
    rw [SmoothAmbientIsotopy4D.comp_apply_one, hdent_flat, dentProfile_on_cap hu']
    let pc : Euc 3 := WithLp.toLp 2 ![0, 0, 47 / 32]
    let s : ℝ := (64 * u 0) ^ 2 + (64 * u 1) ^ 2
    have h1s : 0 ≤ 1 - s := by dsimp only [s]; nlinarith
    let ω : Euc 3 := WithLp.toLp 2 ![64 * u 0, 64 * u 1, -Real.sqrt (1 - s)]
    have hω : ‖ω‖ = 1 := by
      have hsqω : ‖ω‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [ω, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs, neg_sq, Real.sq_sqrt h1s]
        dsimp only [s]; ring
      nlinarith [norm_nonneg ω]
    have hrt : Real.sqrt ((1 / 64 : ℝ) ^ 2 - (u 0 ^ 2 + u 1 ^ 2)) = (1 / 64 : ℝ) * Real.sqrt (1 - s) := by
      rw [show (1 / 64 : ℝ) ^ 2 - (u 0 ^ 2 + u 1 ^ 2) = (1 / 64 : ℝ) ^ 2 * (1 - s) by dsimp only [s]; ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hxin : WithLp.toLp 2 ![u 0, u 1, (47 / 32 : ℝ) - Real.sqrt ((1 / 64 : ℝ) ^ 2 - (u 0 ^ 2 + u 1 ^ 2)), 0] =
        WithLp.toLp 2 ![(pc + (1 / 64 : ℝ) • ω) 0, (pc + (1 / 64 : ℝ) • ω) 1, (pc + (1 / 64 : ℝ) • ω) 2, 0] := by
      ext i; fin_cases i
      · simp [pc, ω, PiLp.add_apply, PiLp.smul_apply] <;> ring
      · simp [pc, ω, PiLp.add_apply, PiLp.smul_apply] <;> ring
      · change (47 / 32 : ℝ) - Real.sqrt ((1 / 64 : ℝ) ^ 2 - (u 0 ^ 2 + u 1 ^ 2)) =
          (47 / 32 : ℝ) + (1 / 64 : ℝ) * (-Real.sqrt (1 - s))
        rw [hrt]
        ring
      · simp
    rw [hxin, hexp_sph ω hω 0 (by rw [abs_zero]; positivity)]
    ext i; fin_cases i <;> simp [capRayMap, pc, ω, s, PiLp.add_apply, PiLp.smul_apply] <;> ring

  refine ⟨Φ_3, h3_out, ?_, ?_, ?_⟩
  · intro u hu
    have hnorm : ‖u‖ < (3 / 256 : ℝ) := mem_ball_zero_iff.mp hu
    apply h3_cap
    rw [← euc2_norm_sq_coords_v2]
    nlinarith [mul_nonneg (sub_nonneg.mpr hnorm.le)
      (show 0 ≤ (3 / 256 : ℝ) + ‖u‖ by positivity)]
  · intro u hu hge
    have hu_sq := euc2_norm_sq_coords_v2 u
    have hu_le : ‖u‖ ≤ (1 / 16 : ℝ) := mem_closedBall_zero_iff.mp hu
    have hu_ge_sq : (3 / 256 : ℝ) ^ 2 ≤ u 0 ^ 2 + u 1 ^ 2 := by
      rw [← hu_sq]
      nlinarith [mul_nonneg (sub_nonneg.mpr hge)
        (show 0 ≤ ‖u‖ + (3 / 256 : ℝ) by positivity)]
    have hu_le_sq : u 0 ^ 2 + u 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := by
      rw [← hu_sq]
      nlinarith [mul_nonneg (sub_nonneg.mpr hu_le)
        (show 0 ≤ (1 / 16 : ℝ) + ‖u‖ by positivity)]
    by_cases hcap : u 0 ^ 2 + u 1 ^ 2 ≤ (7 / 512 : ℝ) ^ 2
    · dsimp only
      rw [h3_cap u hcap]
      have hsph := capRayMap_mem_sphere hcap
      have hnorm := mem_sphere_zero_iff_norm.mp hsph
      have hsq1 : capRayMap u 0 ^ 2 + capRayMap u 1 ^ 2 + capRayMap u 2 ^ 2 = 1 := by
        have h := euc3_norm_sq_coords_v2 (capRayMap u)
        rw [hnorm, one_pow] at h
        exact h.symm
      have hz : 0 < capRayMap u 2 := by
        by_contra h
        push Not at h
        exact (not_lt_of_ge hu_ge_sq) (capRayMap_norm_lt_of_z_le_zero hcap h)
      change (3 / 2 : ℝ) ^ 2 ≤ ((3 / 2 : ℝ) * capRayMap u 0) ^ 2 +
          ((3 / 2 : ℝ) * capRayMap u 1) ^ 2 + ((3 / 2 : ℝ) * capRayMap u 2) ^ 2 ∧
        ((3 / 2 : ℝ) * capRayMap u 0) ^ 2 + ((3 / 2 : ℝ) * capRayMap u 1) ^ 2 +
          ((3 / 2 : ℝ) * capRayMap u 2) ^ 2 ≤ (7 / 4 : ℝ) ^ 2 ∧
        (0 : ℝ) = 0 ∧ 0 < (3 / 2 : ℝ) * capRayMap u 2
      exact ⟨by nlinarith, by nlinarith, rfl, by positivity⟩
    · push Not at hcap
      dsimp only
      rw [show Φ_3.toAmbient.homeo 1 (WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0]) =
          Φ_exp.toAmbient.homeo 1 (WithLp.toLp 2 ![u 0, u 1, dentProfile (u 0) (u 1), 0]) from
        by change (Φ_dent.comp Φ_exp).toAmbient.homeo 1 _ = _
           rw [SmoothAmbientIsotopy4D.comp_apply_one, hdent_flat]]
      let x' : Euc4 := WithLp.toLp 2 ![u 0, u 1, dentProfile (u 0) (u 1), 0]
      change (3 / 2 : ℝ) ^ 2 ≤ (Φ_exp.toAmbient.homeo 1 x') 0 ^ 2 +
        (Φ_exp.toAmbient.homeo 1 x') 1 ^ 2 + (Φ_exp.toAmbient.homeo 1 x') 2 ^ 2 ∧
        (Φ_exp.toAmbient.homeo 1 x') 0 ^ 2 + (Φ_exp.toAmbient.homeo 1 x') 1 ^ 2 +
        (Φ_exp.toAmbient.homeo 1 x') 2 ^ 2 ≤ (7 / 4 : ℝ) ^ 2 ∧
        (Φ_exp.toAmbient.homeo 1 x') 3 = 0 ∧ 0 < (Φ_exp.toAmbient.homeo 1 x') 2
      by_cases hin : x' 0 ^ 2 + x' 1 ^ 2 + x' 2 ^ 2 ≤ (99 / 64 : ℝ) ^ 2
      · let pc : Euc 3 := WithLp.toLp 2 ![0, 0, 47 / 32]
        let d : Euc 3 := WithLp.toLp 2 ![u 0, u 1, dentProfile (u 0) (u 1) - 47 / 32]
        have hd_sq : ‖d‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + (dentProfile (u 0) (u 1) - 47 / 32) ^ 2 := by
          rw [euc3_norm_sq_coords_v2]
          rfl
        have hd_ge : (1 / 64 : ℝ) ≤ ‖d‖ := by
          have h := dentProfile_outside_ball (u 0) (u 1)
          by_contra hn
          push Not at hn
          nlinarith [mul_pos (sub_pos.mpr hn)
            (show 0 < (1 / 64 : ℝ) + ‖d‖ by positivity)]
        have hd_pos : 0 < ‖d‖ := by linarith
        let ω : Euc 3 := ‖d‖⁻¹ • d
        have hω : ‖ω‖ = 1 := by
          dsimp only [ω]
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd_pos, inv_mul_cancel₀ hd_pos.ne']
        have hscaled : ‖d‖ • ω = d := by
          dsimp only [ω]
          rw [smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
        have hY : pc + ‖d‖ • ω = WithLp.toLp 2 ![u 0, u 1, dentProfile (u 0) (u 1)] := by
          rw [hscaled]
          ext i; fin_cases i <;> simp [pc, d, PiLp.add_apply] <;> ring
        have hx_eq : x' =
            WithLp.toLp 2 ![(pc + ‖d‖ • ω) 0, (pc + ‖d‖ • ω) 1, (pc + ‖d‖ • ω) 2, 0] := by
          rw [hY]
          rfl
        have hnorm_in : ‖pc + ‖d‖ • ω‖ ^ 2 ≤ (99 / 64 : ℝ) ^ 2 := by
          rw [hY, euc3_norm_sq_coords_v2]
          exact hin
        have hRle : ‖d‖ ≤ beltRayRadius (99 / 64) (ω 2) :=
          (beltRayRadius_iff_radialNormSq_v2 (by norm_num) hω hd_pos.le).mp hnorm_in
        obtain ⟨r', hr'1, hr'2, hray⟩ := hexp_ray ω hω ‖d‖ 0 hd_ge (by rw [abs_zero]; positivity)
        have hr'_leR : r' ≤ beltRayRadius (99 / 64) (ω 2) :=
          hr'2.trans (max_le hRle le_rfl)
        have hω2_ge : -(1 / 2 : ℝ) ≤ ω 2 := by
          have hsk := dentProfile_skirt_ge hcap.le
          have hrt_le : Real.sqrt ((1 / 64 : ℝ) ^ 2 - (7 / 512 : ℝ) ^ 2) ≤ 1 / 128 := by
            rw [Real.sqrt_le_iff]
            norm_num
          have hd2_ge : -(1 / 128 : ℝ) ≤ d 2 := by
            change -(1 / 128 : ℝ) ≤ dentProfile (u 0) (u 1) - 47 / 32
            linarith
          change -(1 / 2 : ℝ) ≤ ‖d‖⁻¹ * d 2
          rw [show -(1 / 2 : ℝ) = ‖d‖⁻¹ * (-(1 / 2) * ‖d‖) by field_simp [hd_pos.ne']]
          exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hd_pos.le)
        have hguard : (3 / 2 : ℝ) ≤ ‖pc + r' • ω‖ ∧ (1 / 2 : ℝ) < (pc + r' • ω) 2 :=
          beltExpand_y2_pos_of_omega2_ge_neg_half hω hω2_ge hr'1 hr'_leR
        have hωabs : |ω 2| ≤ 1 := by
          simpa [Real.norm_eq_abs, hω] using PiLp.norm_apply_le ω 2
        have hr'_nn : 0 ≤ r' := by
          have hb := (beltRayRadius_bounds (R := 3 / 2) (by norm_num) hωabs).1
          linarith
        have hnorm_up : ‖pc + r' • ω‖ ^ 2 ≤ (99 / 64 : ℝ) ^ 2 :=
          (beltRayRadius_iff_radialNormSq_v2 (by norm_num) hω hr'_nn).mpr hr'_leR
        have hnorm_low : (3 / 2 : ℝ) ^ 2 ≤ ‖pc + r' • ω‖ ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hguard.1)
            (show 0 ≤ ‖pc + r' • ω‖ + (3 / 2 : ℝ) by positivity)]
        rw [hx_eq, hray]
        have hs := euc3_norm_sq_coords_v2 (pc + r' • ω)
        change (3 / 2 : ℝ) ^ 2 ≤ (pc + r' • ω) 0 ^ 2 + (pc + r' • ω) 1 ^ 2 + (pc + r' • ω) 2 ^ 2 ∧
          (pc + r' • ω) 0 ^ 2 + (pc + r' • ω) 1 ^ 2 + (pc + r' • ω) 2 ^ 2 ≤ (7 / 4 : ℝ) ^ 2 ∧
          (0 : ℝ) = 0 ∧ 0 < (pc + r' • ω) 2
        exact ⟨by linarith [hs, hnorm_low], by linarith [hs, hnorm_up], rfl, by linarith [hguard.2]⟩
      · push Not at hin
        rw [hexp_out 1 x' (Or.inl hin)]
        have hbd := dentProfile_bounds (u 0) (u 1)
        have hbd_sq : dentProfile (u 0) (u 1) ^ 2 ≤ (13 / 8 : ℝ) ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hbd.2)
            (show 0 ≤ (13 / 8 : ℝ) + dentProfile (u 0) (u 1) by linarith [hbd.1])]
        change (99 / 64 : ℝ) ^ 2 < u 0 ^ 2 + u 1 ^ 2 + dentProfile (u 0) (u 1) ^ 2 at hin
        change (3 / 2 : ℝ) ^ 2 ≤ u 0 ^ 2 + u 1 ^ 2 + dentProfile (u 0) (u 1) ^ 2 ∧
          u 0 ^ 2 + u 1 ^ 2 + dentProfile (u 0) (u 1) ^ 2 ≤ (7 / 4 : ℝ) ^ 2 ∧
          (0 : ℝ) = 0 ∧ 0 < dentProfile (u 0) (u 1)
        exact ⟨by linarith, by linarith, rfl, by linarith [hbd.1]⟩
  · intro x hx hx3 hx2 hnot_dent
    dsimp only
    have hfixdent := hdent_out 1 x (hnot_dent.elim Or.inl (fun h => Or.inr (Or.inr h)))
    have hnormgt : (99 / 64 : ℝ) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      have h2sq : (13 / 8 : ℝ) ^ 2 ≤ x 2 ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx2) (show 0 ≤ x 2 + (13 / 8 : ℝ) by linarith)]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hEq : Φ_3.toAmbient.homeo 1 x = x := by
      change (Φ_dent.comp Φ_exp).toAmbient.homeo 1 x = x
      rw [SmoothAmbientIsotopy4D.comp_apply_one, hfixdent, hexp_out 1 x (Or.inl hnormgt)]
    rw [hEq]
    exact ⟨by linarith, hx, rfl, by linarith, rfl⟩

#print axioms dent_beltExpand_exact_geometry_4d_v2

end Poincare4DModern.Outer
