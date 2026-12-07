import Poincare4DModern.Outer.BKKPR20_Step2_FramedNeckSlidePart2_4D

/-! The support radius and prescribed cap motion in the unbuilt dent-and-expand
lemma are incompatible. This obstruction concerns the intermediate Euclidean
isotopy claim, not the frozen Step 2 obligation. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold InnerProductSpace

/-- The first two conclusions of the proposed `dent_beltExpand_exact_geometry_4d`
are inconsistent: the center of its initial planar cap lies outside the stated
support radius, whereas its prescribed image has radial norm exactly `3/2`. -/
theorem no_dent_beltExpand_radius_claim_4d :
    ¬ ∃ Φ : SmoothAmbientIsotopy4D beltEucDom,
      (∀ t (x : Euc4), ((99 / 64 : ℝ) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∨ Real.pi / 4 < |x 3|) →
        Φ.toAmbient.homeo t x = x) ∧
      (∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256),
        Φ.toAmbient.homeo 1 (WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0]) =
          WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0, (3 / 2 : ℝ) * capRayMap u 1,
            (3 / 2 : ℝ) * capRayMap u 2, 0]) := by
  rintro ⟨Φ, hfix, hcap⟩
  let z : Euc4 := WithLp.toLp 2 ![0, 0, 13 / 8, 0]
  have hzfix : Φ.toAmbient.homeo 1 z = z := by
    apply hfix
    left
    change (99 / 64 : ℝ) ^ 2 < 0 ^ 2 + 0 ^ 2 + (13 / 8) ^ 2
    norm_num
  have hc := hcap (0 : Euc 2) (Metric.mem_ball_self (by norm_num))
  change Φ.toAmbient.homeo 1 z =
    WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap (0 : Euc 2) 0,
      (3 / 2 : ℝ) * capRayMap (0 : Euc 2) 1, (3 / 2 : ℝ) * capRayMap (0 : Euc 2) 2, 0] at hc
  rw [hzfix] at hc
  have hc2 := congrArg (fun x : Euc4 => x 2) hc
  change (13 / 8 : ℝ) = (3 / 2 : ℝ) * capRayMap (0 : Euc 2) 2 at hc2
  have hmem := capRayMap_mem_sphere (u := (0 : Euc 2)) (by norm_num)
  have hnorm : ‖capRayMap (0 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp hmem
  have hsq : ‖capRayMap (0 : Euc 2)‖ ^ 2 =
      capRayMap (0 : Euc 2) 0 ^ 2 + capRayMap (0 : Euc 2) 1 ^ 2 +
        capRayMap (0 : Euc 2) 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm] at hsq
  have htwo : capRayMap (0 : Euc 2) 2 = (13 / 12 : ℝ) := by linarith
  rw [htwo] at hsq
  nlinarith [sq_nonneg (capRayMap (0 : Euc 2) 0), sq_nonneg (capRayMap (0 : Euc 2) 1)]

#print axioms no_dent_beltExpand_radius_claim_4d

/-- Repair of precisely the first two conjuncts: the larger radial support bound
contains the initial planar cap and the entire dent support. This makes no
claim about the remaining skirt/partition statements. -/
theorem exists_dent_beltExpand_cap_radius_seven_fourths_4d :
    ∃ Φ : SmoothAmbientIsotopy4D beltEucDom,
      (∀ t (x : Euc4), ((7 / 4 : ℝ) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∨ Real.pi / 4 < |x 3|) →
        Φ.toAmbient.homeo t x = x) ∧
      (∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256),
        Φ.toAmbient.homeo 1 (WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0]) =
          WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0, (3 / 2 : ℝ) * capRayMap u 1,
            (3 / 2 : ℝ) * capRayMap u 2, 0]) := by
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
  obtain ⟨Φ_exp, hexp_out, hexp_sph, _⟩ := exists_smoothBeltExpand4D hU_exp
  refine ⟨Φ_dent.comp Φ_exp, ?_, ?_⟩
  · intro t x hx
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
    rw [SmoothAmbientIsotopy4D.comp_apply]
    split_ifs
    · exact hd _
    · rw [hd 1, he]
  · intro u hu
    have hnorm : ‖u‖ < (3 / 256 : ℝ) := mem_ball_zero_iff.mp hu
    have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hu' : u 0 ^ 2 + u 1 ^ 2 ≤ (7 / 512 : ℝ) ^ 2 := by
      rw [← hsq]
      nlinarith [mul_nonneg (sub_nonneg.mpr hnorm.le)
        (show 0 ≤ (3 / 256 : ℝ) + ‖u‖ by positivity)]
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

#print axioms exists_dent_beltExpand_cap_radius_seven_fourths_4d

end Poincare4DModern.Outer
