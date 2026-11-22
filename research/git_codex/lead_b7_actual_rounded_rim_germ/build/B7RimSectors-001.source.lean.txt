import B7RimNormalForm
import SSRimBase

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
namespace Poincare4D.B7RimGerm

open GlobalSelfPlumbing (Ambient)
open SmoothStageLead
open SSRimCharts (polar forwardNormal rotateNormal rotation_pair norm_polar polar_reconstruct polar_argNear)
open SSLeafPow (pow23 sector arg_pow23 sector_arg)

private theorem polar_arg (z : ℂ) : polar ‖z‖ z.arg = z := by
  simpa [argNear] using polar_reconstruct 0 z

private theorem polar_mul_exp (r a b : ℝ) :
    polar r a * (Circle.exp b : ℂ) = polar r (a+b) := by
  unfold polar
  rw [mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]

private theorem polar_im (r a : ℝ) : (polar r a).im = r * Real.sin a := by
  unfold polar
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_mul, add_zero, zero_add, sub_zero]

private theorem polar_re (r a : ℝ) : (polar r a).re = r * Real.cos a := by
  unfold polar
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_mul, add_zero, zero_add, sub_zero]

theorem norm_pow23 (z : ℂ) : ‖pow23 z‖ = ‖z‖ ^ (2/3 : ℝ) := by
  unfold pow23
  rw [show (2/3 : ℂ) = ((2/3 : ℝ) : ℂ) by norm_num]
  exact Complex.norm_cpow_real z _

/-- In the original unrounded normal plane the angle is that of the
rotated sector plus pi/4, with the global minus sign kept literal. -/
theorem originalNormal_polar (δ : ℝ) (q : Ambient) :
    radialDepth δ q =
      -polar ‖forwardNormal δ q‖ ((forwardNormal δ q).arg + Real.pi / 4) := by
  let u := forwardNormal δ q
  have hback : -u * (Circle.exp (Real.pi / 4) : ℂ) = radialDepth δ q := by
    change -rotateNormal (radialDepth δ q) * (Circle.exp (Real.pi / 4) : ℂ) = _
    unfold rotateNormal
    calc
      _ = radialDepth δ q *
          ((Circle.exp (-(Real.pi / 4)) : ℂ) * (Circle.exp (Real.pi / 4) : ℂ)) := by ring
      _ = _ := by rw [rotation_pair, mul_one]
  calc
    _ = -u * (Circle.exp (Real.pi / 4) : ℂ) := hback.symm
    _ = -(polar ‖u‖ u.arg * (Circle.exp (Real.pi / 4) : ℂ)) := by rw [polar_arg, neg_mul]
    _ = _ := by rw [polar_mul_exp]

/-- The target normal angle is two thirds of the original shifted sector angle. -/
theorem targetNormal_polar (c : ℝ) {z : ℂ} (hz : z ∈ sector) :
    Y c (pow23 z) = -polar (c * ‖pow23 z‖) ((2/3 : ℝ) * (z.arg + Real.pi / 4)) := by
  let v := pow23 z
  calc
    Y c (pow23 z) = -((c : ℂ) * (polar ‖v‖ v.arg * (Circle.exp (Real.pi / 6) : ℂ))) := by
      rw [polar_arg]
      unfold Y multiplier
      change -(c : ℂ) * (Circle.exp (Real.pi / 6) : ℂ) * v = _
      ring
    _ = _ := by
      rw [polar_mul_exp]
      have ha : v.arg + Real.pi / 6 = (2/3 : ℝ) * (z.arg + Real.pi / 4) := by
        change (pow23 z).arg + Real.pi / 6 = _
        rw [arg_pow23 hz]
        ring
      rw [ha]
      simp [polar, mul_assoc, v]

theorem seam_targetNormal (δ c : ℝ) {q : Ambient} (hσ : q.1.im = 0)
    (hr : ‖q.2‖ ≤ δ) :
    Y c (pow23 (forwardNormal δ q)) = -((c * (δ - ‖q.2‖) ^ (2/3 : ℝ) : ℝ) : ℂ) := by
  let d := δ - ‖q.2‖
  have hd : 0 ≤ d := sub_nonneg.mpr hr
  have hu : forwardNormal δ q = polar d (-(Real.pi / 4)) := by
    unfold forwardNormal rotateNormal
    rw [hσ]
    simp [polar, d]
  by_cases h0 : d = 0
  · change Y c (pow23 (forwardNormal δ q)) = -((c*d ^ (2/3 : ℝ) : ℝ) : ℂ)
    rw [hu, h0]
    norm_num [Y, pow23, polar, Real.zero_rpow]
  have hp : 0 < d := lt_of_le_of_ne hd (Ne.symm h0)
  have ha : (polar d (-(Real.pi / 4))).arg = -(Real.pi / 4) := by
    have hh := polar_argNear hp (θ := 0) (a := -(Real.pi / 4)) (by
      have hp := Real.pi_pos
      rw [sub_zero, abs_of_nonpos (by linarith)]
      linarith)
    simpa [argNear] using hh
  have hs : forwardNormal δ q ∈ sector := by
    rw [hu]
    apply Or.inr
    rw [ha, abs_of_nonpos (by linarith [Real.pi_pos])]
    linarith [Real.pi_pos]
  rw [targetNormal_polar c hs, norm_pow23, hu, norm_polar hd, ha]
  have hangle : (2/3 : ℝ) * (-(Real.pi / 4) + Real.pi / 4) = 0 := by ring
  rw [hangle]
  simp [polar, d]

open FiniteBranchingPlumbingTower (LevelTree)
variable {S : LevelTree} {n : ℕ} {B : StageBase S n} {s : SeamIndex S n}

private theorem sinDepth (δ : ℝ) (q : Ambient) :
    q.1.im = -(‖forwardNormal δ q‖ * Real.sin ((forwardNormal δ q).arg + Real.pi / 4)) := by
  simpa [radialDepth, polar_im, Complex.mul_im] using congrArg Complex.im (originalNormal_polar δ q)

private theorem cosRadius (δ : ℝ) (q : Ambient) :
    ‖q.2‖ - δ = -(‖forwardNormal δ q‖ * Real.cos ((forwardNormal δ q).arg + Real.pi / 4)) := by
  simpa [radialDepth, polar_re, Complex.mul_re] using congrArg Complex.re (originalNormal_polar δ q)

theorem child_target_depth (C : SeamCollar B s) {q : Ambient} (hq : q ∈ seamModel s.delta C.ε)
    {c : ℝ} (hc : 0 < c) (hσ : 0 < q.1.im) :
    0 < (Y c (pow23 (forwardNormal s.delta q))).im := by
  let u := forwardNormal s.delta q
  let φ := u.arg + Real.pi / 4
  have hu : u ≠ 0 := fun he => hσ.ne' ((SSRimBase.forwardNormal_eq_zero.mp he).2)
  have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hs : u ∈ sector := SSRimCharts.forwardNormal_mem_sector C hq
  have ha := abs_le.mp (sector_arg hs)
  have hD : q.1.im = -(‖u‖ * Real.sin φ) := sinDepth s.delta q
  have hφ : φ < 0 := by
    by_contra hn
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi (le_of_not_gt hn : 0 ≤ φ)
      (show φ ≤ Real.pi by dsimp [φ]; linarith [ha.2])
    linarith [mul_nonneg hr.le hsin]
  have hsin : Real.sin ((2/3 : ℝ)*φ) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by dsimp [φ]; linarith [ha.1, Real.pi_pos])
  have hp : 0 < ‖pow23 u‖ := by rw [norm_pow23]; exact Real.rpow_pos_of_pos hr _
  rw [targetNormal_polar c hs]
  change 0 < (-polar (c * ‖pow23 u‖) ((2/3 : ℝ)*φ)).im
  rw [Complex.neg_im, polar_im]
  linarith [mul_neg_of_pos_of_neg (mul_pos hc hp) hsin]

theorem parent_target_depth (C : SeamCollar B s) {q : Ambient} (hq : q ∈ parentPiece s.delta C.ε)
    {c : ℝ} (hc : 0 < c) :
    (Y c (pow23 (forwardNormal s.delta q))).im < 0 := by
  let u := forwardNormal s.delta q
  let φ := u.arg + Real.pi / 4
  have hu : u ≠ 0 := by
    intro he
    obtain ⟨hρ,hσ⟩ := SSRimBase.forwardNormal_eq_zero.mp he
    rcases hq.2 with h | h <;> linarith
  have hr : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hs : u ∈ sector := SSRimCharts.forwardNormal_mem_sector C hq.1
  have ha := abs_le.mp (sector_arg hs)
  have hD : q.1.im = -(‖u‖ * Real.sin φ) := sinDepth s.delta q
  have hR : ‖q.2‖ - s.delta = -(‖u‖ * Real.cos φ) := cosRadius s.delta q
  have hφ : 0 < φ := by
    by_contra hn
    have hn' : φ ≤ 0 := le_of_not_gt hn
    have hneg : -Real.pi < φ := by dsimp [φ]; linarith [ha.1,Real.pi_pos]
    rcases lt_or_eq_of_le hn' with hlt | he
    · have hσ : 0 < q.1.im := by
        have hsin := Real.sin_neg_of_neg_of_neg_pi_lt hlt hneg
        linarith [mul_neg_of_pos_of_neg hr hsin]
      rcases hq.2 with h | h
      · linarith
      · rcases hq.1.2.2 with hnon | hle <;> linarith
    · rw [he, Real.sin_zero, mul_zero, neg_zero] at hD
      rw [he, Real.cos_zero, mul_one] at hR
      rcases hq.2 with h | h <;> linarith
  have hsin : 0 < Real.sin ((2/3 : ℝ)*φ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by dsimp [φ]; linarith [ha.2, Real.pi_pos])
  have hp : 0 < ‖pow23 u‖ := by rw [norm_pow23]; exact Real.rpow_pos_of_pos hr _
  rw [targetNormal_polar c hs]
  change (-polar (c * ‖pow23 u‖) ((2/3 : ℝ)*φ)).im < 0
  rw [Complex.neg_im, polar_im]
  linarith [mul_pos (mul_pos hc hp) hsin]

end Poincare4D.B7RimGerm
