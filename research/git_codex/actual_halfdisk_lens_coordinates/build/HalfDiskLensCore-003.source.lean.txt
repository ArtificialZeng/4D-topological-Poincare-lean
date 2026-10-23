import HalfDiskLensTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualHalfDiskLensCoordinates

theorem toLens_maps {z : ℂ} (hz : z ∈ sourceHalfPlane) :
    toLens z ∈ targetHalfPlane := by
  have hd : 0 < 1 + z.im := by change -1 < z.im at hz; linarith
  change z.im / (2 * (1 + z.im)) < 1 / 2
  apply (div_lt_iff₀ (by positivity : 0 < 2 * (1 + z.im))).mpr
  linarith

theorem fromLens_maps {p : ℝ × ℝ} (hp : p ∈ targetHalfPlane) :
    fromLens p ∈ sourceHalfPlane := by
  have hd : 0 < 1 - 2 * p.2 := by change p.2 < 1/2 at hp; linarith
  change -1 < 2 * p.2 / (1 - 2 * p.2)
  apply (lt_div_iff₀ hd).mpr
  linarith

theorem fromLens_toLens {z : ℂ} (hz : z ∈ sourceHalfPlane) :
    fromLens (toLens z) = z := by
  have hd : 1 + z.im ≠ 0 := by change -1 < z.im at hz; linarith
  have he : 1 - 2 * (toLens z).2 = 1 / (1 + z.im) := by
    dsimp [toLens]; field_simp; ring
  apply Complex.ext <;> dsimp [fromLens]
  · rw [he]; dsimp [toLens]; field_simp; ring
  · rw [he]; dsimp [toLens]; field_simp

theorem toLens_fromLens {p : ℝ × ℝ} (hp : p ∈ targetHalfPlane) :
    toLens (fromLens p) = p := by
  have hd : 1 - 2 * p.2 ≠ 0 := by change p.2 < 1/2 at hp; linarith
  have he : 1 + (fromLens p).im = 1 / (1 - 2 * p.2) := by
    dsimp [fromLens]; field_simp; ring
  apply Prod.ext <;> dsimp [toLens]
  · rw [he]; dsimp [fromLens]; field_simp; ring
  · rw [he]; dsimp [fromLens]; field_simp

theorem smooth_toLens : ContDiffOn ℝ ∞ toLens sourceHalfPlane := by
  have hd : ContDiffOn ℝ ∞ (fun z : ℂ => 1 + z.im) sourceHalfPlane :=
    contDiffOn_const.add Complex.imCLM.contDiff.contDiffOn
  have hn : ∀ z ∈ sourceHalfPlane, 1 + z.im ≠ 0 := by
    intro z hz; change -1 < z.im at hz; linarith
  exact ((contDiffOn_const.add (Complex.reCLM.contDiff.contDiffOn.div hd hn)).div_const 2).prodMk
    (Complex.imCLM.contDiff.contDiffOn.div (contDiffOn_const.mul hd)
      (fun z hz => mul_ne_zero (by norm_num) (hn z hz)))

theorem smooth_fromLens : ContDiffOn ℝ ∞ fromLens targetHalfPlane := by
  have hd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => 1 - 2 * p.2) targetHalfPlane :=
    contDiffOn_const.sub (contDiffOn_const.mul contDiff_snd.contDiffOn)
  have hn : ∀ p ∈ targetHalfPlane, 1 - 2 * p.2 ≠ 0 := by
    intro p hp; change p.2 < 1/2 at hp; linarith
  have hr : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (2*p.1-1)/(1-2*p.2)) targetHalfPlane :=
    ((contDiffOn_const.mul contDiff_fst.contDiffOn).sub contDiffOn_const).div hd hn
  have hi : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => 2*p.2/(1-2*p.2)) targetHalfPlane :=
    (contDiffOn_const.mul contDiff_snd.contDiffOn).div hd hn
  exact Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn (hr.prodMk hi)

def lensChart : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ℂ (ℝ × ℝ) ∞ where
  toFun := toLens
  invFun := fromLens
  source := sourceHalfPlane
  target := targetHalfPlane
  map_source' _ hz := toLens_maps hz
  map_target' _ hp := fromLens_maps hp
  left_inv' _ hz := fromLens_toLens hz
  right_inv' _ hp := toLens_fromLens hp
  open_source := isOpen_lt continuous_const Complex.continuous_im
  open_target := isOpen_lt continuous_snd continuous_const
  contMDiffOn_toFun := smooth_toLens.contMDiffOn
  contMDiffOn_invFun := smooth_fromLens.contMDiffOn

theorem toLens_real (t : ℝ) : toLens (t : ℂ) = WholeWhitneyCollar.diam ((t + 1)/2) := by
  apply Prod.ext
  · simp [toLens, WholeWhitneyCollar.diam]; ring
  · simp [toLens, WholeWhitneyCollar.diam]

theorem toLens_circle (t : ℝ) :
    toLens (WhitneyBoundaryRealization.UpperArc.circle t) =
      WholeWhitneyCollar.upper ((t + 1)/2) := by
  have hd : 1 + t^2 ≠ 0 := ne_of_gt (WhitneyBoundaryRealization.UpperArc.denominator_pos t)
  have he : 1 + (WhitneyBoundaryRealization.UpperArc.circle t).im = 2/(1+t^2) := by
    dsimp [WhitneyBoundaryRealization.UpperArc.circle]; field_simp; ring
  apply Prod.ext
  · change (1 + (WhitneyBoundaryRealization.UpperArc.circle t).re /
      (1 + (WhitneyBoundaryRealization.UpperArc.circle t).im))/2 = (t+1)/2
    rw [WhitneyBoundaryRealization.UpperArc.circle_parameter]; ring
  · dsimp [toLens, WholeWhitneyCollar.upper]
    rw [he]
    dsimp [WhitneyBoundaryRealization.UpperArc.circle]
    field_simp; ring

end Poincare4D.ActualHalfDiskLensCoordinates
