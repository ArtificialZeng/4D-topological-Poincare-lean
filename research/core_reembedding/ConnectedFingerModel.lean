import FingerPairModel

/-! A pair birth on ONE connected source plane. Unlike the two-sheet
description, this is a single actual regular homotopy of maps. The cutoff
and transport to an ambient chart are separate obligations. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.ConnectedFinger
open Set Metric Topology KinkyPlumbing
open scoped ContDiff Manifold

def map (t : ℝ) (z : Plane) : Ambient :=
  (((z.re ^ 2 : ℝ) : Plane) + (z.im : Plane) * Complex.I,
    ((z.re * (z.re ^ 2 - 1) : ℝ) : Plane) +
      ((z.re * (z.im ^ 2 - t) : ℝ) : Plane) * Complex.I)

@[simp] theorem map_fst_re (t : ℝ) (z : Plane) : (map t z).1.re = z.re ^ 2 := by
  simp only [map, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
@[simp] theorem map_fst_im (t : ℝ) (z : Plane) : (map t z).1.im = z.im := by
  simp only [map, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
@[simp] theorem map_snd_re (t : ℝ) (z : Plane) : (map t z).2.re = z.re * (z.re ^ 2 - 1) := by
  simp only [map, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self, add_zero]
@[simp] theorem map_snd_im (t : ℝ) (z : Plane) : (map t z).2.im = z.re * (z.im ^ 2 - t) := by
  simp only [map, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]

theorem contDiff_joint : ContDiff ℝ ∞ (fun p : ℝ × Plane => map p.1 p.2) := by
  let hr : ContDiff ℝ ∞ (fun p : ℝ × Plane => p.2.re) :=
    Complex.reCLM.contDiff.comp contDiff_snd
  let hi : ContDiff ℝ ∞ (fun p : ℝ × Plane => p.2.im) :=
    Complex.imCLM.contDiff.comp contDiff_snd
  exact ((Complex.ofRealCLM.contDiff.comp (hr.pow 2)).add
    ((Complex.ofRealCLM.contDiff.comp hi).mul contDiff_const)).prodMk
    ((Complex.ofRealCLM.contDiff.comp (hr.mul ((hr.pow 2).sub contDiff_const))).add
      ((Complex.ofRealCLM.contDiff.comp (hr.mul ((hi.pow 2).sub contDiff_fst))).mul
        contDiff_const))

theorem contDiff_map (t : ℝ) : ContDiff ℝ ∞ (map t) :=
  contDiff_joint.comp (contDiff_const.prodMk contDiff_id)

theorem map_eq_iff (t : ℝ) (z v : Plane) : map t z = map t v ↔
    z = v ∨ (z.im = v.im ∧ z.im ^ 2 = t ∧
      ((z.re = 1 ∧ v.re = -1) ∨ (z.re = -1 ∧ v.re = 1))) := by
  constructor
  · intro h
    have hsq := congrArg (fun p : Ambient => p.1.re) h
    have hy := congrArg (fun p : Ambient => p.1.im) h
    have hc := congrArg (fun p : Ambient => p.2.re) h
    have hd := congrArg (fun p : Ambient => p.2.im) h
    simp only [map_fst_re, map_fst_im, map_snd_re, map_snd_im] at hsq hy hc hd
    by_cases he : z.re = v.re
    · exact Or.inl (Complex.ext he hy)
    · have hn : z.re = -v.re := (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left he
      have hx : z.re ≠ 0 := by intro hz; apply he; linarith
      have hvn : v.re = -z.re := by linarith
      have hzero : z.re * (z.re ^ 2 - 1) = 0 := by
        rw [hvn] at hc
        linear_combination (1 / 2 : ℝ) * hc
      have hsq1 : z.re ^ 2 = 1 := by
        have hh := (mul_eq_zero.mp hzero).resolve_left hx
        linarith
      have htime : z.im ^ 2 = t := by
        have hh : z.re * (z.im ^ 2 - t) = 0 := by
          rw [← hy, hvn] at hd
          linear_combination (1 / 2 : ℝ) * hd
        have hh' := (mul_eq_zero.mp hh).resolve_left hx
        linarith
      refine Or.inr ⟨hy, htime, ?_⟩
      have hcases : z.re = 1 ∨ z.re = -1 := by
        apply sq_eq_sq_iff_eq_or_eq_neg.mp
        simpa using hsq1
      rcases hcases with hh | hh
      · exact Or.inl ⟨hh, by linarith⟩
      · exact Or.inr ⟨hh, by linarith⟩
  · rintro (rfl | ⟨hy, ht, hh | hh⟩)
    · rfl
    all_goals
      apply Prod.ext <;> apply Complex.ext <;>
        simp only [map_fst_re, map_fst_im, map_snd_re, map_snd_im, hh.1, hh.2, ← hy, ht] <;>
        ring

theorem injective_before {t : ℝ} (ht : t < 0) : Function.Injective (map t) := by
  intro z v h
  rcases (map_eq_iff t z v).mp h with he | he
  · exact he
  · have hnn := sq_nonneg z.im
    rw [he.2.1] at hnn
    linarith

def derivative (t : ℝ) (z : Plane) : Plane →L[ℝ] Ambient :=
  ((Complex.ofRealCLM.comp ((2 * z.re) • Complex.reCLM)) +
    (NormalSectionLocalIndices.complexMul Complex.I).comp
      (Complex.ofRealCLM.comp Complex.imCLM)).prod
  ((Complex.ofRealCLM.comp ((3 * z.re ^ 2 - 1) • Complex.reCLM)) +
    (NormalSectionLocalIndices.complexMul Complex.I).comp
      (Complex.ofRealCLM.comp (((z.im ^ 2 - t) • Complex.reCLM) +
        ((2 * z.re * z.im) • Complex.imCLM))))

theorem hasFDerivAt_map (t : ℝ) (z : Plane) : HasFDerivAt (map t) (derivative t z) z := by
  have hr := Complex.reCLM.hasFDerivAt (x := z)
  have hi := Complex.imCLM.hasFDerivAt (x := z)
  have hfirst := (Complex.ofRealCLM.hasFDerivAt.comp z (hr.pow 2)).add
    ((Complex.ofRealCLM.hasFDerivAt.comp z hi).mul_const Complex.I)
  have hsecond := (Complex.ofRealCLM.hasFDerivAt.comp z
    (hr.mul ((hr.pow 2).sub_const 1))).add
    ((Complex.ofRealCLM.hasFDerivAt.comp z
      (hr.mul ((hi.pow 2).sub_const t))).mul_const Complex.I)
  convert hfirst.prodMk hsecond using 1
  · rfl
  · ext v <;> simp [derivative, NormalSectionLocalIndices.complexMul]; ring

@[simp] theorem fderiv_map (t : ℝ) (z : Plane) : fderiv ℝ (map t) z = derivative t z :=
  (hasFDerivAt_map t z).fderiv

theorem derivative_fst_re (t : ℝ) (z u : Plane) : (derivative t z u).1.re = 2 * z.re * u.re := by
  simp [derivative, NormalSectionLocalIndices.complexMul]
theorem derivative_fst_im (t : ℝ) (z u : Plane) : (derivative t z u).1.im = u.im := by
  simp [derivative, NormalSectionLocalIndices.complexMul]
theorem derivative_snd_re (t : ℝ) (z u : Plane) :
    (derivative t z u).2.re = (3 * z.re ^ 2 - 1) * u.re := by
  simp [derivative, NormalSectionLocalIndices.complexMul, -Complex.ofReal_pow]

theorem injective_derivative (t : ℝ) (z : Plane) : Function.Injective (derivative t z) := by
  intro u v h
  have h₁ := congrArg (fun p : Ambient => p.1.re) h
  have h₂ := congrArg (fun p : Ambient => p.1.im) h
  have h₃ := congrArg (fun p : Ambient => p.2.re) h
  rw [derivative_fst_re, derivative_fst_re] at h₁
  rw [derivative_fst_im, derivative_fst_im] at h₂
  rw [derivative_snd_re, derivative_snd_re] at h₃
  apply Complex.ext _ h₂
  by_cases hz : z.re = 0
  · simpa [hz] using h₃
  · exact (mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hz)) h₁

/-- Regularity holds at the pair-birth time as well as before and after it. -/
theorem isImmersionAt_map (t : ℝ) (z : Plane) :
    _root_.Manifold.IsImmersionAt 𝓘(ℝ, Plane) 𝓘(ℝ, Ambient) ∞ (map t) z := by
  apply DifferentialGeometry.Topology.Manifold.isImmersionAt_of_injective_mfderiv
    (by simp) (contDiff_map t).contMDiff z
  rw [mfderiv_eq_fderiv, fderiv_map]
  exact (NormedSpace.fromTangentSpace (map t z)).symm.injective.comp
    ((injective_derivative t z).comp (NormedSpace.fromTangentSpace z).injective)

def positiveSource (y : ℝ) : Plane := 1 + (y : Plane) * Complex.I
def negativeSource (y : ℝ) : Plane := -1 + (y : Plane) * Complex.I

@[simp] theorem positiveSource_re (y : ℝ) : (positiveSource y).re = 1 := by
  simp [positiveSource]
@[simp] theorem positiveSource_im (y : ℝ) : (positiveSource y).im = y := by
  simp [positiveSource]
@[simp] theorem negativeSource_re (y : ℝ) : (negativeSource y).re = -1 := by
  simp [negativeSource]
@[simp] theorem negativeSource_im (y : ℝ) : (negativeSource y).im = y := by
  simp [negativeSource]

theorem pair_points_equal (y : ℝ) :
    map (y ^ 2) (positiveSource y) = map (y ^ 2) (negativeSource y) := by
  apply (map_eq_iff _ _ _).mpr
  exact Or.inr ⟨by simp, by simp, Or.inl ⟨by simp, by simp⟩⟩

theorem pair_sources_distinct (y : ℝ) : positiveSource y ≠ negativeSource y := by
  intro h
  have he := congrArg Complex.re h
  norm_num at he

def crossingFrame (y : ℝ) : Ambient →L[ℝ] Ambient :=
  (fderiv ℝ (map (y ^ 2)) (positiveSource y)).coprod
    (fderiv ℝ (map (y ^ 2)) (negativeSource y))

set_option maxHeartbeats 2000000 in
/-- The sign comes from the actual ordered derivative matrix, not from a
chosen label attached to the two double points. -/
theorem det_crossingFrame (y : ℝ) : (crossingFrame y).toLinearMap.det = -32 * y := by
  let b := (Complex.basisOneI.prod Complex.basisOneI).reindex
    (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)
  have hm : LinearMap.toMatrix b b (crossingFrame y).toLinearMap =
      (!![2, 0, -2, 0; 0, 1, 0, 1; 2, 0, 2, 0; 0, 2*y, 0, -2*y] :
        Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [LinearMap.toMatrix_apply, b, Module.Basis.repr_reindex_apply,
        Module.Basis.reindex_apply, finSumFinEquiv, Fin.addCases, crossingFrame,
        fderiv_map, derivative, NormalSectionLocalIndices.complexMul,
        -Complex.ofReal_pow]
  rw [← LinearMap.det_toMatrix b, hm]
  norm_num [Matrix.det_succ_row_zero, Matrix.det_fin_three, Matrix.det_fin_two,
    Matrix.det_fin_one, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem bijective_crossingFrame {y : ℝ} (hy : y ≠ 0) :
    Function.Bijective (crossingFrame y) := by
  have hu : IsUnit (crossingFrame y).toLinearMap.det := isUnit_iff_ne_zero.mpr
    (by rw [det_crossingFrame]; exact mul_ne_zero (by norm_num) hy)
  have hb := (LinearMap.equivOfIsUnitDet hu).bijective
  convert hb using 1
  funext p
  exact (LinearMap.equivOfIsUnitDet_apply hu p).symm

theorem opposite_crossing_determinants (s : ℝ) :
    (crossingFrame s).toLinearMap.det = -32 * s ∧
      (crossingFrame (-s)).toLinearMap.det = 32 * s := by
  simp [det_crossingFrame]

theorem two_image_points_distinct {s : ℝ} (hs : 0 < s) :
    map (s ^ 2) (positiveSource s) ≠ map (s ^ 2) (positiveSource (-s)) := by
  intro h
  have he := congrArg (fun p : Ambient => p.1.im) h
  simp only [map_fst_im, positiveSource_im] at he
  linarith

end Poincare4D.CoreReembedding.ConnectedFinger
