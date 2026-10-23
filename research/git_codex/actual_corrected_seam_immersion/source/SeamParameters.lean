import CorrectedSeamImmersionTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualCorrectedSeamImmersion
open Set Metric GlobalSelfPlumbing
open ActualCorrectedSeamSmoothPiecesNext ActualPeriodicBoundarySmoothPieces
open scoped ContDiff

theorem derivative_injective_of_leftInverse
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : Function.LeftInverse g f) (p : E) : Function.Injective (fderiv ℝ f p) := by
  have he := fderiv_comp p (hg.differentiable (by simp) (f p)) (hf.differentiable (by simp) p)
  have hid : g ∘ f = id := funext h
  rw [hid,fderiv_id] at he
  apply Function.LeftInverse.injective (g := fderiv ℝ g (f p))
  intro v
  exact congrArg (fun L : E →L[ℝ] E => L v) he.symm

def parameterMap (a b s : ℝ) (p : ℝ × ℂ) : Coordinates :=
  (a+b*p.1,(s • p.2).re,(s • p.2).im)

def parameterInverse (a b s : ℝ) (q : Coordinates) : ℝ × ℂ :=
  ((q.1-a)/b,s⁻¹ • ((q.2.1 : ℂ) + (q.2.2 : ℂ)*Complex.I))

theorem parameterMap_contDiff (a b s : ℝ) : ContDiff ℝ ∞ (parameterMap a b s) := by
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℂ => s • p.2) := contDiff_snd.const_smul s
  exact (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
    ((Complex.reCLM.contDiff.comp hs).prodMk (Complex.imCLM.contDiff.comp hs))

theorem parameterInverse_contDiff (a b s : ℝ) : ContDiff ℝ ∞ (parameterInverse a b s) := by
  have h1 : ContDiff ℝ ∞ (fun q : Coordinates => (q.2.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd.fst
  have h2 : ContDiff ℝ ∞ (fun q : Coordinates => (q.2.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd.snd
  exact ((contDiff_fst.sub contDiff_const).div_const b).prodMk
    ((h1.add (h2.mul contDiff_const)).const_smul s⁻¹)

theorem parameter_leftInverse (a b s : ℝ) (hb : b ≠ 0) (hs : s ≠ 0) :
    Function.LeftInverse (parameterInverse a b s) (parameterMap a b s) := by
  intro p
  apply Prod.ext
  · dsimp [parameterInverse,parameterMap]
    field_simp
    ring
  · apply Complex.ext <;> simp [parameterInverse,parameterMap,hs]

theorem parameter_derivative_injective (a b s : ℝ) (hb : b ≠ 0) (hs : s ≠ 0) (p : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (parameterMap a b s) p) :=
  derivative_injective_of_leftInverse (parameterMap_contDiff a b s)
    (parameterInverse_contDiff a b s) (parameter_leftInverse a b s hb hs) p

def scaleRatio {n : ℕ} (sign : Fin n → Bool) (k : Fin n) : ℝ :=
  ExplicitFiniteGeneratorTubes.radius sign k / normalRadius

theorem scaleRatio_pos {n : ℕ} (sign : Fin n → Bool) (k : Fin n) : 0 < scaleRatio sign k :=
  div_pos (ExplicitFiniteGeneratorTubes.radius_pos sign k) (by norm_num)

theorem firstHalf_eq {n : ℕ} (sign : Fin n → Bool) (k : Fin n) :
    firstHalf sign k = parameterMap (BoundaryPeriodicLocal.leftParameter (sign k))
      (2*(BoundaryPeriodicLocal.rightParameter (sign k)-BoundaryPeriodicLocal.leftParameter (sign k)))
      (scaleRatio sign k) := by
  funext p
  apply Prod.ext
  · simp only [firstHalf,parameterMap,AffineMap.lineMap_apply,smul_eq_mul,vadd_eq_add,vsub_eq_sub]
    ring
  · rfl

theorem firstHalf_contDiff {n : ℕ} (sign : Fin n → Bool) (k : Fin n) :
    ContDiff ℝ ∞ (firstHalf sign k) := by rw [firstHalf_eq]; exact parameterMap_contDiff _ _ _

theorem firstHalf_derivative_injective {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (p : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (firstHalf sign k) p) := by
  rw [firstHalf_eq]
  exact parameter_derivative_injective _ _ _
    (ne_of_gt (mul_pos (by norm_num) (sub_pos.mpr (BoundaryPeriodicLocal.left_lt_right _))))
    (scaleRatio_pos sign k).ne' p

def secondHalf {n : ℕ} (sign : Fin n → Bool) (k : Fin n) : ℝ × ℂ → Coordinates :=
  parameterMap 2 (-2) (scaleRatio sign k)

theorem secondHalf_contDiff {n : ℕ} (sign : Fin n → Bool) (k : Fin n) :
    ContDiff ℝ ∞ (secondHalf sign k) := parameterMap_contDiff _ _ _

theorem secondHalf_derivative_injective {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (p : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (secondHalf sign k) p) :=
  parameter_derivative_injective _ _ _ (by norm_num) (scaleRatio_pos sign k).ne' p

theorem scaled_norm_le {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (w : ℂ)
    (hw : w ∈ closedBall 0 normalRadius) : ‖scaled sign k w‖ ≤ ExplicitFiniteGeneratorTubes.radius sign k := by
  have hs := (scaleRatio_pos sign k).le
  change ‖scaleRatio sign k • w‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
  calc
    _ ≤ scaleRatio sign k * normalRadius := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hw) hs
    _ = _ := by simp [scaleRatio]

theorem secondHalf_mem_strip {n : ℕ} (sign : Fin n → Bool) (k : Fin n) (p : ℝ × ℂ)
    (hp : p ∈ piece sign k (.inr ())) :
    (secondHalf sign k p).1 ∈ Icc 0 1 ∧
      |(secondHalf sign k p).2.1| ≤ BoundaryPeriodicLocal.gap/2 := by
  have ht : p.1 ∈ Icc 0 1 := hp.1.1
  have hh : 1/2 ≤ p.1 := hp.2
  constructor
  · change 0 ≤ 2+(-2)*p.1 ∧ 2+(-2)*p.1 ≤ 1
    constructor <;> linarith [ht.1,ht.2]
  · change |(scaled sign k p.2).re| ≤ _
    exact (Complex.abs_re_le_norm _).trans ((scaled_norm_le sign k p.2 hp.1.2).trans
      ((ExplicitFiniteGeneratorTubes.radius_lt_width sign k).le.trans (min_le_left _ _)))

end Poincare4D.ActualCorrectedSeamImmersion
