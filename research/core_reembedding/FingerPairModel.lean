import Poincare4D.NormalGraphCoreFrame
import DifferentialGeometry.Topology.Manifold.ImmersionCriterion

/-!
A genuine smooth birth of a pair of transverse sheet intersections.
The two sheets are maps, not a prescribed intersection certificate.  Their
normal neighborhoods are explicit whole-space homeomorphisms.  This is the
local finger-pair model used in a Casson move, not the global relative move
or the fundamental-group improvement lemma.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.CoreReembedding.FingerPair
open Set Metric Topology KinkyPlumbing
open scoped ContDiff Manifold

/-- The actual moving sheet's normal coordinate. -/
def normal (t : ℝ) (z : Plane) : Plane :=
  ((z.re ^ 2 - t : ℝ) : Plane) + (z.im : Plane) * Complex.I

def sheet (t : ℝ) (z : Plane) : Ambient := (z, normal t z)

def normalDerivative (z : Plane) : Plane →L[ℝ] Plane :=
  Complex.ofRealCLM.comp ((2 * z.re) • Complex.reCLM) +
    (NormalSectionLocalIndices.complexMul Complex.I).comp
      (Complex.ofRealCLM.comp Complex.imCLM)

@[simp] theorem normalDerivative_apply (z v : Plane) :
    normalDerivative z v = ((2 * z.re * v.re : ℝ) : Plane) +
      (v.im : Plane) * Complex.I := by
  simp [normalDerivative, NormalSectionLocalIndices.complexMul, mul_comm]

/-- Joint smoothness includes the instant of tangency. -/
theorem contDiff_normal_joint : ContDiff ℝ ∞ (fun p : ℝ × Plane => normal p.1 p.2) := by
  exact (Complex.ofRealCLM.contDiff.comp
    (((Complex.reCLM.contDiff.comp contDiff_snd).pow 2).sub contDiff_fst)).add
    ((Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp contDiff_snd)).mul
      contDiff_const)

theorem contDiff_sheet_joint : ContDiff ℝ ∞ (fun p : ℝ × Plane => sheet p.1 p.2) :=
  contDiff_snd.prodMk contDiff_normal_joint

theorem contDiff_normal (t : ℝ) : ContDiff ℝ ∞ (normal t) :=
  contDiff_normal_joint.comp (contDiff_const.prodMk contDiff_id)

theorem contDiff_sheet (t : ℝ) : ContDiff ℝ ∞ (sheet t) :=
  contDiff_id.prodMk (contDiff_normal t)

theorem hasFDerivAt_normal (t : ℝ) (z : Plane) :
    HasFDerivAt (normal t) (normalDerivative z) z := by
  have hr := (Complex.reCLM.hasFDerivAt (x := z)).mul
    (Complex.reCLM.hasFDerivAt (x := z))
  have h1 := Complex.ofRealCLM.hasFDerivAt.comp z (hr.sub_const t)
  have h2 := (Complex.ofRealCLM.hasFDerivAt.comp z
    (Complex.imCLM.hasFDerivAt (x := z))).mul_const Complex.I
  convert h1.add h2 using 1
  · funext v
    simp [normal, pow_two]
  · ext v
    simp [normalDerivative, NormalSectionLocalIndices.complexMul]
    ring

@[simp] theorem fderiv_normal (t : ℝ) (z : Plane) :
    fderiv ℝ (normal t) z = normalDerivative z := (hasFDerivAt_normal t z).fderiv

theorem hasFDerivAt_sheet (t : ℝ) (z : Plane) :
    HasFDerivAt (sheet t) ((ContinuousLinearMap.id ℝ Plane).prod (normalDerivative z)) z :=
  (hasFDerivAt_id z).prodMk (hasFDerivAt_normal t z)

@[simp] theorem fderiv_sheet (t : ℝ) (z : Plane) :
    fderiv ℝ (sheet t) z = (ContinuousLinearMap.id ℝ Plane).prod (normalDerivative z) :=
  (hasFDerivAt_sheet t z).fderiv

theorem injective_sheet_derivative (t : ℝ) (z : Plane) :
    Function.Injective (fderiv ℝ (sheet t) z) := by
  intro u v h
  simpa only [fderiv_sheet, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply] using
    congrArg Prod.fst h

theorem isImmersionAt_sheet (t : ℝ) (z : Plane) :
    _root_.Manifold.IsImmersionAt
      𝓘(ℝ, Plane) 𝓘(ℝ, Ambient) ∞ (sheet t) z := by
  apply DifferentialGeometry.Topology.Manifold.isImmersionAt_of_injective_mfderiv
    (by simp) (contDiff_sheet t).contMDiff z
  rw [mfderiv_eq_fderiv]
  exact (NormedSpace.fromTangentSpace (sheet t z)).symm.injective.comp
    ((injective_sheet_derivative t z).comp (NormedSpace.fromTangentSpace z).injective)

theorem isEmbedding_sheet (t : ℝ) : IsEmbedding (sheet t) :=
  isEmbedding_graph (contDiff_normal t).continuous

/-- All normal parameters are retained, on the whole ambient space. -/
def neighborhood (t : ℝ) : Ambient ≃ₜ Ambient where
  toFun p := (p.1, p.2 + normal t p.1)
  invFun p := (p.1, p.2 - normal t p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := continuous_fst.prodMk
    (continuous_snd.add ((contDiff_normal t).continuous.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk
    (continuous_snd.sub ((contDiff_normal t).continuous.comp continuous_fst))

@[simp] theorem neighborhood_zero_normal (t : ℝ) (z : Plane) :
    neighborhood t (z, 0) = sheet t z := by simp [neighborhood, sheet]

@[simp] theorem neighborhood_symm_sheet (t : ℝ) (z : Plane) :
    (neighborhood t).symm (sheet t z) = (z, 0) := by simp [neighborhood, sheet]

theorem normal_eq_zero_iff (t : ℝ) (z : Plane) :
    normal t z = 0 ↔ z.im = 0 ∧ z.re ^ 2 = t := by
  constructor
  · intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    norm_num [normal, pow_two] at hr hi
    exact ⟨hi, by nlinarith⟩
  · rintro ⟨hi, hr⟩
    simp [normal, hi, hr]

theorem sheet_eq_fixed_iff (t : ℝ) (z v : Plane) :
    sheet t z = leftBranch v ↔ z = v ∧ normal t z = 0 := by
  constructor
  · intro h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨rfl, h⟩
    exact Prod.ext rfl h

theorem disjoint_before (t : ℝ) (ht : t < 0) :
    Disjoint (range (sheet t)) (range (leftBranch : Plane → Ambient)) := by
  rw [disjoint_left]
  rintro _ ⟨z, rfl⟩ ⟨v, hv⟩
  have h := ((sheet_eq_fixed_iff t z v).mp hv.symm).2
  have he := (normal_eq_zero_iff t z).mp h
  nlinarith [sq_nonneg z.re]

/-- The complete fiber calculation, including both source parameters. -/
theorem sheet_eq_fixed_square_iff (s : ℝ) (z v : Plane) :
    sheet (s ^ 2) z = leftBranch v ↔
      (z = (s : Plane) ∧ v = (s : Plane)) ∨
      (z = (-s : Plane) ∧ v = (-s : Plane)) := by
  rw [sheet_eq_fixed_iff, normal_eq_zero_iff]
  constructor
  · rintro ⟨rfl, hi, hr⟩
    rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hr with h | h
    · left
      have hz : z = (s : Plane) := Complex.ext h (by simpa using hi)
      exact ⟨hz, hz⟩
    · right
      have hz : z = (-s : Plane) := Complex.ext h (by simpa using hi)
      exact ⟨hz, hz⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

/-- The actual ordered two-sheet derivative map. -/
def crossingFrame (t : ℝ) (z v : Plane) : Ambient →L[ℝ] Ambient :=
  (fderiv ℝ (sheet t) z).coprod (fderiv ℝ (leftBranch : Plane → Ambient) v)

theorem det_normalDerivative (z : Plane) :
    (normalDerivative z).toLinearMap.det = 2 * z.re := by
  have hm : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI
      (normalDerivative z).toLinearMap = (!![2 * z.re, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  rw [← LinearMap.det_toMatrix Complex.basisOneI, hm, Matrix.det_fin_two_of]
  ring

theorem det_crossingFrame (t : ℝ) (z v : Plane) :
    (crossingFrame t z v).toLinearMap.det = 2 * z.re := by
  have he : crossingFrame t z v = NormalSectionLocalIndices.graphFrame (normalDerivative z) := by
    simp [crossingFrame, fderiv_sheet, NormalSectionLocalIndices.graphFrame,
      ContinuousLinearMap.fderiv]
  rw [he, NormalSectionLocalIndices.det_graphFrame, det_normalDerivative]

theorem opposite_crossing_determinants (s : ℝ) :
    (crossingFrame (s ^ 2) (s : Plane) (s : Plane)).toLinearMap.det = 2 * s ∧
    (crossingFrame (s ^ 2) (-s : Plane) (-s : Plane)).toLinearMap.det = -(2 * s) := by
  simp [det_crossingFrame]

theorem bijective_crossingFrame {t : ℝ} {z v : Plane} (hz : z.re ≠ 0) :
    Function.Bijective (crossingFrame t z v) := by
  let h : IsUnit (crossingFrame t z v).toLinearMap.det :=
    isUnit_iff_ne_zero.mpr (by rw [det_crossingFrame]; exact mul_ne_zero (by norm_num) hz)
  have hb := (LinearMap.equivOfIsUnitDet h).bijective
  convert hb using 1
  funext p
  exact (LinearMap.equivOfIsUnitDet_apply h p).symm

end Poincare4D.CoreReembedding.FingerPair
