import H3OriginalCollarTangentQuotient
import RealLinearNormalForm
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (IPlane JFour)
open Poincare4D.WholeWhitneyCollar (Plane planeModel)
open Poincare4D.ActualFixedSheetTransverseStep (SphereModel)
open Poincare4D.ActualFramingCoordinateNaturality
open Poincare4D.ActualNativeWhitneyLensSeamCoordinates (seamTime)
open Poincare4D.H3.OriginalSheetPair (NativeChart ChartArc)
open Poincare4D.H3.OriginalCorner
open Poincare4D.Section10Skeleton (Sphere2)

namespace Poincare4D.H3.OriginalNativeLens

def outwardTimeSign (rev : Bool) : ℝ := if rev then -1 else 1

theorem lower_corner_source_chart_exact
    {χ : NativeChart} {p q : Sphere2} {u v : ℂ} {A : ChartArc χ p q u v} {rev : Bool}
    (N : SourceGerm A rev) :
    χ.e ∘ N.chart = sourceMap A.curve rev := by
  funext z
  change χ.e (N.chart z) = _
  rw [N.formula]
  change χ.e (χ.e.symm (sourceMap A.curve rev z)) = _
  exact χ.e.right_inv (χ.target_eq ▸ mem_univ _)

theorem sourceMap_at_real_derivative (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (rev : Bool) (s : ℝ) :
    let D := fderiv ℝ (sourceMap γ rev) (s : ℂ)
    D 1 = outwardTimeSign rev • fderiv ℝ γ (outward rev s) 1 ∧
    D Complex.I = Complex.I * velocity γ rev := by
  let v := deriv (γ ∘ outward rev) s
  have hComp : ContDiff ℝ ∞ (γ ∘ outward rev) := hγ.comp (outward_smooth rev)
  have hγ' : HasDerivAt (γ ∘ outward rev) v ((s : ℂ).re) := by
    simpa only [Complex.ofReal_re] using (hComp.differentiable (by simp) s).hasDerivAt
  have h := (hγ'.hasFDerivAt.comp (s : ℂ) Complex.reCLM.hasFDerivAt).add
    ((Complex.imCLM.hasFDerivAt (x := (s : ℂ))).smul_const (Complex.I * velocity γ rev))
  have hCol (z : ℂ) : fderiv ℝ (sourceMap γ rev) (s : ℂ) z =
      z.re • v + z.im • (Complex.I * velocity γ rev) := by
    exact DFunLike.congr_fun h.fderiv z
  have hv : v = outwardTimeSign rev • fderiv ℝ γ (outward rev s) 1 := by
    cases rev
    · change deriv γ s = (1 : ℝ) • fderiv ℝ γ s 1
      rw [one_smul]
      rfl
    · change deriv (fun t : ℝ => γ (1-t)) s = -1 • deriv γ (1-s)
      rw [Poincare4D.H3.OriginalMiddleEdge.reverse_deriv hγ s]
      simp
  constructor
  · rw [hCol, hv]
    simp
  · rw [hCol]
    simp

/-- Axis nondegeneracy comes from the actual ambient corner charts. No
linearization of the original curved source is used. -/
theorem sourceMap_derivative_from_corner_axis
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X] {e : LevelChart (S := X)} {d a : ℂ → X} {q : X}
    (M : CornerChart e d a q) (f : ℂ → X) (γ : ℝ → ℂ) (rev : Bool)
    (hγ : ContDiff ℝ ∞ γ) (hRead : d = f ∘ sourceMap γ rev)
    {s : ℝ} (hs : (s : ℂ) ∈ ball (0 : ℂ) M.radius)
    (hf : MDifferentiableAt IPlane JFour f (sourceMap γ rev (s : ℂ))) :
    Injective (fderiv ℝ (sourceMap γ rev) (s : ℂ)) ∧
    ∀ w : ℂ, mfderiv IFour JFour M.chart ((s : ℂ),0) (w,0) =
      mfderiv IPlane JFour f (sourceMap γ rev (s : ℂ)) (fderiv ℝ (sourceMap γ rev) (s : ℂ) w) := by
  let x : ℂ := s
  let hor : ℂ →L[ℝ] Four := (ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℂ)
  have hC : hor x ∈ M.chart.source := M.square_mem x hs 0 (mem_ball_self M.radius_pos)
  have hChart := M.chart.mdifferentiableAt (by simp) hC
  have hHor : HasMFDerivAt IPlane IFour hor x hor := hor.hasFDerivAt.hasMFDerivAt
  have hT : HasMFDerivAt IPlane IPlane (sourceMap γ rev) x
      (fderiv ℝ (sourceMap γ rev) x) :=
    ((sourceMap_smooth γ hγ rev).differentiable (by simp) x).hasFDerivAt.hasMFDerivAt
  have hEq : (M.chart ∘ hor) =ᶠ[𝓝 x] f ∘ sourceMap γ rev := by
    filter_upwards [isOpen_ball.mem_nhds hs] with z hz
    change M.chart (z,0) = (f ∘ sourceMap γ rev) z
    rw [M.desc_axis z hz, hRead]
  have hDer : mfderiv IPlane JFour (M.chart ∘ hor) x =
      mfderiv IPlane JFour (f ∘ sourceMap γ rev) x := hEq.mfderiv_eq
  rw [mfderiv_comp x hChart hHor.mdifferentiableAt, hHor.mfderiv,
    mfderiv_comp x hf hT.mdifferentiableAt, hT.mfderiv] at hDer
  have hInj : Injective (mfderiv IFour JFour M.chart (hor x)) :=
    ((M.chart.isLocalDiffeomorphAt IFour JFour ∞ hC).isInvertible_mfderiv (by simp)).injective
  have hApply (w : ℂ) : mfderiv IFour JFour M.chart (hor x) (w,0) =
      mfderiv IPlane JFour f (sourceMap γ rev x) (fderiv ℝ (sourceMap γ rev) x w) :=
    DFunLike.congr_fun hDer w
  refine ⟨?_,hApply⟩
  intro u v hv
  exact congrArg Prod.fst (hInj ((hApply u).trans
    ((congrArg (mfderiv IPlane JFour f (sourceMap γ rev x)) hv).trans (hApply v).symm)))

/-- A continuous determinant cannot change sign on the admitted real axis.
The starting sign is the square of the exact native endpoint velocity. -/
theorem lower_source_transition_positive
    {χ : NativeChart} {p q : Sphere2} {u v : ℂ} {A : ChartArc χ p q u v} {rev : Bool}
    (N : SourceGerm A rev) {b : ℝ}
    (hInj : ∀ s ∈ Icc (0 : ℝ) b, Injective (fderiv ℝ (sourceMap A.curve rev) (s : ℂ))) :
    ∀ s ∈ Icc (0 : ℝ) b,
      0 < realDet (fderiv ℝ (χ.e ∘ N.chart) (s : ℂ)) := by
  rw [lower_corner_source_chart_exact N]
  let D := fun s : ℝ => fderiv ℝ (sourceMap A.curve rev) (s : ℂ)
  have hD : Continuous D :=
    ((sourceMap_smooth _ (curve_smooth A) rev).continuous_fderiv (by simp)).comp Complex.continuous_ofReal
  have hFormula (L : ℂ →L[ℝ] ℂ) : realDet L =
      (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im := by
    change LinearMap.det L.toLinearMap = _
    rw [← LinearMap.det_toMatrix Complex.basisOneI L.toLinearMap, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI,Complex.coe_basisOneI_repr]
  have hCont : Continuous (fun s => realDet (D s)) := by
    simp only [hFormula]
    have hI := hD.clm_apply (continuous_const (y := Complex.I))
    have h1 := hD.clm_apply (continuous_const (y := (1 : ℂ)))
    exact ((Complex.continuous_re.comp h1).mul (Complex.continuous_im.comp hI)).sub
      ((Complex.continuous_re.comp hI).mul (Complex.continuous_im.comp h1))
  have hNZ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) b) : realDet (D s) ≠ 0 := by
    let E := LinearEquiv.ofInjectiveEndo (D s).toLinearMap (hInj s hs)
    exact real_det_ne_zero E.toContinuousLinearEquiv
  have h0 : 0 < realDet (D 0) := by
    change 0 < realDet (fderiv ℝ (sourceMap A.curve rev) ((0 : ℝ) : ℂ))
    rw [Complex.ofReal_zero, N.derivative_eq.fderiv]
    exact sourceGerm_det_pos N
  intro s hs
  by_contra! h
  obtain ⟨x,hx,hzero⟩ := intermediate_value_Icc' hs.1 hCont.continuousOn
    (show 0 ∈ Icc (realDet (D s)) (realDet (D 0)) from ⟨h,h0.le⟩)
  exact hNZ x ⟨hx.1,hx.2.trans hs.2⟩ hzero

/-- The lower coefficient uses the unreversed middle parameter. Its sign
therefore includes the actual endpoint reversal. -/
theorem sourceMap_lower_scalar_sign (γ : ℝ → ℂ) (hγ : ContDiff ℝ ∞ γ)
    (rev : Bool) (s : ℝ)
    (hD : Injective (fderiv ℝ (sourceMap γ rev) (s : ℂ)))
    (hPos : 0 < realDet (fderiv ℝ (sourceMap γ rev) (s : ℂ))) :
    let v := fderiv ℝ γ (outward rev s) 1
    let w := fderiv ℝ (sourceMap γ rev) (s : ℂ) Complex.I
    0 < outwardTimeSign rev * (w / v).im := by
  let D := fderiv ℝ (sourceMap γ rev) (s : ℂ)
  let E := (LinearEquiv.ofInjectiveEndo D.toLinearMap hD).toContinuousLinearEquiv
  have hE : E.toContinuousLinearMap = D := rfl
  have hPosE : 0 < LinearMap.det E.toLinearEquiv.toLinearMap := hPos
  have hSign := (determinant_positive_iff_imag_positive E).mp hPosE
  change 0 < (D Complex.I / D 1).im at hSign
  have hFirst := (sourceMap_at_real_derivative γ hγ rev s).1
  change D 1 = _ at hFirst
  rw [hFirst] at hSign
  cases rev
  · simpa only [outwardTimeSign, Bool.false_eq_true, ite_false, one_smul,one_mul] using hSign
  · simpa only [outwardTimeSign, ite_true, neg_smul,one_smul,div_neg,Complex.neg_im,
      neg_mul,one_mul] using hSign

end Poincare4D.H3.OriginalNativeLens
