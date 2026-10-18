import FamilyPreClearingCapture
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! A concrete witness for the original Whitney boundary-band input.
The disk interior is already clean in this example; this does not test
deletion of a nonempty set of interior intersections. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Poincare4D.WhitneyBandNonvacuity

open Set Filter Metric Topology Function
open CleanArcRealization WhitneyBoundaryRealization WhitneyFillingPosition
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

def bump : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩

def rho (t : ℝ) : ℝ := (1 - bump t) * t ^ 2

def sigma (z : ℂ) : FourSpace := (z, 0)

def chi (z : ℂ) : FourSpace := ((z.re : ℂ), z.im • Complex.I)

def surface (z : ℂ) : FourSpace :=
  (UpperArc.circle z.re, (z.im : ℂ) + Complex.I * (rho z.re : ℂ))

private def sigmaL : ℂ →L[ℝ] FourSpace :=
  (ContinuousLinearMap.id ℝ ℂ).prod (0 : ℂ →L[ℝ] ℂ)

private def chiL : ℂ →L[ℝ] FourSpace :=
  (Complex.ofRealCLM.comp Complex.reCLM).prod
    (Complex.imCLM.smulRight Complex.I)

theorem smooth_rho : ContDiff ℝ ∞ rho :=
  (contDiff_const.sub bump.contDiff).mul (contDiff_id.pow 2)

theorem rho_eq_zero {t : ℝ} (ht : |t| ≤ 2) : rho t = 0 := by
  have hb : bump t = 1 := bump.one_of_mem_closedBall (by
    simpa only [mem_closedBall_zero_iff, Real.norm_eq_abs, bump] using ht)
  simp [rho, hb]

theorem rho_eq_square {t : ℝ} (ht : 3 ≤ |t|) : rho t = t ^ 2 := by
  have hb : bump t = 0 := bump.zero_of_le_dist (by
    simpa only [dist_zero_right, Real.norm_eq_abs, bump] using ht)
  simp [rho, hb]

theorem smooth_sigma : ContDiff ℝ ∞ sigma := sigmaL.contDiff

theorem smooth_chi : ContDiff ℝ ∞ chi := chiL.contDiff

theorem smooth_surface : ContDiff ℝ ∞ surface :=
  (UpperArc.contDiff_circle.comp Complex.reCLM.contDiff).prodMk
    ((Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (smooth_rho.comp Complex.reCLM.contDiff))))

private theorem fderiv_sigma (z : ℂ) : fderiv ℝ sigma z = sigmaL :=
  sigmaL.hasFDerivAt.fderiv

private theorem fderiv_chi (z : ℂ) : fderiv ℝ chi z = chiL :=
  chiL.hasFDerivAt.fderiv

private theorem sigmaL_apply (z : ℂ) : sigmaL z = (z, 0) := rfl

private theorem chiL_apply (z : ℂ) : chiL z = ((z.re : ℂ), z.im • Complex.I) := rfl

private theorem surface_I (t : ℝ) : fderiv ℝ surface (t : ℂ) Complex.I = (0, 1) := by
  have hfirst := (UpperArc.contDiff_circle.differentiable (by simp) t).hasFDerivAt.comp
    (t : ℂ) Complex.reCLM.hasFDerivAt
  have hr := (smooth_rho.differentiable (by simp) t).hasFDerivAt.comp
    (t : ℂ) Complex.reCLM.hasFDerivAt
  have hsecond := (Complex.ofRealCLM.hasFDerivAt.comp (t : ℂ)
    Complex.imCLM.hasFDerivAt).add
    ((Complex.ofRealCLM.hasFDerivAt.comp (t : ℂ) hr).const_mul Complex.I)
  have h := hfirst.prodMk hsecond
  have he : fderiv ℝ surface (t : ℂ) = _ := h.fderiv
  rw [he]
  simp

private theorem four_repr (p : FourSpace) (i : Fin 4) :
    fourBasis.repr p i = ![p.1.re, p.1.im, p.2.re, p.2.im] i := by
  fin_cases i <;> rfl

private theorem volume_positive (t : ℝ) :
    volumeCovector (boundaryColumns sigma chi t)
      (fderiv ℝ surface (t : ℂ) Complex.I) = 1 := by
  rw [surface_I]
  simp only [boundaryColumns, fderiv_sigma, fderiv_chi, sigmaL_apply, chiL_apply]
  rw [volumeCovector_apply, Module.Basis.det_apply]
  simp only [Complex.I_re, Complex.I_im, Complex.ofReal_zero, one_smul]
  change (fourBasis.toMatrix ![(0, 1), (1, 0), (Complex.I, 0), (0, Complex.I)]).det = 1
  have hm : fourBasis.toMatrix ![(0, 1), (1, 0), (Complex.I, 0), (0, Complex.I)] =
      !![0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, 0; 0, 0, 0, 1] := by
    ext i j
    rw [Module.Basis.toMatrix_apply, four_repr]
    fin_cases i <;> fin_cases j <;> norm_num
  rw [hm, Matrix.det_succ_row_zero]
  norm_num [Matrix.det_fin_three, Fin.sum_univ_succ]
  rfl

theorem surface_injective : Injective surface := by
  intro x y h
  have hre : x.re = y.re := UpperArc.circle_injective (congrArg Prod.fst h)
  have him := congrArg (fun p : FourSpace => p.2.re) h
  simp only [surface, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_self,
    add_zero] at him
  exact Complex.ext hre him

theorem surface_norm_control (z : ℂ) : ‖z‖ ≤ 3 + 2 * ‖surface z‖ := by
  have hsnd : ‖(surface z).2‖ ≤ ‖surface z‖ := norm_snd_le _
  have him : |z.im| ≤ ‖surface z‖ := by
    have h := Complex.abs_re_le_norm (surface z).2
    simp only [surface, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero,
      sub_self, add_zero] at h
    exact h.trans hsnd
  have hre : |z.re| ≤ 3 + ‖surface z‖ := by
    by_cases ht : |z.re| ≤ 3
    · linarith [norm_nonneg (surface z)]
    · have hr := rho_eq_square (le_of_not_ge ht)
      have he : (surface z).2.im = rho z.re := by simp [surface]
      have h : |rho z.re| ≤ ‖surface z‖ := by
        simpa only [he] using (Complex.abs_im_le_norm (surface z).2).trans hsnd
      rw [hr, abs_of_nonneg (sq_nonneg z.re)] at h
      have hsq : |z.re| ^ 2 = z.re ^ 2 := sq_abs _
      have ht' : 3 < |z.re| := lt_of_not_ge ht
      nlinarith [norm_nonneg (surface z)]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (by linarith)

theorem proper_surface : IsProperMap surface := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨smooth_surface.continuous, ?_⟩
  intro K hK
  obtain ⟨C, hC⟩ := hK.bddAbove_image continuous_norm.continuousOn
  apply (isCompact_closedBall (0 : ℂ) (3 + 2 * C)).of_isClosed_subset
    (hK.isClosed.preimage smooth_surface.continuous)
  intro z hz
  exact mem_closedBall_zero_iff.mpr ((surface_norm_control z).trans (by
    linarith [hC (mem_image_of_mem (fun v : FourSpace => ‖v‖) hz)]))

private theorem independent_three (A : ℂ →L[ℝ] ℂ) (hA : Injective A)
    (c : ℂ) (hc : c ≠ 0) :
    LinearIndependent ℝ ![(A 1, 0), (A Complex.I, 0), (0, c)] := by
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  have hfirst := congrArg Prod.fst ha
  have hsecond := congrArg Prod.snd ha
  simp [Fin.sum_univ_succ] at hfirst hsecond
  have hz : A ((a 0) • (1 : ℂ) + (a 1) • Complex.I) = 0 := by
    change (a 0) • A 1 + (a 1) • A Complex.I = 0 at hfirst
    rw [map_add, map_smul, map_smul]
    exact hfirst
  have hz' := hA (hz.trans (map_zero A).symm)
  have hzero : a 0 = 0 := by
    have hh := congrArg Complex.re hz'
    simpa using hh
  have hone : a 1 = 0 := by
    have hh := congrArg Complex.im hz'
    simpa using hh
  have htwo : a 2 = 0 := hsecond.resolve_right hc
  fin_cases j
  · exact hzero
  · exact hone
  · exact htwo

theorem moving_clean (t : ℝ) : LinearIndependent ℝ (boundaryColumns sigma chi t) := by
  simpa [boundaryColumns, fderiv_sigma, fderiv_chi, sigmaL_apply, chiL_apply] using
    independent_three (ContinuousLinearMap.id ℝ ℂ) (fun _ _ h => h)
      Complex.I Complex.I_ne_zero

theorem stationary_clean (t : ℝ) :
    LinearIndependent ℝ (boundaryColumns (sigma ∘ UpperArc.radial) surface t) := by
  have hder : fderiv ℝ (sigma ∘ UpperArc.radial) (t : ℂ) =
      sigmaL.comp (UpperArc.derivative t) :=
    (sigmaL.hasFDerivAt.comp (t : ℂ) (UpperArc.hasFDerivAt_radial t)).fderiv
  simp only [boundaryColumns, hder, surface_I, ContinuousLinearMap.comp_apply,
    sigmaL_apply]
  exact independent_three (UpperArc.derivative t) (UpperArc.derivative_injective t)
    1 one_ne_zero

theorem surface_derivative_injective (z : ℂ) : Injective (fderiv ℝ surface z) := by
  have hfirst := (UpperArc.hasDerivAt_circle z.re).hasFDerivAt.comp z
    Complex.reCLM.hasFDerivAt
  have hr := (smooth_rho.differentiable (by simp) z.re).hasFDerivAt.comp z
    Complex.reCLM.hasFDerivAt
  have hsecond := (Complex.ofRealCLM.hasFDerivAt.comp z
    Complex.imCLM.hasFDerivAt).add
    ((Complex.ofRealCLM.hasFDerivAt.comp z hr).const_mul Complex.I)
  have h := hfirst.prodMk hsecond
  have he : fderiv ℝ surface z = _ := h.fderiv
  rw [he]
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have ha := congrArg Prod.fst hv
  have hb := congrArg (fun p : FourSpace => p.2.re) hv
  simp at ha hb
  have hvel : UpperArc.velocity z.re ≠ 0 := by
    intro hvzero
    have hh : UpperArc.derivative z.re 1 = UpperArc.derivative z.re 0 := by
      simp [UpperArc.derivative, hvzero]
    have hh' := UpperArc.derivative_injective z.re hh
    exact one_ne_zero hh'
  have hre : v.re = 0 := ha.resolve_right hvel
  exact Complex.ext hre hb

/-- The complete original raw band input is realized, with no desired
clearing or endpoint chart among the inputs. -/
def bandData : PreClearingBandData 𝓘(ℝ,ℂ) surface sigma where
  closedMap := proper_surface.isClosedMap
  a := (Diffeomorph.refl 𝓘(ℝ,ℂ) ℂ ∞).toPartialDiffeomorph
  χ := chi
  S := surface
  smoothχ := smooth_chi
  smoothS := smooth_surface
  movingClean := fun t _ => moving_clean t
  stationaryClean := fun t _ => stationary_clean t
  cornerMinus := by
    have h : volumeCovector (boundaryColumns sigma chi (-1))
        (fderiv ℝ surface (-1 : ℂ) Complex.I) = 1 := by
      simpa only [Complex.ofReal_neg, Complex.ofReal_one] using volume_positive (-1)
    rw [h]
    norm_num
  cornerPlus := by
    have h : volumeCovector (boundaryColumns sigma chi 1)
        (fderiv ℝ surface (1 : ℂ) Complex.I) = 1 := by
      simpa only [Complex.ofReal_one] using volume_positive 1
    rw [h]
    norm_num
  target := fun _ _ => mem_univ _
  formula := fun _ _ => rfl
  J := Ioo (-2 : ℝ) 2
  openJ := isOpen_Ioo
  intervalJ := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  shared := by
    intro t ht
    have hr : rho t = 0 := rho_eq_zero (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
    simp [surface, sigma, hr]
  fullFiber := by
    intro t _ x hx
    have hre : x.re = t := UpperArc.circle_injective (congrArg Prod.fst hx)
    have him := congrArg (fun p : FourSpace => p.2.re) hx
    simp [surface, sigma] at him
    refine ⟨mem_univ _, ?_⟩
    change x = (t : ℂ)
    exact Complex.ext hre (by simpa using him)
  diameterAvoid := by
    intro t ht
    rintro ⟨z, hz⟩
    have hn := congrArg norm (congrArg Prod.fst hz)
    simp only [surface, sigma, UpperArc.norm_circle, Complex.norm_real,
      Real.norm_eq_abs] at hn
    have habs : |t| < 1 := abs_lt.mpr ⟨ht.1, ht.2⟩
    linarith

theorem bandData_nonempty : Nonempty (PreClearingBandData 𝓘(ℝ,ℂ) surface sigma) :=
  ⟨bandData⟩

theorem surface_closedEmbedding : IsClosedEmbedding surface :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap smooth_surface.continuous
    surface_injective proper_surface.isClosedMap

/-- This nonvacuity witness has an already clean disk interior. -/
theorem disk_interior_clean : Disjoint (sigma '' ball (0 : ℂ) 1) (range surface) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨z, hz, rfl⟩ ⟨x, hx⟩
  have hn := congrArg norm (congrArg Prod.fst hx)
  simp only [surface, sigma, UpperArc.norm_circle] at hn
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  linarith

end Poincare4D.WhitneyBandNonvacuity
