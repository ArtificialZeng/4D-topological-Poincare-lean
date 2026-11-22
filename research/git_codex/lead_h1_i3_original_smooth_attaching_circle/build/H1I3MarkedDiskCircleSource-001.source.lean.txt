import H1I3MarkedCircleReads
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3AttachingCircle
open I3Middle I3NativePeriodic

/-- The real quotient chart and the native complex unit-circle atlas agree
under the ordinary one-period angular parametrization. -/
def standardCircleParam :
    Diffeomorph 𝓘(ℝ,ℝ) (𝓡 1) Circle1 Circle ∞ where
  toEquiv := (AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero).toEquiv
  contMDiff_toFun := by
    apply AddCircle.isLocalDiffeomorph_coe.contMDiff_of_comp_of_surjective QuotientAddGroup.mk_surjective
    have h (t : ℝ) : AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero (t : Circle1) =
        Circle.exp (2*Real.pi*t) := by
      rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
      congr 1
      ring
    exact (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff).congr h
  contMDiff_invFun := by
    have h : ContMDiff (𝓡 1) (𝓡 1) ∞
        ((AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero).symm : Circle → Circle1) :=
      DifferentialGeometry.Manifold.contMDiff_homeomorphChartedSpace (𝓡 1)
        (AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero).symm
    exact (DifferentialGeometry.Manifold.contMDiff_chartedSpaceTransHomeomorph_iff
      (I := 𝓡 1) (J := 𝓘(ℝ,ℝ)) AddCircle.euclideanSpaceFinOneHomeomorphReal
      AddCircle.euclideanSpaceFinOneContinuousLinearEquivReal (fun _ => rfl) (I₀ := 𝓡 1)).mpr h

def rotateHalf : Diffeomorph (𝓡 1) (𝓡 1) Circle Circle ∞ where
  toEquiv := ⟨fun z => -z,fun z => -z,neg_neg,neg_neg⟩
  contMDiff_toFun := by
    change ContMDiff (𝓡 1) (𝓡 1) ∞ (fun z : Circle => -z)
    simpa only [neg_one_mul] using
      (contMDiff_mul_left (I := 𝓡 1) (n := ∞) (a := (-1:Circle)))
  contMDiff_invFun := by
    change ContMDiff (𝓡 1) (𝓡 1) ∞ (fun z : Circle => -z)
    simpa only [neg_one_mul] using
      (contMDiff_mul_left (I := 𝓡 1) (n := ∞) (a := (-1:Circle)))

/-- Phase zero marks -1. Positive phase traverses the lower disk
semicircle first, as required by the original disk source. -/
def markedCircleParam : Diffeomorph 𝓘(ℝ,ℝ) (𝓡 1) Circle1 Circle ∞ :=
  standardCircleParam.trans rotateHalf

theorem markedCircleParam_phase (t : ℝ) :
    (markedCircleParam (circleParam t) : ℂ) = -Complex.exp ((2*Real.pi*t:ℝ)*Complex.I) := by
  have h : standardCircleParam (circleParam t) = Circle.exp (2*Real.pi*t) := by
    change AddCircle.homeomorphCircle (T := (1:ℝ)) one_ne_zero (t : Circle1) = _
    rw [AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk]
    congr 1
    ring
  change ((-(standardCircleParam (circleParam t)) : Circle) : ℂ) = _
  rw [h,Circle.coe_neg,Circle.coe_exp]

theorem markedCircleParam_zero : markedCircleParam (circleParam 0) = (-1:Circle) := by
  apply Circle.ext
  rw [markedCircleParam_phase]
  simp

theorem markedCircleParam_half : markedCircleParam (circleParam (1/2)) = (1:Circle) := by
  apply Circle.ext
  rw [markedCircleParam_phase,show (2*Real.pi*(1/2):ℝ) = Real.pi by ring,Complex.exp_mul_I]
  simp

/-- Convert the frozen horizontal semicircle parameter to oriented angle.
Only the continuous monotone boundary transport is needed at the tips. -/
def longitude (t : I) : I :=
  ⟨Real.arccos (1-2*(t:ℝ))/Real.pi,
    ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
      (div_le_iff₀ Real.pi_pos).mpr (by simpa using Real.arccos_le_pi (1-2*(t:ℝ)))⟩⟩

theorem longitude_continuous : Continuous longitude := by
  apply Continuous.subtype_mk
  exact (Real.continuous_arccos.comp (continuous_const.sub (continuous_const.mul
    continuous_subtype_val))).div_const _

theorem longitude_strictMono : StrictMono longitude := by
  intro t u h
  change (t:ℝ) < (u:ℝ) at h
  exact div_lt_div_of_pos_right (Real.arccos_lt_arccos
    (by linarith [u.property.2]) (by linarith) (by linarith [t.property.1])) Real.pi_pos

theorem longitude_surjective : Surjective longitude := by
  intro t
  let x := Real.pi*(t:ℝ)
  have hx₀ : 0 ≤ x := mul_nonneg Real.pi_pos.le t.property.1
  have hx₁ : x ≤ Real.pi := by simpa [x] using mul_le_mul_of_nonneg_left t.property.2 Real.pi_pos.le
  let u : I := ⟨(1-Real.cos x)/2,⟨by linarith [Real.cos_le_one x],by linarith [Real.neg_one_le_cos x]⟩⟩
  refine ⟨u,Subtype.ext ?_⟩
  change Real.arccos (1-2*((1-Real.cos x)/2))/Real.pi = (t:ℝ)
  rw [show 1-2*((1-Real.cos x)/2) = Real.cos x by ring,Real.arccos_cos hx₀ hx₁]
  dsimp [x]
  field_simp [Real.pi_ne_zero]

theorem longitude_zero : longitude 0 = 0 := by
  apply Subtype.ext
  change Real.arccos (1-2*(0:ℝ))/Real.pi = 0
  norm_num

theorem longitude_one : longitude 1 = 1 := by
  apply Subtype.ext
  change Real.arccos (1-2*(1:ℝ))/Real.pi = 1
  rw [show (1-2*(1:ℝ)) = -1 by norm_num,Real.arccos_neg_one,div_self Real.pi_ne_zero]

def diskLowerSource (t : I) : Circle := markedCircleParam (lowerMark (longitude t))
def diskUpperSource (t : I) : Circle := markedCircleParam (upperMark (longitude t))

theorem lower_angle (t : I) :
    2*Real.pi*lowerPhase (longitude t) = Real.arccos (1-2*(t:ℝ)) := by
  unfold lowerPhase longitude
  dsimp only
  field_simp [Real.pi_ne_zero]

theorem upper_angle (t : I) :
    2*Real.pi*upperPhase (longitude t) = 2*Real.pi-Real.arccos (1-2*(t:ℝ)) := by
  unfold upperPhase longitude
  dsimp only
  field_simp [Real.pi_ne_zero]

theorem diskLowerSource_exact (t : I) :
    (diskLowerSource t:ℂ) = (I3DiskSource.lowerSemicircle t:ℂ) := by
  change (markedCircleParam (circleParam (lowerPhase (longitude t))):ℂ) = _
  rw [markedCircleParam_phase,lower_angle,I3DiskSource.lowerSemicircle_coe]
  have hcos : Real.cos (Real.arccos (1-2*(t:ℝ))) = 1-2*(t:ℝ) :=
    Real.cos_arccos (by linarith [t.property.2]) (by linarith [t.property.1])
  apply Complex.ext
  · rw [Complex.neg_re,Complex.exp_ofReal_mul_I_re,hcos]
    change -(1-2*(t:ℝ)) = 2*(t:ℝ)-1
    ring
  · rw [Complex.neg_im,Complex.exp_ofReal_mul_I_im,Real.sin_arccos]
    change -Real.sqrt (1-(1-2*(t:ℝ))^2) = -Real.sqrt (1-(2*(t:ℝ)-1)^2)
    congr 2
    ring

theorem diskUpperSource_exact (t : I) :
    (diskUpperSource t:ℂ) = (I3DiskSource.upperSemicircle t:ℂ) := by
  change (markedCircleParam (circleParam (upperPhase (longitude t))):ℂ) = _
  rw [markedCircleParam_phase,upper_angle,I3DiskSource.upperSemicircle_coe]
  have hcos : Real.cos (Real.arccos (1-2*(t:ℝ))) = 1-2*(t:ℝ) :=
    Real.cos_arccos (by linarith [t.property.2]) (by linarith [t.property.1])
  apply Complex.ext
  · rw [Complex.neg_re,Complex.exp_ofReal_mul_I_re,Real.cos_sub,Real.cos_two_pi,
      Real.sin_two_pi,one_mul,zero_mul,add_zero,hcos]
    change -(1-2*(t:ℝ)) = 2*(t:ℝ)-1
    ring
  · rw [Complex.neg_im,Complex.exp_ofReal_mul_I_im,Real.sin_sub,Real.sin_two_pi,
      Real.cos_two_pi,zero_mul,one_mul,zero_sub,neg_neg,Real.sin_arccos]
    change Real.sqrt (1-(1-2*(t:ℝ))^2) = Real.sqrt (1-(2*(t:ℝ)-1)^2)
    congr 1
    ring

end Poincare4D.H1.Handle.I3AttachingCircle
