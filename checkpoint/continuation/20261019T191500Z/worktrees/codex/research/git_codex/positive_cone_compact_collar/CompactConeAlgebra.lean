import CompactConeFormula

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped NNReal
namespace Poincare4D.PositiveConeCompactCollar
open PositiveConeGauge PositiveRadialCompactCollar
variable {m : ℕ}

theorem parameters_compactForward (C : Config) (s : unitInterval) (w : Cone m) :
    parameters C (compactForward C s w)=parameters C w := by
  by_cases hw : w=0
  · simp [hw]
  · exact parameters_dilate C _ (scaleForward_pos C s w hw) w

theorem parameters_compactBackward (C : Config) (s : unitInterval) (w : Cone m) :
    parameters C (compactBackward C s w)=parameters C w := by
  by_cases hw : w=0
  · simp [hw]
  · exact parameters_dilate C _ (scaleBackward_pos C s w hw) w

theorem radius_compactForward (C : Config) (s : unitInterval) (w : Cone m) :
    radius (compactForward C s w)=isotopy (parameters C w) s (radius w) := by
  by_cases hw : w=0
  · simp [hw]
  · apply NNReal.eq
    rw [compactForward,radius_dilate _ (scaleForward_pos C s w hw).le,scaleForward]
    exact div_mul_cancel₀ _ (radius_pos w hw).ne'

theorem radius_compactBackward (C : Config) (s : unitInterval) (w : Cone m) :
    radius (compactBackward C s w)=(isotopy (parameters C w) s).symm (radius w) := by
  by_cases hw : w=0
  · simp [hw]
  · apply NNReal.eq
    rw [compactBackward,radius_dilate _ (scaleBackward_pos C s w hw).le,scaleBackward]
    exact div_mul_cancel₀ _ (radius_pos w hw).ne'

theorem compactBackward_forward (C : Config) (s : unitInterval) (w : Cone m) :
    compactBackward C s (compactForward C s w)=w := by
  by_cases hw : w=0
  · simp [hw]
  · unfold compactBackward scaleBackward
    rw [parameters_compactForward,radius_compactForward,Homeomorph.symm_apply_apply]
    unfold compactForward scaleForward
    rw [dilate_dilate]
    have hρ := (radius_pos w hw).ne'
    have hR := (isotopy_pos (parameters C w) s (radius w) (radius_pos w hw)).ne'
    have heq : (radius w:ℝ)/(isotopy (parameters C w) s (radius w):ℝ)*
        ((isotopy (parameters C w) s (radius w):ℝ)/(radius w:ℝ))=1 := by
      field_simp
    rw [heq,dilate_one]

theorem compactForward_backward (C : Config) (s : unitInterval) (w : Cone m) :
    compactForward C s (compactBackward C s w)=w := by
  by_cases hw : w=0
  · simp [hw]
  · unfold compactForward scaleForward
    rw [parameters_compactBackward,radius_compactBackward,Homeomorph.apply_symm_apply]
    unfold compactBackward scaleBackward
    rw [dilate_dilate]
    have hρ := (radius_pos w hw).ne'
    have hR := (isotopy_symm_pos (parameters C w) s (radius w) (radius_pos w hw)).ne'
    have heq : (radius w:ℝ)/((isotopy (parameters C w) s).symm (radius w):ℝ)*
        (((isotopy (parameters C w) s).symm (radius w):ℝ)/(radius w:ℝ))=1 := by
      field_simp
    rw [heq,dilate_one]

end Poincare4D.PositiveConeCompactCollar
