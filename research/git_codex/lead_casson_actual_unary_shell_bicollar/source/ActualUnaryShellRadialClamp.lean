import ActualUnaryShellOpenCover

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology Metric Function
open scoped unitInterval
open ActualDesignDatum (PrototypeAmbient)

def rawPositiveRadius : Set PrototypeAmbient := {p | 0 < ‖p.2‖}

/-- Interpolate the radial coordinate to the original full rim, preserving
the angular source coordinate and the prescribed normal direction. -/
def rawInterpolateToRim (s : unitInterval) (p : PrototypeAmbient) : PrototypeAmbient :=
  (p.1,((1-(s:ℝ))+(s:ℝ)*(2 / ‖p.2‖)) • p.2)

theorem continuous_rawInterpolateToRim :
    Continuous (fun z : unitInterval × rawPositiveRadius => rawInterpolateToRim z.1 z.2.val) := by
  let p : unitInterval × rawPositiveRadius → PrototypeAmbient := fun z => z.2.val
  have hp : Continuous p := continuous_subtype_val.comp continuous_snd
  have hρ := (continuous_snd.comp hp).norm
  have hs : Continuous (fun z : unitInterval × rawPositiveRadius => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hd : Continuous (fun z : unitInterval × rawPositiveRadius => 2 / ‖(p z).2‖) :=
    continuous_const.div hρ (fun z => (show 0 < ‖(p z).2‖ from z.2.property).ne')
  exact (continuous_fst.comp hp).prodMk (((continuous_const.sub hs).add (hs.mul hd)).smul
    (continuous_snd.comp hp))

@[simp] theorem rawInterpolateToRim_zero (p : PrototypeAmbient) : rawInterpolateToRim 0 p = p := by
  simp [rawInterpolateToRim]

theorem rawInterpolateToRim_fixed (s : unitInterval) (p : PrototypeAmbient) (h : ‖p.2‖ = 2) :
    rawInterpolateToRim s p = p := by
  refine Prod.ext ?_ ?_
  · rfl
  · have hcoef : (1-(s:ℝ))+(s:ℝ)*(2 / ‖p.2‖) = 1 := by
      rw [h]
      ring
    change ((1-(s:ℝ))+(s:ℝ)*(2 / ‖p.2‖)) • p.2 = p.2
    rw [hcoef,one_smul]

theorem norm_rawInterpolateToRim (s : unitInterval) (p : PrototypeAmbient)
    (h : 0 < ‖p.2‖) :
    ‖(rawInterpolateToRim s p).2‖ = (1-(s:ℝ))*‖p.2‖ + (s:ℝ)*2 := by
  have h₁ : 0 ≤ 1-(s:ℝ) := sub_nonneg.mpr s.property.2
  have h₂ : 0 ≤ (s:ℝ)*(2 / ‖p.2‖) :=
    mul_nonneg s.property.1 (div_nonneg (by norm_num) h.le)
  change ‖((1-(s:ℝ))+(s:ℝ)*(2 / ‖p.2‖)) • p.2‖ = _
  rw [norm_smul,Real.norm_of_nonneg (add_nonneg h₁ h₂),add_mul,mul_assoc,div_mul_cancel₀ _ h.ne']

theorem rawInterpolateToRim_radius_between (s : unitInterval) (p : PrototypeAmbient)
    (h : 0 < ‖p.2‖) :
    min ‖p.2‖ 2 ≤ ‖(rawInterpolateToRim s p).2‖ ∧
      ‖(rawInterpolateToRim s p).2‖ ≤ max ‖p.2‖ 2 := by
  rw [norm_rawInterpolateToRim s p h]
  have hs0 := s.property.1
  have hs1 : 0 ≤ 1-(s:ℝ) := sub_nonneg.mpr s.property.2
  constructor
  · nlinarith [mul_nonneg hs1 (sub_nonneg.mpr (min_le_left ‖p.2‖ 2)),
      mul_nonneg hs0 (sub_nonneg.mpr (min_le_right ‖p.2‖ 2))]
  · nlinarith [mul_nonneg hs1 (sub_nonneg.mpr (le_max_left ‖p.2‖ 2)),
      mul_nonneg hs0 (sub_nonneg.mpr (le_max_right ‖p.2‖ 2))]

theorem rawInterpolateToRim_terminal (p : PrototypeAmbient) (h : 0 < ‖p.2‖) :
    ‖(rawInterpolateToRim 1 p).2‖ = 2 := by
  rw [norm_rawInterpolateToRim 1 p h]
  norm_num

/-- The right enlargement fixes the entire child disk and clamps its
outer collar towards the original rim, including at the zero section. -/
def rawRightClamp (s : unitInterval) (p : PrototypeAmbient) : PrototypeAmbient :=
  (p.1,((1-(s:ℝ))+(s:ℝ)*(2 / max 2 ‖p.2‖)) • p.2)

theorem continuous_rawRightClamp :
    Continuous (fun z : unitInterval × PrototypeAmbient => rawRightClamp z.1 z.2) := by
  let p : unitInterval × PrototypeAmbient → PrototypeAmbient := Prod.snd
  have hp : Continuous p := continuous_snd
  have hρ := (continuous_snd.comp hp).norm
  have hs : Continuous (fun z : unitInterval × PrototypeAmbient => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hd : Continuous (fun z : unitInterval × PrototypeAmbient => 2 / max 2 ‖(p z).2‖) :=
    continuous_const.div (continuous_const.max hρ)
      (fun z => (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left 2 ‖(p z).2‖)).ne')
  exact (continuous_fst.comp hp).prodMk (((continuous_const.sub hs).add (hs.mul hd)).smul
    (continuous_snd.comp hp))

@[simp] theorem rawRightClamp_zero (p : PrototypeAmbient) : rawRightClamp 0 p = p := by
  simp [rawRightClamp]

theorem rawRightClamp_fixes_child (s : unitInterval) (p : PrototypeAmbient) (h : ‖p.2‖ ≤ 2) :
    rawRightClamp s p = p := by
  refine Prod.ext ?_ ?_
  · rfl
  · have hcoef : (1-(s:ℝ))+(s:ℝ)*(2 / max 2 ‖p.2‖) = 1 := by
      rw [max_eq_left h]
      ring
    change ((1-(s:ℝ))+(s:ℝ)*(2 / max 2 ‖p.2‖)) • p.2 = p.2
    rw [hcoef,one_smul]

theorem rawRightClamp_of_ge (s : unitInterval) (p : PrototypeAmbient) (h : 2 ≤ ‖p.2‖) :
    rawRightClamp s p = rawInterpolateToRim s p := by
  simp only [rawRightClamp,rawInterpolateToRim,max_eq_right h]

end Poincare4D.ActualFrontier
