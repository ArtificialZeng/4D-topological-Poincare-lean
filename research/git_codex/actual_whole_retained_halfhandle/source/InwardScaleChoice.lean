import WholeNormalScale

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualWholeRetainedHalfhandle
open ActualWholeCalibratedHalfhandle ActualCompactEndCollar

/-- One positive inward rescaling meets the actual scalar and compact-middle bounds. -/
structure InwardScaleChoice (oldWidth normalBound : ℝ) (avoid : unitInterval) where
  scale : unitInterval
  scale_pos : 0 < (scale:ℝ)
  scale_lt_one : (scale:ℝ) < 1
  normal_le : oldWidth*(scale:ℝ) ≤ normalBound
  scale_le_avoid : (scale:ℝ) ≤ (avoid:ℝ)

theorem exists_inward_scale_choice (oldWidth normalBound : ℝ)
    (hw : 0 < oldWidth) (hb : 0 < normalBound)
    (avoid : unitInterval) (ha : 0 < (avoid:ℝ)) :
    Nonempty (InwardScaleChoice oldWidth normalBound avoid) := by
  let τ : ℝ := min (1/2) (min (normalBound/oldWidth) ((avoid:ℝ)/2))
  have hτ : 0 < τ := lt_min (by norm_num) (lt_min (div_pos hb hw) (half_pos ha))
  have hτhalf : τ ≤ 1/2 := min_le_left _ _
  have hτb : τ ≤ normalBound/oldWidth := (min_le_right _ _).trans (min_le_left _ _)
  have hτa : τ ≤ (avoid:ℝ)/2 := (min_le_right _ _).trans (min_le_right _ _)
  let clockScale : unitInterval := ⟨τ,hτ.le,by linarith⟩
  refine ⟨⟨clockScale,hτ,by change τ<1; linarith,?_,?_⟩⟩
  · change oldWidth*τ ≤ normalBound
    simpa only [mul_comm] using (le_div_iff₀ hw).mp hτb
  · change τ ≤ (avoid:ℝ)
    linarith

namespace InwardScaleChoice

theorem normal_bound {w b : ℝ} {e : unitInterval} (A : InwardScaleChoice w b e)
    (hw : 0 ≤ w) (s : unitInterval) :
    w*(scaledTime A.scale s:ℝ) ∈ Icc (0:ℝ) b := by
  constructor
  · exact mul_nonneg hw (scaledTime A.scale s).property.1
  · have hs : (scaledTime A.scale s:ℝ) ≤ (A.scale:ℝ) := by
      change (A.scale:ℝ)*(s:ℝ) ≤ (A.scale:ℝ)
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left s.property.2 A.scale.property.1
    exact (mul_le_mul_of_nonneg_left hs hw).trans A.normal_le

theorem parameter_clock_bound {h : ℝ → ℝ} {w d r b : ℝ} {e : unitInterval}
    (Q : WholeHalfHandleParameters h w d r) (hw : 0 < w)
    (A : InwardScaleChoice Q.width b e) (q : WholeHalfHandleDomain r) :
    ((Q.map (wholeNormalScale A.scale q)).2:ℝ) ≤ (e:ℝ) := by
  rw [Q.native_normal]
  have hcoef : Q.width/w ≤ 1 := (div_le_one hw).mpr (by
    linarith [Q.width_le_collar])
  have htime : ((wholeNormalScale A.scale q).2:ℝ) ≤ (A.scale:ℝ) := by
    change (A.scale:ℝ)*(q.2:ℝ) ≤ (A.scale:ℝ)
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left q.2.property.2 A.scale.property.1
  calc
    Q.width/w*((wholeNormalScale A.scale q).2:ℝ) ≤
      1*((wholeNormalScale A.scale q).2:ℝ) :=
        mul_le_mul_of_nonneg_right hcoef (wholeNormalScale A.scale q).2.property.1
    _ = ((wholeNormalScale A.scale q).2:ℝ) := one_mul _
    _ ≤ (A.scale:ℝ) := htime
    _ ≤ (e:ℝ) := A.scale_le_avoid
end InwardScaleChoice

/-- Represent an actual native clock at most e by the actual DS138 scaled clock. -/
def unscaleTime (e : unitInterval) (he : 0 < (e:ℝ))
    (u : unitInterval) (hue : (u:ℝ) ≤ (e:ℝ)) : unitInterval :=
  ⟨(u:ℝ)/(e:ℝ),div_nonneg u.property.1 he.le,(div_le_one he).mpr hue⟩

theorem scaledTime_unscaleTime (e : unitInterval) (he : 0 < (e:ℝ))
    (u : unitInterval) (hue : (u:ℝ) ≤ (e:ℝ)) :
    scaledTime e (unscaleTime e he u hue) = u := by
  apply Subtype.ext
  change (e:ℝ)*((u:ℝ)/(e:ℝ)) = (u:ℝ)
  field_simp [he.ne']

end Poincare4D.ActualWholeRetainedHalfhandle
