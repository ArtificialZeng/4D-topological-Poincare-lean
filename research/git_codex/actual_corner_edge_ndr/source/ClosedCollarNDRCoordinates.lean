import CornerEdgeCollar
import AttachingCoreNDRCoordinates

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualCornerEdgeNDR
open Set Topology Function ContinuousMap unitInterval
open ActualAttachingCoreNDR (cutoff cutoffMap cutoff_one cutoff_zero)

/-- A collar motion supported below depth three quarters. -/
def depthMotion : C(I × I,I) where
  toFun p := ⟨(1-(p.1:ℝ)*(cutoff (1/2) (3/4) p.2:ℝ))*(p.2:ℝ),by
    have h := (cutoff (1/2) (3/4) (p.2:ℝ)).property
    have hp := p.1.property
    have ht := p.2.property
    constructor
    · apply mul_nonneg _ ht.1
      nlinarith [mul_nonneg hp.1 h.1, mul_le_mul hp.2 h.2 h.1 zero_le_one]
    · calc
        _ ≤ 1*(p.2:ℝ) := mul_le_mul_of_nonneg_right (sub_le_self _ (mul_nonneg hp.1 h.1)) ht.1
        _ ≤ 1 := by simpa using ht.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_const.sub ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp ((cutoffMap (1/2) (3/4)).continuous.comp
      (continuous_subtype_val.comp continuous_snd))))).mul
        (continuous_subtype_val.comp continuous_snd))

def depthDistance : C(I,I) where
  toFun t := ⟨min (2*(t:ℝ)) 1,le_min (mul_nonneg (by norm_num) t.property.1) zero_le_one,min_le_right _ _⟩
  continuous_toFun := ((continuous_const.mul continuous_subtype_val).min continuous_const).subtype_mk _

theorem depthMotion_start (t : I) : depthMotion (0,t)=t := by
  apply Subtype.ext
  simp [depthMotion]

theorem depthMotion_zero (s : I) : depthMotion (s,0)=0 := by
  apply Subtype.ext
  simp [depthMotion]

theorem depthMotion_far (s t : I) (ht : (3/4:ℝ)≤t) : depthMotion (s,t)=t := by
  apply Subtype.ext
  change (1-(s:ℝ)*(cutoff (1/2) (3/4) (t:ℝ):ℝ))*(t:ℝ)=(t:ℝ)
  rw [cutoff_zero (by norm_num : (1/2:ℝ)<3/4) ht]
  simp

theorem depthMotion_finish (t : I) (ht : (depthDistance t:ℝ)<1) : depthMotion (1,t)=0 := by
  have hnear : (t:ℝ)≤1/2 := by
    change min (2*(t:ℝ)) 1<1 at ht
    have := (min_lt_iff.mp ht).resolve_right (lt_irrefl _)
    linarith
  apply Subtype.ext
  change (1-(1:ℝ)*(cutoff (1/2) (3/4) (t:ℝ):ℝ))*(t:ℝ)=0
  rw [cutoff_one (by norm_num : (1/2:ℝ)<3/4) hnear]
  simp

theorem depthDistance_zero_iff (t : I) : depthDistance t=0 ↔ t=0 := by
  constructor
  · intro h
    have hh := congrArg Subtype.val h
    change min (2*(t:ℝ)) 1=0 at hh
    rcases min_eq_iff.mp hh with h | h
    · exact Subtype.ext (by change (t:ℝ)=0; linarith [h.1])
    · norm_num at h
  · rintro rfl
    apply Subtype.ext
    norm_num [depthDistance]

theorem depthDistance_far (t : I) (ht : (3/4:ℝ)≤t) : depthDistance t=1 := by
  apply Subtype.ext
  exact min_eq_right (by linarith)

end Poincare4D.ActualCornerEdgeNDR
