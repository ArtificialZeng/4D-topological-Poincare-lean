import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
import DifferentialGeometry.Topology.Manifold.IntervalReflection
import ActualCompactEndCollar

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.NativeSmoothEndCollar

def compressedTime (c : ℝ) (hc : 0<c) (hc1 : c<1) (t : unitInterval) : unitInterval :=
  ⟨c*(t:ℝ),⟨mul_nonneg hc.le t.property.1,by
    have hm := mul_le_of_le_one_right hc.le t.property.2
    linarith⟩⟩

def expandedTime (c : ℝ) (t : unitInterval) : unitInterval :=
  projIcc 0 1 (by norm_num) ((t:ℝ)/c)

theorem compressedTime_smooth (c : ℝ) (hc : 0<c) (hc1 : c<1) :
    ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (compressedTime c hc hc1) := by
  rw [contMDiff_iff_comp_subtypeVal_Icc]
  refine ⟨by unfold compressedTime; fun_prop, ?_⟩
  exact contMDiff_const.mul contMDiff_subtypeVal_Icc

theorem expandedTime_smoothOn (c : ℝ) (hc : 0<c) :
    ContMDiffOn (𝓡∂ 1) (𝓡∂ 1) ∞ (expandedTime c)
      {t : unitInterval | (t:ℝ)<c} := by
  apply contMDiffOn_projIcc.comp
    (contMDiff_subtypeVal_Icc.div_const c).contMDiffOn
  intro t ht
  exact ⟨div_nonneg t.property.1 hc.le,(div_le_one hc).2 ht.le⟩

/-- Genuine native smooth partial diffeomorphism, including the initial
boundary. The inverse projection is used ONLY on its true smooth target. -/
def timeCompression (c : ℝ) (hc : 0<c) (hc1 : c<1) :
    PartialDiffeomorph (𝓡∂ 1) (𝓡∂ 1) unitInterval unitInterval ∞ where
  toPartialEquiv := {
    toFun := compressedTime c hc hc1
    invFun := expandedTime c
    source := {t : unitInterval | (t:ℝ)<1}
    target := {t : unitInterval | (t:ℝ)<c}
    map_source' := by
      intro t ht
      change (t:ℝ)<1 at ht
      change c*(t:ℝ)<c
      simpa using mul_lt_mul_of_pos_left ht hc
    map_target' := by
      intro t ht
      have hm : (t:ℝ)/c∈Icc (0:ℝ) 1 :=
        ⟨div_nonneg t.property.1 hc.le,(div_le_one hc).2 ht.le⟩
      change ((projIcc 0 1 (by norm_num) ((t:ℝ)/c)):ℝ)<1
      rw [projIcc_of_mem _ hm]
      exact (div_lt_one hc).2 ht
    left_inv' := by
      intro t _
      unfold expandedTime
      have hd : (c*(t:ℝ))/c=(t:ℝ) := by field_simp
      change projIcc 0 1 (by norm_num) ((c*(t:ℝ))/c)=t
      rw [hd,projIcc_of_mem _ t.property]
    right_inv' := by
      intro t ht
      have hm : (t:ℝ)/c∈Icc (0:ℝ) 1 :=
        ⟨div_nonneg t.property.1 hc.le,(div_le_one hc).2 ht.le⟩
      apply Subtype.ext
      change c*((projIcc 0 1 (by norm_num) ((t:ℝ)/c)):ℝ)=(t:ℝ)
      rw [projIcc_of_mem _ hm]
      field_simp }
  open_source := isOpen_lt continuous_subtype_val continuous_const
  open_target := isOpen_lt continuous_subtype_val continuous_const
  contMDiffOn_toFun := (compressedTime_smooth c hc hc1).contMDiffOn
  contMDiffOn_invFun := expandedTime_smoothOn c hc

@[simp] theorem timeCompression_apply (c : ℝ) (hc : 0<c) (hc1 : c<1)
    (t : unitInterval) : ((timeCompression c hc hc1 t):ℝ)=c*(t:ℝ) := rfl

@[simp] theorem timeCompression_source (c : ℝ) (hc : 0<c) (hc1 : c<1)
    (t : unitInterval) : t∈(timeCompression c hc hc1).source ↔ (t:ℝ)<1 := Iff.rfl

end Poincare4D.NativeSmoothEndCollar
