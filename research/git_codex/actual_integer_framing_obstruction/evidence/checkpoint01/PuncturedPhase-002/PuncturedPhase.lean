import IntegerFramingTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace unitInterval
open scoped Classical
namespace Poincare4D.ActualIntegerFramingObstruction

def phase : C(Punctured,Circle) where
  toFun z:=⟨normalizedValue z,by
    apply mem_sphere_zero_iff_norm.mpr
    dsimp [normalizedValue]
    rw [norm_div]
    simp [norm_ne_zero_iff.mpr z.property]⟩
  continuous_toFun:=by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.div (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
      (fun z=>Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.property))

def phaseInclusion : C(Circle,Punctured) :=
  ⟨fun z=>⟨z.val,z.coe_ne_zero⟩,continuous_subtype_val.subtype_mk _⟩

/-- Positive radial normalization never passes through the missing origin. -/
theorem radial_scalar_pos (t : I) (z : Punctured) : 0<(1-(t : ℝ))+(t : ℝ)/‖z.val‖ := by
  by_cases ht : (t : ℝ)<1
  · exact add_pos_of_pos_of_nonneg (sub_pos.mpr ht) (div_nonneg t.property.1 (norm_nonneg _))
  · have he : (t : ℝ)=1 := le_antisymm t.property.2 (not_lt.mp ht)
    rw [he]
    simp [norm_pos_iff.mpr z.property]

/-- Actual radial deformation of the punctured plane onto its normalized phase. -/
def radialHomotopy : (ContinuousMap.id Punctured).Homotopy (phaseInclusion.comp phase) where
  toFun p:=⟨(((1-(p.1 : ℝ))+(p.1 : ℝ)/‖p.2.val‖ : ℝ) : ℂ)*p.2.val,
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (radial_scalar_pos p.1 p.2))) p.2.property⟩
  continuous_toFun:=by
    apply Continuous.subtype_mk
    have hc : Continuous (fun p : I×Punctured=>(1-(p.1 : ℝ))+(p.1 : ℝ)/‖p.2.val‖) :=
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_fst).div
          (continuous_subtype_val.comp continuous_snd).norm
          (fun p=>norm_ne_zero_iff.mpr p.2.property))
    exact (Complex.continuous_ofReal.comp hc).mul (continuous_subtype_val.comp continuous_snd)
  map_zero_left:=by
    intro z
    apply Subtype.ext
    simp
  map_one_left:=by
    intro z
    apply Subtype.ext
    change ((((1-((1 : I) : ℝ))+((1 : I) : ℝ)/‖z.val‖ : ℝ) : ℂ)*z.val)=normalizedValue z
    simp [normalizedValue,div_eq_mul_inv,mul_comm]

theorem punctured_null_iff_phase {A : Type*} [TopologicalSpace A] (c : C(A,Punctured)) :
    c.Nullhomotopic ↔ (phase.comp c).Nullhomotopic := by
  constructor
  · intro hc
    exact hc.comp_right phase
  · intro hp
    have hn := hp.comp_right phaseInclusion
    obtain ⟨x,⟨H⟩⟩ := hn
    exact ⟨x,⟨(radialHomotopy.compContinuousMap c).trans H⟩⟩

/-- Normalized phase fixes every original unit-circle value. -/
@[simp] theorem phase_phaseInclusion (z : Circle) : phase (phaseInclusion z)=z := by
  apply Subtype.ext
  simp [phase,phaseInclusion,normalizedValue]

end Poincare4D.ActualIntegerFramingObstruction
