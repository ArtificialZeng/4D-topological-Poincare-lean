import PCA2Coords2
import PCollHomeo
import PCSOutside

/-! Uniform C0 radial control near the exact junction slices, before choosing a profile. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.ParentCollarLead
namespace PCA2
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (gap)

abbrev RadialParam := ℝ × ℝ × ℝ

def localBaseParam (negative j : Bool) (p : RadialParam) (ζ : ℂ) : ℝ :=
  (jLocalR negative j (fun _ => p.2.1) (⟨jTau j + p.2.2, -p.1⟩, ζ)).1.re

def outsideBaseParam (j : Bool) (p : RadialParam) (ζ : ℂ) : ℝ :=
  ‖BoundaryPeriodicOutside.gamma (jOutT j (⟨jTau j + p.2.2, 0⟩, ζ)) ζ.re - jShift j‖

theorem continuous_localBaseParam (negative j : Bool) :
    Continuous (fun x : RadialParam × ℂ => localBaseParam negative j x.1 x.2) := by
  cases negative <;> cases j <;>
    unfold localBaseParam jLocalR regDepth collarBase collarRadius1 collarRadius2 smoothGraph smoothMax <;>
    simp only [Bool.false_eq_true, ↓reduceIte, lineMap_real] <;> fun_prop

theorem continuous_outsideBaseParam (j : Bool) :
    Continuous (fun x : RadialParam × ℂ => outsideBaseParam j x.1 x.2) := by
  have hinput : Continuous (fun x : RadialParam × ℂ =>
      (jOutT j (⟨jTau j + x.1.2.2, 0⟩, x.2), x.2.re)) := by
    cases j <;> unfold jOutT <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  exact ((BoundaryPeriodicOutside.contDiff_gamma.continuous.comp hinput).sub continuous_const).norm

theorem localBaseParam_zero (negative j : Bool) (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1 / 16) :
    localBaseParam negative j 0 ζ = portRadius := by
  have hu : |ζ.re| < gap := (Complex.abs_re_le_norm _).trans_lt (hζ.trans_lt (by norm_num [gap, normalRadius, portRadius]))
  have he := jLocalR_zero negative j ((jTau j : ℂ), ζ) (by simp)
  have hs := jLocal_slice negative j ζ hu
  have hq : (⟨jTau j + (0 : RadialParam).2.2, -(0 : RadialParam).1⟩ : ℂ) = (jTau j : ℂ) := by apply Complex.ext <;> simp
  unfold localBaseParam
  rw [hq]
  change (jLocalR negative j (fun _ => 0) ((jTau j : ℂ), ζ)).1.re = portRadius
  rw [he, hs]
  rfl

theorem outsideBaseParam_zero (negative j : Bool) (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1 / 16) :
    outsideBaseParam j 0 ζ = portRadius := by
  have hu : |ζ.re| < 1 := (Complex.abs_re_le_norm _).trans_lt (hζ.trans_lt (by norm_num))
  have hs := congrArg (fun y : ℂ × ℂ => y.1.re) (jOut_slice negative j ζ hu)
  simpa [outsideBaseParam, jOut, jOutT, jSlice] using hs

/-- A compact tube argument gives one threshold for all transverse points in the closed disk. -/
theorem uniform_radial_control (f : RadialParam × ℂ → ℝ) (hf : Continuous f)
    (hzero : ∀ ζ, ‖ζ‖ ≤ 1 / 16 → f (0, ζ) = portRadius) :
    ∃ a : ℝ, 0 < a ∧ ∀ p ζ, ‖p‖ < a → ‖ζ‖ ≤ 1 / 16 → |f (p, ζ) - portRadius| < 1 / 32 := by
  let O : Set (RadialParam × ℂ) := {x | |f x - portRadius| < 1 / 32}
  have hO : IsOpen O := isOpen_lt (hf.sub continuous_const).abs continuous_const
  have hsub : ({0} : Set RadialParam) ×ˢ closedBall (0 : ℂ) (1 / 16) ⊆ O := by
    rintro ⟨p, ζ⟩ ⟨hp, hζ⟩
    have hp0 : p = 0 := mem_singleton_iff.mp hp
    subst p
    change |f (0, ζ) - portRadius| < 1 / 32
    rw [hzero ζ (mem_closedBall_zero_iff.mp hζ), sub_self, abs_zero]
    norm_num
  obtain ⟨U, V, hU, _, h0U, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : ℂ) (1 / 16)) hO hsub
  have hzeroU : (0 : RadialParam) ∈ U := h0U (mem_singleton 0)
  obtain ⟨a, ha, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hzeroU)
  refine ⟨a, ha, fun p ζ hp hζ => ?_⟩
  exact hUV ⟨hball (mem_ball_zero_iff.mpr hp), hKV (mem_closedBall_zero_iff.mpr hζ)⟩

/-- Both original radial rows stay uniformly near portRadius for sufficiently small parameters. -/
theorem exists_radial_control (negative j : Bool) :
    ∃ a : ℝ, 0 < a ∧ ∀ p ζ, ‖p‖ < a → ‖ζ‖ ≤ 1 / 16 →
      |localBaseParam negative j p ζ - portRadius| < 1 / 32 ∧
      |outsideBaseParam j p ζ - portRadius| < 1 / 32 := by
  obtain ⟨a, ha, hlocal⟩ := uniform_radial_control _ (continuous_localBaseParam negative j) (localBaseParam_zero negative j)
  obtain ⟨b, hb, hout⟩ := uniform_radial_control _ (continuous_outsideBaseParam j) (outsideBaseParam_zero negative j)
  exact ⟨min a b, lt_min ha hb, fun p ζ hp hζ =>
    ⟨hlocal p ζ (hp.trans_le (min_le_left _ _)) hζ, hout p ζ (hp.trans_le (min_le_right _ _)) hζ⟩⟩

end PCA2
end Poincare4D.ParentCollarLead
