import CompactConeContinuity

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Filter Topology
open scoped NNReal
namespace Poincare4D.PositiveConeCompactCollar
open PositiveConeGauge PositiveRadialCompactCollar
variable {m : ℕ}

def compactHomeomorph (C : Config) (s : unitInterval) : Cone m ≃ₜ Cone m where
  toFun := compactForward (m:=m) C s
  invFun := compactBackward (m:=m) C s
  left_inv := compactBackward_forward (m:=m) C s
  right_inv := compactForward_backward (m:=m) C s
  continuous_toFun := (continuous_compactForward (m:=m) C).curry_right (x:=s)
  continuous_invFun := (continuous_compactBackward (m:=m) C).curry_right (x:=s)

@[simp] theorem compactHomeomorph_apply (C : Config) (s : unitInterval) (w : Cone m) :
    compactHomeomorph C s w=compactForward C s w := rfl
@[simp] theorem compactHomeomorph_symm_apply (C : Config) (s : unitInterval) (w : Cone m) :
    (compactHomeomorph C s).symm w=compactBackward C s w := rfl

@[simp] theorem compactForward_zero_time (C : Config) (w : Cone m) :
    compactForward C 0 w=w := by
  by_cases hw : w=0
  · simp [hw]
  · unfold compactForward scaleForward
    change dilate ((isotopy (parameters C w) (⟨0,by norm_num⟩ : Time) (radius w):ℝ)/
      (radius w:ℝ)) w=w
    rw [isotopy_zero]
    change dilate ((radius w:ℝ)/(radius w:ℝ)) w=w
    rw [div_self (radius_pos w hw).ne',dilate_one]

@[simp] theorem compactHomeomorph_zero (C : Config) :
    compactHomeomorph (m:=m) C 0=Homeomorph.refl (Cone m) := by
  apply Homeomorph.ext
  exact compactForward_zero_time C

theorem outer_le_radius (C : Config) (w : Cone m) (hw : C.outer^2≤energy w) :
    C.outer≤(radius w:ℝ) := by
  have hsq : (radius w:ℝ)^2=energy w := Real.sq_sqrt (energy_nonneg w)
  have hρ : 0≤(radius w:ℝ) := by positivity
  nlinarith only [hsq,hρ,hw,C.outer_pos]

/-- Exact identity beyond ONE fixed physical energy radius, uniform in time. -/
theorem compactForward_fixed (C : Config) (s : unitInterval) (w : Cone m)
    (hw : C.outer^2≤energy w) : compactForward C s w=w := by
  have hL := outer_le_radius C w hw
  have hρ : (radius w:ℝ)≠0 := (C.outer_pos.trans_le hL).ne'
  unfold compactForward scaleForward
  rw [isotopy_fixed _ _ _ (show (parameters C w).outer≤(radius w:ℝ) from hL),
    div_self hρ,dilate_one]

theorem compactBackward_fixed (C : Config) (s : unitInterval) (w : Cone m)
    (hw : C.outer^2≤energy w) : compactBackward C s w=w := by
  have hL := outer_le_radius C w hw
  have hρ : (radius w:ℝ)≠0 := (C.outer_pos.trans_le hL).ne'
  have hfixed : (isotopy (parameters C w) s).symm (radius w)=radius w := by
    apply (isotopy (parameters C w) s).injective
    rw [Homeomorph.apply_symm_apply,isotopy_fixed _ _ _
      (show (parameters C w).outer≤(radius w:ℝ) from hL)]
  unfold compactBackward scaleBackward
  rw [hfixed,div_self hρ,dilate_one]

theorem compactForward_boundary_iff (C : Config) (s : unitInterval) (w : Cone m) :
    (compactForward C s w).2=0 ↔ w.2=0 := by
  by_cases hw : w=0
  · simp [hw]
  · have hp := scaleForward_pos C s w hw
    constructor
    · intro ht
      have ht' := congrArg (fun x : ℝ≥0 => (x:ℝ)) ht
      change (scaleForward C s w)^2*(w.2:ℝ)=0 at ht'
      exact NNReal.eq ((mul_eq_zero.mp ht').resolve_left (pow_ne_zero 2 hp.ne'))
    · intro ht
      apply NNReal.eq
      change (scaleForward C s w)^2*(w.2:ℝ)=0
      rw [ht]
      simp

/-- Compactification retains each anisotropic ray, but is not claimed to commute
with arbitrary dilations: its outer radius is fixed in physical coordinates. -/
theorem compactForward_on_ray (C : Config) (s : unitInterval) (w : Cone m) :
    ∃ a : ℝ, 0<a ∧ compactForward C s w=dilate a w := by
  by_cases hw : w=0
  · exact ⟨1,by norm_num,by simp [hw]⟩
  · exact ⟨scaleForward C s w,scaleForward_pos C s w hw,rfl⟩

theorem energy_le_iff_radius_le (r : ℝ) (hr : 0≤r) (w : Cone m) :
    energy w≤r^2 ↔ (radius w:ℝ)≤r := by
  rw [coe_radius,Real.sqrt_le_iff]
  exact ⟨fun h => ⟨hr,h⟩,fun h => h.2⟩

theorem compactForward_one_mem_iff (C : Config) (w : Cone m) :
    compactForward C 1 w∈ellipsoid C.r₁ ↔ w∈rectangle C.r₀ C.h := by
  change energy (compactForward C 1 w)≤C.r₁^2 ↔ _
  rw [energy_le_iff_radius_le C.r₁ C.r₁_pos.le,radius_compactForward]
  change (isotopy (parameters C w) (⟨1,by norm_num⟩ : Time) (radius w):ℝ)≤C.r₁ ↔ _
  rw [isotopy_one]
  change (homeomorph (parameters C w) (radius w):ℝ)≤(parameters C w).b ↔ _
  rw [homeomorph_le_b_iff]
  exact radius_le_rayRadius_iff C.r₀ C.h C.r₀_pos C.h_pos w

theorem compactHomeomorph_one_image (C : Config) :
    compactHomeomorph C 1 '' rectangle (m:=m) C.r₀ C.h=ellipsoid C.r₁ := by
  ext w
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (compactForward_one_mem_iff C v).mpr hv
  · intro hw
    refine ⟨compactBackward C 1 w,?_,?_⟩
    · apply (compactForward_one_mem_iff C _).mp
      rwa [compactForward_backward]
    · exact compactForward_backward C 1 w

#print axioms compactHomeomorph
#print axioms compactForward_fixed
#print axioms compactHomeomorph_one_image
end Poincare4D.PositiveConeCompactCollar
