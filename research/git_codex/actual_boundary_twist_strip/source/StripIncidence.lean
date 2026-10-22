import BoundaryTwistStripTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.ActualBoundaryTwistStrip

theorem angle_quarter : 2*Real.pi*(1/4:ℝ)=Real.pi/2 := by ring

theorem quarter_sin_cos : Real.sin (2*Real.pi*(1/4:ℝ))=1 ∧
    Real.cos (2*Real.pi*(1/4:ℝ))=0 := by rw [angle_quarter];simp

theorem threequarter_sin : Real.sin (2*Real.pi*(3/4:ℝ))= -1 := by
  rw [show 2*Real.pi*(3/4:ℝ)=Real.pi/2+Real.pi by ring]
  simp [Real.sin_add]

/-- The two and only two cosine-zero source parameters on the CLOSED
unit interval, derived from the actual integer classification. -/
theorem cosine_zero_in_unit {u : ℝ} (hu0 : 0≤u) (hu1 : u≤1)
    (hc : Real.cos (2*Real.pi*u)=0) : u=1/4 ∨ u=3/4 := by
  obtain ⟨k,hk⟩ := Real.cos_eq_zero_iff.mp hc
  have hklo : (-1:ℝ)<(k:ℝ) := by
    apply (mul_lt_mul_iff_of_pos_right Real.pi_pos).mp
    nlinarith [Real.pi_pos,mul_nonneg Real.pi_pos.le hu0]
  have hkhi : (k:ℝ)<2 := by
    apply (mul_lt_mul_iff_of_pos_right Real.pi_pos).mp
    nlinarith [Real.pi_pos,mul_le_mul_of_nonneg_left hu1 Real.pi_pos.le]
  have hkloZ : (-1:ℤ)<k := by exact_mod_cast hklo
  have hkhiZ : k<(2:ℤ) := by exact_mod_cast hkhi
  have hcases : k=0 ∨ k=1 := by omega
  rcases hcases with rfl|rfl
  · left
    apply mul_left_cancel₀ Real.pi_ne_zero
    norm_num at hk
    nlinarith [hk]
  · right
    apply mul_left_cancel₀ Real.pi_ne_zero
    norm_num at hk
    nlinarith [hk]

/-- Exact actual sheet incidence, including the WHOLE bottom edge and one
additional point. No incidence/immersion certificate is an input. -/
theorem closed_square_incidence (u v : ℝ) (hu0 : 0≤u) (hu1 : u≤1)
    (hv0 : 0≤v) (_hv1 : v≤1) :
    stripModel (u,v)∈sheet ↔ v=0 ∨ (u=1/4 ∧ v=1/2) := by
  constructor
  · intro h
    change v*Real.cos (2*Real.pi*u)=0 ∧ v^2-v*Real.sin (2*Real.pi*u)/2=0 at h
    by_cases hv : v=0
    · exact Or.inl hv
    have hc := (mul_eq_zero.mp h.1).resolve_left hv
    have hp : v*(v-Real.sin (2*Real.pi*u)/2)=0 := by nlinarith [h.2]
    have hvrel : v=Real.sin (2*Real.pi*u)/2 := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hv)
    rcases cosine_zero_in_unit hu0 hu1 hc with hu|hu
    · right
      refine ⟨hu,?_⟩
      rw [hu,quarter_sin_cos.1] at hvrel
      exact hvrel
    · rw [hu,threequarter_sin] at hvrel
      linarith
  · rintro (rfl|⟨rfl,rfl⟩)
    · simp [stripModel,sheet]
    · norm_num [stripModel,sheet,quarter_sin_cos.1,quarter_sin_cos.2]

theorem crossing_value : stripModel pCross=![1/4,1/2,0,0] := by
  ext i
  fin_cases i <;> norm_num [stripModel,pCross,quarter_sin_cos.1,quarter_sin_cos.2]

/-- The unique NEW interior incidence has the actual parameter pCross. -/
theorem unique_interior_incidence (u v : ℝ) (hu : u∈Ioo (0:ℝ) 1) (hv : v∈Ioo (0:ℝ) 1) :
    stripModel (u,v)∈sheet ↔ (u,v)=pCross := by
  rw [closed_square_incidence u v hu.1.le hu.2.le hv.1.le hv.2.le]
  constructor
  · rintro (hz|⟨rfl,rfl⟩)
    · linarith [hv.1]
    · rfl
  · intro h
    right
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

end Poincare4D.ActualBoundaryTwistStrip
