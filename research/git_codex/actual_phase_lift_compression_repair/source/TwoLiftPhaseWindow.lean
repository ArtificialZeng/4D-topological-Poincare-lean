import TwoLiftWindowTarget
import TwoLiftCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPhaseLiftCompression
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualIncomingJointCollar

/-- The actual radial phase multiplier stays in the closed unit interval. -/
theorem phaseBump_bounds (ε : ℝ) (z : ℂ) : 0≤phaseBump ε z ∧ phaseBump ε z≤1 := by
  have h0:=Real.smoothTransition.nonneg ((‖z‖-(1-4*(ε/8)))/(ε/8))
  have h1:=Real.smoothTransition.le_one ((‖z‖-(1-4*(ε/8)))/(ε/8))
  have k0:=Real.smoothTransition.nonneg ((‖z‖-(1+3*(ε/8)))/(ε/8))
  have k1:=Real.smoothTransition.le_one ((‖z‖-(1+3*(ε/8)))/(ε/8))
  unfold phaseBump NativeImmersedCap.bump
  constructor <;> nlinarith

/-- The small real lift cannot sweep through the opposite torus phase anywhere
in its actual radial transition. -/
theorem turnedArgument_ne_opposite (ε : ℝ) (β : Circle) {t : ℝ}
    (ht : |t|<Real.pi/2) (z : ℂ) : (turnedArgument ε β (t,z)).2≠-(β:ℂ) := by
  obtain ⟨hb0,hb1⟩:=phaseBump_bounds ε z
  have ha : |t*phaseBump ε z|<Real.pi/2 := by
    rw [abs_mul,abs_of_nonneg hb0]
    exact (mul_le_of_le_one_right (abs_nonneg t) hb1).trans_lt ht
  have hc : 0<(phase (t*phaseBump ε z)).re := by
    rw [phase,Complex.exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo (abs_lt.mp ha)
  intro he
  have hβ : (β:ℂ)≠0 := by
    intro hz
    have hn:=Circle.norm_coe β
    rw [hz,norm_zero] at hn
    norm_num at hn
  have he' : (β:ℂ)*phase (t*phaseBump ε z)=(β:ℂ)*(-1) := by
    simpa only [turnedArgument,mul_neg_one] using he
  have hx:=mul_left_cancel₀ hβ he'
  have hr:=congrArg Complex.re hx
  norm_num at hr
  linarith

/-- Endpoint plateaux and the genuine positive interior derivative supply
monotonicity of the SAME already-produced clock, without replacing it. -/
theorem clock_monotone_of_actual_data {δ b : ℝ} {θ : ℝ→ℝ}
    (hδ : δ<Real.pi) (hb : 0<b) (hc : Continuous θ)
    (hlo : ∀ h,h≤-b → θ h=δ) (hup : ∀ h,b≤h → θ h=2*Real.pi-δ)
    (hd : ∀ h,|h|<b → 0<deriv θ h) :
    Monotone θ ∧ ∀ h,δ≤θ h ∧ θ h≤2*Real.pi-δ := by
  have hmono : StrictMonoOn θ (Icc (-b) b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn
    intro h hh
    rw [interior_Icc] at hh
    exact hd h (abs_lt.mpr hh)
  have hbound : ∀ h,δ≤θ h ∧ θ h≤2*Real.pi-δ := by
    intro h
    by_cases hl : h≤-b
    · rw [hlo h hl]
      constructor <;> linarith
    by_cases hu : b≤h
    · rw [hup h hu]
      constructor <;> linarith
    have hh : h∈Icc (-b) b := ⟨(lt_of_not_ge hl).le,(lt_of_not_ge hu).le⟩
    have hleft:=hmono.monotoneOn (show -b∈Icc (-b) b by constructor <;> linarith) hh hh.1
    have hright:=hmono.monotoneOn hh (show b∈Icc (-b) b by constructor <;> linarith) hh.2
    rw [hlo (-b) le_rfl] at hleft
    rw [hup b le_rfl] at hright
    exact ⟨hleft,hright⟩
  refine ⟨?_,hbound⟩
  intro x y hxy
  by_cases hx : x≤-b
  · rw [hlo x hx];exact (hbound y).1
  by_cases hy : b≤y
  · rw [hup y hy];exact (hbound x).2
  exact hmono.monotoneOn
    ⟨(lt_of_not_ge hx).le,hxy.trans (lt_of_not_ge hy).le⟩
    ⟨(lt_of_not_ge hx).le.trans hxy,(lt_of_not_ge hy).le⟩ hxy

/-- Outside the central cylinder the branch actually used has small absolute
phase. The upper branch MUST use theta-2*pi; the old real lift fails this bound. -/
theorem actual_outer_lift_small {δ a b h : ℝ} {θ : ℝ→ℝ}
    (hδ0 : 0<δ) (hδ : δ<Real.pi/4) (ha : 0<a) (hab : a<b)
    (hc : Continuous θ) (hlo : ∀ h,h≤-b → θ h=δ)
    (hup : ∀ h,b≤h → θ h=2*Real.pi-δ)
    (hd : ∀ h,|h|<b → 0<deriv θ h)
    (hl : θ (-a)<2*δ) (hr : 2*Real.pi-2*δ<θ a) (hh : a≤|h|) :
    |(if h≤0 then θ h else θ h-2*Real.pi)|<Real.pi/2 := by
  obtain ⟨hm,hbound⟩:=clock_monotone_of_actual_data
    (by linarith [Real.pi_pos]) (ha.trans hab) hc hlo hup hd
  by_cases h0 : h≤0
  · rw [ite_eq_left h0,abs_of_nonneg (hδ0.le.trans (hbound h).1)]
    have hh' : h≤-a := by rw [abs_of_nonpos h0] at hh;linarith
    have hx:=hm hh'
    linarith
  · rw [ite_eq_right h0,abs_of_nonpos (show θ h-2*Real.pi≤0 by linarith [(hbound h).2])]
    have hh' : a≤h := by rwa [abs_of_pos (lt_of_not_ge h0)] at hh
    have hx:=hm hh'
    linarith
end Poincare4D.ActualPhaseLiftCompression
