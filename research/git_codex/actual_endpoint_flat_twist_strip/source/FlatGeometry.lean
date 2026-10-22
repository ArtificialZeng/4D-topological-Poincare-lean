import FlatDifferential
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology
open scoped ContDiff Classical
namespace Poincare4D.EndpointFlatTwistStrip
open ActualBoundaryTwistStrip

theorem vertical_germs : EqOn flatStrip baseline {p | p.1<1/4 ∨ 3/4<p.1} := by
  intro p hp
  rcases hp with hp|hp
  · have hh := flatTime_left hp.le
    ext i; fin_cases i <;> simp [flatStrip,baseline,angle,hh]
  · have hh := flatTime_right hp.le
    ext i; fin_cases i <;> simp [flatStrip,baseline,angle,hh]

theorem flat_bottom (u : ℝ) : flatStrip (u,0)=![u,0,0,0] := by
  ext i; fin_cases i <;> simp [flatStrip]
theorem flat_bottom_tangent (u a : ℝ) : fderiv ℝ flatStrip (u,0) (a,0)=![a,0,0,0] := by
  rw [flat_fderiv]; ext i; fin_cases i <;> simp

theorem flat_incidence (τ : ℝ) (hτ : ∀ u : ℝ,flatTime u=1/4 ↔ u=τ)
    (u v : ℝ) (_hu : 0≤u) (_hu1 : u≤1) (hv : 0≤v) (hv1 : v≤1) :
    flatStrip (u,v)∈sheet ↔ v=0 ∨ (u=τ ∧ v=1/2) := by
  have h := closed_square_incidence (flatTime u) v (flatTime_bounds u).1 (flatTime_bounds u).2 hv hv1
  change (stripModel (flatTime u,v)∈sheet ↔ _) at h
  change (stripModel (flatTime u,v)∈sheet ↔ _)
  simpa only [hτ u] using h

theorem flat_crossing_value (τ : ℝ) (hτ : flatTime τ=1/4) :
    flatStrip (τ,1/2)=![τ,1/2,0,0] := by
  have ht : angle τ=Real.pi/2 := by rw [angle,hτ]; ring
  ext i; fin_cases i <;> norm_num [flatStrip,ht]

theorem flat_crossing_normal (τ : ℝ) (hτ : flatTime τ=1/4) (a b : ℝ) :
    fderiv ℝ flatNormal (τ,1/2) (a,b)=(-Real.pi*deriv flatTime τ*a,b/2) := by
  have ht : angle τ=Real.pi/2 := by rw [angle,hτ]; ring
  rw [flat_normal_fderiv]
  simp only [ht,Real.sin_pi_div_two,Real.cos_pi_div_two]
  ext <;> dsimp <;> ring

theorem flat_crossing_bijective (τ : ℝ) (hτ : flatTime τ=1/4) (hd : 0<deriv flatTime τ) :
    Bijective (fderiv ℝ flatNormal (τ,1/2)) := by
  constructor
  · intro p q h
    have ha := congrArg Prod.fst h
    have hb := congrArg Prod.snd h
    rw [flat_crossing_normal τ hτ,flat_crossing_normal τ hτ] at ha hb
    apply Prod.ext
    · exact mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr Real.pi_ne_zero) hd.ne') ha
    · dsimp at hb; linarith
  · rintro ⟨a,b⟩
    refine ⟨(-a/(Real.pi*deriv flatTime τ),2*b),?_⟩
    rw [flat_crossing_normal τ hτ]
    ext <;> dsimp <;> field_simp

theorem flat_bottom_normal (u : ℝ) : fderiv ℝ flatNormal (u,0) (0,1)=
    (Real.cos (angle u),-Real.sin (angle u)/2) := by
  rw [flat_normal_fderiv]; ext <;> simp <;> ring

theorem flat_top_not_fixed (τ : ℝ) (hτ : flatTime τ=1/4) : flatStrip (τ,1)≠baseline (τ,1) := by
  have ht : angle τ=Real.pi/2 := by rw [angle,hτ]; ring
  intro h
  have hc := congrFun h 1
  norm_num [flatStrip,baseline,ht] at hc

theorem endpointFlatStripTarget_holds : endpointFlatStripTarget := by
  obtain ⟨τ,ht0,ht1,hval,hd,hunique⟩ := crossing_parameter
  exact ⟨τ,ht0,ht1,hval,hd,flat_smooth,flat_injective,flat_derivative_injective,
    vertical_germs,flat_bottom,flat_bottom_tangent,flat_incidence τ hunique,
    flat_crossing_value τ hval,flat_crossing_normal τ hval,flat_crossing_bijective τ hval hd,
    flat_bottom_normal,flat_top_not_fixed τ hval⟩
end Poincare4D.EndpointFlatTwistStrip
