import R11FStatementsR3
import R11FModelFit

noncomputable section

namespace Poincare4D.R11F.R3.Reference

open Set Filter Function Topology TopologicalSpace
open scoped ContinuousMap unitInterval Topology
open Section10Skeleton

abbrev State := unitInterval × ℝ × ℝ × Sphere2

def half : unitInterval := ⟨1/2,by constructor <;> norm_num⟩

def initial (tag z : ℝ) (s : Sphere2) : State := (half,tag,z,s)

private def den (t : ℝ) (u : unitInterval) : ℝ := 1-u.val+u.val*Real.exp t

private theorem den_pos (t : ℝ) (u : unitInterval) : 0 < den t u := by
  unfold den
  rcases lt_or_eq_of_le u.property.2 with hl | he
  · linarith [mul_nonneg u.property.1 (Real.exp_pos t).le]
  · rw [he,sub_self,zero_add,one_mul]
    exact Real.exp_pos t

def clock (t : ℝ) (u : unitInterval) : unitInterval :=
  ⟨u.val*Real.exp t / den t u, by
    constructor
    · exact div_nonneg (mul_nonneg u.property.1 (Real.exp_pos t).le) (den_pos t u).le
    · apply (div_le_iff₀ (den_pos t u)).mpr
      change u.val * Real.exp t ≤ 1 * (1-u.val+u.val*Real.exp t)
      linarith [u.property.2]⟩

theorem clock_continuous : Continuous (fun p : ℝ × unitInterval => clock p.1 p.2) := by
  have hu : Continuous (fun p : ℝ × unitInterval => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have he : Continuous (fun p : ℝ × unitInterval => Real.exp p.1) :=
    Real.continuous_exp.comp continuous_fst
  exact ((hu.mul he).div ((continuous_const.sub hu).add (hu.mul he))
    (fun p => (den_pos p.1 p.2).ne')).subtype_mk _

theorem clock_half (t : ℝ) : (clock t half).val = Real.exp t / (1+Real.exp t) := by
  change (1/2)*Real.exp t / (1-1/2+(1/2)*Real.exp t) = _
  have h : 0 < 1+Real.exp t := by positivity
  rw [show (1:ℝ)-1/2+1/2*Real.exp t = (1+Real.exp t)/2 by ring]
  field_simp

theorem clock_half_strict : StrictMono (fun t : ℝ => (clock t half).val) := by
  intro t r ht
  change (clock t half).val < (clock r half).val
  rw [clock_half,clock_half]
  have ht' : 0 < 1+Real.exp t := by positivity
  have hr' : 0 < 1+Real.exp r := by positivity
  apply (div_lt_div_iff₀ ht' hr').mpr
  nlinarith [(Real.exp_lt_exp).mpr ht]

theorem clock_half_lt_one (t : ℝ) : (clock t half).val < 1 := by
  rw [clock_half]
  apply (div_lt_iff₀ (show 0 < 1+Real.exp t by positivity)).mpr
  linarith

theorem clock_zero (u : unitInterval) : clock 0 u = u := by
  apply Subtype.ext
  change u.val*Real.exp 0 / (1-u.val+u.val*Real.exp 0) = u.val
  rw [Real.exp_zero,mul_one,show 1-u.val+u.val = 1 by ring,div_one]

theorem clock_fixed_left (t : ℝ) : clock t 0 = 0 := by
  apply Subtype.ext
  change 0 * Real.exp t / (1-0+0*Real.exp t) = (0 : ℝ)
  simp

theorem clock_fixed_right (t : ℝ) : clock t 1 = 1 := by
  apply Subtype.ext
  change 1 * Real.exp t / (1-1+1*Real.exp t) = (1 : ℝ)
  simp [(Real.exp_pos t).ne']

theorem clock_add (t r : ℝ) (u : unitInterval) : clock (t+r) u = clock t (clock r u) := by
  apply Subtype.ext
  change u.val*Real.exp (t+r) / den (t+r) u =
    (u.val*Real.exp r / den r u) * Real.exp t / den t (clock r u)
  have hf : den t (clock r u) * den r u = den (t+r) u := by
    unfold den
    rw [Real.exp_add]
    change (1-u.val*Real.exp r / den r u+u.val*Real.exp r / den r u*Real.exp t) *
      (1-u.val+u.val*Real.exp r) = 1-u.val+u.val*(Real.exp t*Real.exp r)
    have h : den r u ≠ 0 := (den_pos r u).ne'
    change 1-u.val+u.val*Real.exp r ≠ 0 at h
    simp only [den]
    field_simp
    ring
  rw [← hf,Real.exp_add]
  have h₁ := (den_pos r u).ne'
  have h₂ := (den_pos t (clock r u)).ne'
  field_simp

def rate : ℝ := 1-(clock 1 half).val

theorem rate_pos : 0 < rate := sub_pos.mpr (clock_half_lt_one 1)

def modelMap (t : ℝ) (p : State) : State :=
  (clock t p.1,p.2.1,p.2.2.1+t*p.2.1^2*rate,p.2.2.2)

def modelFlow : TransportFlow State := ⟨univ,modelMap⟩

theorem modelMap_continuous : Continuous (fun p : ℝ × State => modelMap p.1 p.2) := by
  have hc : Continuous (fun p : ℝ × State => clock p.1 p.2.1) :=
    clock_continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have ht : Continuous (fun p : ℝ × State => p.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hz : Continuous (fun p : ℝ × State => p.2.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hs : Continuous (fun p : ℝ × State => p.2.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  exact hc.prodMk (ht.prodMk ((hz.add ((continuous_fst.mul (ht.pow 2)).mul continuous_const)).prodMk hs))

theorem modelMap_group (t r : ℝ) (p : State) :
    modelMap (t+r) p = modelMap t (modelMap r p) := by
  apply Prod.ext (clock_add _ _ _)
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change p.2.2.1+(t+r)*p.2.1^2*rate = p.2.2.1+r*p.2.1^2*rate+t*p.2.1^2*rate
      ring
    · rfl

def move (t : unitInterval) : State ≃ₜ State where
  toFun p := (p.1,p.2.1-t.val,p.2.2)
  invFun p := (p.1,p.2.1+t.val,p.2.2)
  left_inv := fun p => Prod.ext rfl (Prod.ext (sub_add_cancel _ _) rfl)
  right_inv := fun p => Prod.ext rfl (Prod.ext (add_sub_cancel_right _ _) rfl)
  continuous_toFun := continuous_fst.prodMk
    ((continuous_fst.comp continuous_snd).sub continuous_const |>.prodMk (continuous_snd.comp continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    ((continuous_fst.comp continuous_snd).add continuous_const |>.prodMk (continuous_snd.comp continuous_snd))

def height (p : State) : ℝ := p.1.val + p.2.2.1

theorem height_continuous : Continuous height :=
  (continuous_subtype_val.comp continuous_fst).add
    (continuous_fst.comp (continuous_snd.comp continuous_snd))

def commonLevel : Set State := {p | height p = 1}

theorem original_plus_never_arrives (s : Sphere2) (t : ℝ) :
    modelMap t (initial 0 0 s) ∉ commonLevel := by
  intro h
  change (clock t half).val + (0+t*0^2*rate) = 1 at h
  have h' : (clock t half).val = 1 := by linear_combination h
  exact (clock_half_lt_one t).ne h' 

private theorem half_limit_bot : Tendsto (fun t : ℝ => clock t half) atBot (nhds 0) := by
  apply tendsto_subtype_rng.2
  have hd : Tendsto (fun t : ℝ => 1+Real.exp t) atBot (nhds (1+0)) :=
    tendsto_const_nhds.add Real.tendsto_exp_atBot
  have hq := Real.tendsto_exp_atBot.div hd (by norm_num : (1:ℝ)+0 ≠ 0)
  change Tendsto (fun t : ℝ => Real.exp t/(1+Real.exp t)) atBot (nhds ((0:ℝ)/(1+0))) at hq
  have h' : Tendsto (fun t : ℝ => Real.exp t/(1+Real.exp t)) atBot (nhds (0:ℝ)) := by
    simpa only [zero_div] using hq
  exact h'.congr' (Eventually.of_forall (fun t => (clock_half t).symm))

private theorem half_limit_top : Tendsto (fun t : ℝ => clock t half) atTop (nhds 1) := by
  apply tendsto_subtype_rng.2
  have hex : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hd : Tendsto (fun t : ℝ => 1+Real.exp (-t)) atTop (nhds (1+0)) :=
    tendsto_const_nhds.add hex
  have hq := (tendsto_const_nhds (x := (1:ℝ))).div hd (by norm_num : (1:ℝ)+0 ≠ 0)
  change Tendsto (fun t : ℝ => 1/(1+Real.exp (-t))) atTop (nhds ((1:ℝ)/(1+0))) at hq
  have h' : Tendsto (fun t : ℝ => 1/(1+Real.exp (-t))) atTop (nhds (1:ℝ)) := by
    simpa only [add_zero,div_one] using hq
  apply h'.congr'
  apply Eventually.of_forall
  intro t
  change 1/(1+Real.exp (-t)) = (clock t half).val
  rw [clock_half,Real.exp_neg]
  have h : (Real.exp t) ≠ 0 := (Real.exp_pos t).ne'
  field_simp
  ring

theorem original_connecting_orbit (s : Sphere2) :
    Tendsto (fun t : ℝ => modelMap t (initial 0 0 s)) atBot (nhds ((0,0,0,s) : State)) ∧
    Tendsto (fun t : ℝ => modelMap t (initial 0 0 s)) atTop (nhds ((1,0,0,s) : State)) := by
  constructor
  · simpa [modelMap,initial] using half_limit_bot.prodMk_nhds (tendsto_const_nhds (x := ((0,0,s) : ℝ × ℝ × Sphere2)))
  · simpa [modelMap,initial] using half_limit_top.prodMk_nhds (tendsto_const_nhds (x := ((0,0,s) : ℝ × ℝ × Sphere2)))

theorem original_connecting_endpoints_fixed (s : Sphere2) (t : ℝ) :
    modelMap t (0,0,0,s) = (0,0,0,s) ∧ modelMap t (1,0,0,s) = (1,0,0,s) := by
  simp [modelMap,clock_fixed_left,clock_fixed_right]

end Poincare4D.R11F.R3.Reference
