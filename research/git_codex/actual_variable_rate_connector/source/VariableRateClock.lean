import VariableRateSpeedTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Classical
namespace Poincare4D.VariableRateClock
open VariableRateSpeedTargets

/-- Compact departure from speed1 supplies the actual finite global upper
bound needed for the reciprocal integral to cover the whole real line. -/
theorem compact_speed_bound {v : ℝ→ℝ} (hv : Continuous v)
    (hc : IsCompact (tsupport (fun u=>v u-1))) : ∃M : ℝ,0<M ∧ ∀u,v u≤M := by
  obtain ⟨b,hb⟩ := (hc.image hv).bddAbove
  refine ⟨max 1 b,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro u
  by_cases hu : u∈tsupport (fun u=>v u-1)
  · exact (hb ⟨u,hu,rfl⟩).trans (le_max_right _ _)
  · have hz := image_eq_zero_of_notMem_tsupport hu
    have he : v u=1 := sub_eq_zero.mp hz
    rw [he]
    exact le_max_left _ _

/-- Source-faithful DS179 reciprocal-integral construction, specialized to
actual scalar speed and strengthened to a GLOBAL C-infinity inverse. -/
theorem exists_integral_clock (v : ℝ→ℝ) (a : ℝ) (hs : ContDiff ℝ ∞ v)
    (hp : ∀u,0<v u) (hc : IsCompact (tsupport (fun u=>v u-1))) :
    ∃tau lam : ℝ→ℝ,IntegralClock v a tau lam := by
  obtain ⟨M,hM,hbound⟩ := compact_speed_bound hs.continuous hc
  let psi : ℝ→ℝ := fun u=>(v u)⁻¹
  have hpsi : ContDiff ℝ ∞ psi := hs.inv (fun u=>(hp u).ne')
  have hpsipos : ∀u,0<psi u := fun u=>inv_pos.mpr (hp u)
  have hpsilow : ∀u,M⁻¹≤psi u := fun u=>inv_anti₀ (hp u) (hbound u)
  let tau : ℝ→ℝ := fun u=>∫s in a..u,psi s
  have hd : ∀u,HasDerivAt tau (psi u) u := fun u=>
    intervalIntegral.integral_hasDerivAt_right (hpsi.continuous.intervalIntegrable _ _)
      (hpsi.continuous.stronglyMeasurableAtFilter _ _) hpsi.continuous.continuousAt
  have htaua : tau a=0 := by simp [tau]
  have htauc : Continuous tau := continuous_iff_continuousAt.mpr (fun u=>(hd u).continuousAt)
  have htaud : Differentiable ℝ tau := fun u=>(hd u).differentiableAt
  have htaus : ContDiff ℝ ∞ tau := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨htaud,?_⟩
    have he : deriv tau=psi := funext (fun u=>(hd u).deriv)
    rwa [he]
  have hmono : StrictMono tau := strictMono_of_deriv_pos (fun u=>by rw [(hd u).deriv];exact hpsipos u)
  have hlow : ∀u w,u≤w→M⁻¹*(w-u)≤tau w-tau u := fun u w huw=>
    Convex.mul_sub_le_image_sub_of_le_deriv convex_univ htauc.continuousOn htaud.differentiableOn
      (fun z _=>by rw [(hd z).deriv];exact hpsilow z) u (mem_univ _) w (mem_univ _) huw
  have hshiftTop : Tendsto (fun u : ℝ=>u-a) atTop atTop := le_of_eq (map_sub_atTop_eq a)
  have hshiftBot : Tendsto (fun u : ℝ=>u-a) atBot atBot := le_of_eq (map_sub_atTop_eq (α:=ℝᵒᵈ) a)
  have htop : Tendsto tau atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (hshiftTop.const_mul_atTop (inv_pos.mpr hM))
    filter_upwards [eventually_ge_atTop a] with u hu
    have H := hlow a u hu
    rw [htaua] at H
    simpa only [sub_zero] using H
  have hbot : Tendsto tau atBot atBot := by
    apply tendsto_atBot_mono' atBot _ (hshiftBot.const_mul_atBot (inv_pos.mpr hM))
    filter_upwards [eventually_le_atBot a] with u hu
    have H := hlow u a hu
    rw [htaua] at H
    linarith
  have hsurj : Surjective tau := htauc.surjective htop hbot
  let e : ℝ≃oℝ := StrictMono.orderIsoOfSurjective tau hmono hsurj
  let lam : ℝ→ℝ := e.symm
  have hright : ∀t,tau (lam t)=t := fun t=>e.apply_symm_apply t
  have hleft : ∀u,lam (tau u)=u := fun u=>e.symm_apply_apply u
  have hderiv : ∀t,HasDerivAt lam (v (lam t)) t := by
    intro t
    have H := HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt
      (hd (lam t)) (hpsipos _).ne' (Eventually.of_forall hright)
    simpa only [psi,inv_inv] using H
  have hlams : ContDiff ℝ ∞ lam := e.toHomeomorph.contDiff_symm_deriv
    (fun u=>(hpsipos u).ne') hd htaus
  refine ⟨tau,lam,{
    formula := fun u=>rfl
    smoothTau := htaus
    smoothLam := hlams
    strictTau := hmono
    strictLam := e.symm.strictMono
    right := hright
    left := hleft
    initialTau := htaua
    initialLam := ?_
    derivative := hderiv }⟩
  exact hmono.injective (by rw [hright,htaua])

#print axioms exists_integral_clock
end Poincare4D.VariableRateClock
