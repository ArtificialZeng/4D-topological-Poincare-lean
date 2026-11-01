import CurvedLocalLinear

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualCurvedPhaseLocalImplicit
open Set Function Filter Metric Topology
open scoped ContDiff
open ActualCurvedTorusPhaseReduction

theorem curvedPhaseLocalImplicitTarget_holds : curvedPhaseLocalImplicitTarget := by
  intro beta hbeta hreal
  have hb := beta_im_ne_zero beta hbeta hreal
  let f : ℝ × Plane → Plane := fun x => phaseLift beta x.1 x.2
  have hc : ContDiffAt ℝ ∞ f (0,phaseBase) :=
    (phaseLift_joint_smooth beta).contDiffAt
  have hi : (fderiv ℝ f (0,phaseBase) ∘L
      ContinuousLinearMap.inr ℝ ℝ Plane).IsInvertible := by
    change (phasePartial beta (0,phaseBase)).IsInvertible
    rw [phasePartial_base]
    exact phaseJacobian_isInvertible beta hb
  let psi : ℝ → Plane := hc.implicitFunction (by simp) hi
  have hpsi0 : psi 0 = phaseBase := hc.implicitFunction_apply_self (by simp) hi
  have hpsismooth : ContDiffAt ℝ ∞ psi 0 :=
    hc.contDiffAt_implicitFunction (by simp) hi
  have hf0 : f (0,phaseBase) = (0,0) := phaseLift_zero beta hreal
  have hroot : ∀ᶠ epsilon in 𝓝 (0 : ℝ),
      phaseLift beta epsilon (psi epsilon) = (0,0) := by
    simpa only [hf0] using hc.eventually_apply_implicitFunction (by simp) hi
  have hlocal : ∀ᶠ x : ℝ × Plane in 𝓝 (0,phaseBase),
      phaseLift beta x.1 x.2 = (0,0) ↔ x.2 = psi x.1 := by
    filter_upwards [hc.eventually_apply_eq_iff_implicitFunction (by simp) hi] with x hx
    change f x = f (0,phaseBase) ↔ psi x.1 = x.2 at hx
    rw [hf0] at hx
    exact hx.trans eq_comm
  have hroom : ∀ᶠ x : ℝ × Plane in 𝓝 (0,phaseBase),
      (phaseLift beta x.1 x.2 = (0,0) ↔ x.2 = psi x.1) ∧
      (phasePartial beta x).IsInvertible :=
    hlocal.and (phasePartial_regular_near beta hb)
  obtain ⟨rho,hrho,hrho_room⟩ := Metric.mem_nhds_iff.mp hroom
  let r : ℝ := min (rho/2) (min (Real.pi/8) (1/8))
  have hr : 0 < r := by
    dsimp [r]
    exact lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hr_rho : r < rho :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr_small : r < min (Real.pi/4) (1/4) := by
    have hpi : r ≤ Real.pi/8 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hone : r ≤ 1/8 := le_trans (min_le_right _ _) (min_le_right _ _)
    exact lt_min (by linarith [Real.pi_pos]) (by linarith)
  have hlocbranch : ∀ᶠ epsilon in 𝓝 (0 : ℝ), psi epsilon ∈ ball phaseBase r := by
    have h := hpsismooth.continuousAt.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))
    simpa only [hpsi0,Metric.mem_ball] using h
  have hc1 : ∀ᶠ epsilon in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 psi epsilon :=
    (hpsismooth.of_le (by simp)).eventually (by simp)
  have heps : ∀ᶠ epsilon in 𝓝 (0 : ℝ), |epsilon| < rho := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hrho] with epsilon hepsilon
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using hepsilon
  obtain ⟨eta,heta,heta_good⟩ := Metric.mem_nhds_iff.mp
    ((heps.and hlocbranch).and (hc1.and hroot))
  let delta : ℝ := min (eta/2) (1/2)
  have hd : 0 < delta := lt_min (by positivity) (by norm_num)
  have hdeta : delta < eta := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hdone : delta < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have good (epsilon : ℝ) (he : epsilon ∈ Ioo (-delta) delta) :
      (|epsilon| < rho ∧ psi epsilon ∈ ball phaseBase r) ∧
      (ContDiffAt ℝ 1 psi epsilon ∧ phaseLift beta epsilon (psi epsilon) = (0,0)) := by
    apply heta_good
    change dist epsilon 0 < eta
    rw [Real.dist_eq,sub_zero]
    exact lt_trans (abs_lt.mpr he) hdeta
  have room (epsilon : ℝ) (he : epsilon ∈ Ioo (-delta) delta)
      (p : Plane) (hp : p ∈ ball phaseBase r) :
      (phaseLift beta epsilon p = (0,0) ↔ p = psi epsilon) ∧
      (phasePartial beta (epsilon,p)).IsInvertible := by
    have hball : (epsilon,p) ∈ ball (0,phaseBase) rho := by
      change dist (epsilon,p) (0,phaseBase) < rho
      rw [Prod.dist_eq,Real.dist_eq,sub_zero,max_lt_iff]
      exact ⟨(good epsilon he).1.1,lt_trans hp hr_rho⟩
    simpa only [Set.mem_ofPred_eq] using hrho_room hball
  exact ⟨{
    delta := delta
    delta_pos := hd
    delta_lt_one := hdone
    radius := r
    radius_pos := hr
    radius_small := hr_small
    branch := psi
    branch_zero := hpsi0
    branch_smooth_zero := hpsismooth
    branch_c1 := fun epsilon he => (good epsilon he).2.1
    branch_in_ball := fun epsilon he => (good epsilon he).1.2
    root := fun epsilon he => (good epsilon he).2.2
    unique := fun epsilon he p hp => (room epsilon he p hp).1
    regular := fun epsilon he => by
      rw [←phasePartial_eq_fderiv]
      exact (room epsilon he (psi epsilon) (good epsilon he).1.2).2
  }⟩
end Poincare4D.ActualCurvedPhaseLocalImplicit
