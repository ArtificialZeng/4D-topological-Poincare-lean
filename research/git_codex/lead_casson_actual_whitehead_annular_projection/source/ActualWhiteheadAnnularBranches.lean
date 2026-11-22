import ActualWhiteheadAnnularCore

noncomputable section
set_option autoImplicit false
open Set Function Topology Real

namespace Poincare4D.ActualDesignDatum
open BingShrinking.Whitehead

/-- The affine inverse of the original angular read on each straight side. -/
def annularStraightPhase (u r : ℝ) : ℝ :=
  if u = 1 then (r+3*π-3/4)/4 else (9*π-3/4-r)/4

/-- The affine inverse of the original angle on hook A. -/
def annularHookPhase (w : ℝ) : ℝ := cA-w/κH

def annularStraightChart (u r : ℝ) : ℝ × ℝ := (r,u/8)

def annularHookChart (w : ℝ) : ℝ × ℝ := (15/128+spanD*Real.cos w,Real.sin w/4)

def annularChartRead (x : ℝ × ℝ) : Real.Angle × ℝ := ((x.1 : Real.Angle),x.2)

theorem annularSignedCore_eq_tubeChart (b : Bool) (s : Real.Angle) :
    annularSignedCore b s = annularMirror b (tubeChart (s,0)) := by
  cases b
  · simpa [annularSignedCore,annularMirror,annularZeroTubeParameter] using
      prototypeTube_holds.1 (annularZeroTubeParameter s)
  · simpa [annularSignedCore,annularMirror,annularZeroTubeParameter] using
      prototypeTube_holds.2 (annularZeroTubeParameter s)

theorem original_annular_straight_source (b : Bool) {u r : ℝ} (hu : u = 1 ∨ u = -1)
    (hr : r ∈ Ioo (15/128 : ℝ) (1/8)) :
    annularSignedCore b (annularStraightPhase u r : Real.Angle) = annularSignedEdge b (r,u) := by
  rw [annularSignedCore_eq_tubeChart,annularSignedEdge,Function.comp_apply]
  congr 1
  obtain ⟨hl,hh⟩ := hr
  rcases hu with rfl | rfl
  · have hI := tubeChart_zero_arcI (σ := (r+3*π-3/4)/4)
      (by unfold sW4; linarith) (by unfold sW1; linarith [pi_gt'])
    have hθ : ΘI ((r+3*π-3/4)/4) = r := by unfold ΘI; ring
    simpa [annularStraightPhase,hθ] using hI
  · have hIII := tubeChart_zero_arcIII (σ := (9*π-3/4-r)/4)
      (by unfold sW2; linarith [pi_gt']) (by unfold sW3; linarith)
    have hθ : ΘIII ((9*π-3/4-r)/4) = r := by unfold ΘIII; ring
    have hn : (-1 : ℝ) ≠ 1 := by norm_num
    simpa [annularStraightPhase,hn,hθ] using hIII

theorem original_annular_hook_source (b : Bool) {w : ℝ}
    (hw : w ∈ Ioo (-(π/2)) (π/2)) :
    annularSignedCore b (annularHookPhase w : Real.Angle) =
      annularSignedEdge b (spanB+spanCap (Real.sin w),Real.sin w) := by
  have h₁ : -(LH/2) < w/κH := (lt_div_iff₀ κH_pos).mpr (by
    calc -(LH/2) * κH = -(π/2) := by
          rw [show -(LH/2) * κH = -(κH*LH/2) by ring,κH_mul_LH]
      _ < w := hw.1)
  have h₂ : w/κH < LH/2 := (div_lt_iff₀ κH_pos).mpr (by
    calc w < π/2 := hw.2
      _ = (LH/2)*κH := by rw [show (LH/2)*κH = κH*LH/2 by ring,κH_mul_LH])
  have hL : sW1 ≤ annularHookPhase w := by unfold annularHookPhase cA; linarith
  have hR : annularHookPhase w ≤ sW2 := by rw [sW2_eq]; unfold annularHookPhase cA; linarith
  have hφ : φA (annularHookPhase w) = w := by
    unfold φA annularHookPhase
    field_simp [κH_pos.ne']
    ring
  rw [annularSignedCore_eq_tubeChart,annularSignedEdge,Function.comp_apply,
    tubeChart_zero_hookA hL hR,hφ]

theorem original_annular_straight_chart (b : Bool) {u r : ℝ} (hu : u = 1 ∨ u = -1)
    (hr : r ∈ Ioo (15/128 : ℝ) (1/8)) :
    annularProjectedCore b (annularStraightPhase u r : Real.Angle) =
      annularChartRead (annularStraightChart u r) := by
  change annularSignedProjection b (annularSignedCore b _) = _
  rw [original_annular_straight_source b hu hr,annular_signedEdge_projection]
  refine Prod.ext rfl ?_
  exact (annular_low_high_height r u 0 ⟨by linarith [hr.1],hr.2.le⟩).1

theorem original_annular_hook_chart (b : Bool) {w : ℝ} (hw : w ∈ Ioo (-(π/2)) (π/2)) :
    annularProjectedCore b (annularHookPhase w : Real.Angle) = annularChartRead (annularHookChart w) := by
  let r : ℝ := 15/128+spanCap (Real.sin w)
  have hr : r ∈ Icc (-(1/8) : ℝ) (1/8) := by
    have h₁ := spanCap_nonneg (Real.sin w)
    have h₂ := spanCap_le (Real.sin w)
    unfold spanD at h₂
    change -(1/8) ≤ r ∧ r ≤ 1/8
    constructor <;> dsimp [r] <;> linarith
  have hcos : spanCap (Real.sin w) = spanD * Real.cos w := by
    rw [spanCap,← Real.cos_eq_sqrt_one_sub_sin_sq hw.1.le hw.2.le]
  change annularSignedProjection b (annularSignedCore b _) = _
  rw [original_annular_hook_source b hw,annular_signedEdge_projection]
  have hp : spanB+spanCap (Real.sin w) = r+2*π := by unfold spanB r; ring
  rw [hp]
  refine Prod.ext ?_ (annular_low_high_height r 0 (Real.sin w) hr).2
  change ((r+2*π : ℝ) : Real.Angle) = ((15/128+spanD*Real.cos w : ℝ) : Real.Angle)
  rw [Real.Angle.coe_add,Real.Angle.coe_two_pi,add_zero]
  dsimp [r]
  rw [hcos]

theorem annularCrossPhase_mem_open : annularCrossPhase ∈ Ioo (15/128 : ℝ) (1/8) := by
  have h0 := Real.sqrt_nonneg (1-(1/2 : ℝ)^2)
  have h2 := Real.sq_sqrt (show 0 ≤ 1-(1/2 : ℝ)^2 by norm_num)
  have h1 : Real.sqrt (1-(1/2 : ℝ)^2) < 1 := by
    by_contra! h
    nlinarith [sq_nonneg (Real.sqrt (1-(1/2 : ℝ)^2)-1)]
  have hpos : 0 < Real.sqrt (1-(1/2 : ℝ)^2) := by
    by_contra! h
    have hz := le_antisymm h h0
    rw [hz] at h2
    norm_num at h2
  change (15/128 : ℝ) < annularCrossPhase ∧ annularCrossPhase < 1/8
  unfold annularCrossPhase spanCap spanD
  constructor <;> linarith

theorem annular_cross_hook_argument {u : ℝ} (hu : u = 1 ∨ u = -1) :
    u*(π/6) ∈ Ioo (-(π/2)) (π/2) ∧ Real.sin (u*(π/6)) = u/2 := by
  rcases hu with rfl | rfl
  · constructor
    · change -(π/2) < 1*(π/6) ∧ 1*(π/6) < π/2
      constructor <;> linarith [pi_gt']
    · simp [Real.sin_pi_div_six]
  · constructor
    · change -(π/2) < -1*(π/6) ∧ -1*(π/6) < π/2
      constructor <;> linarith [pi_gt']
    · rw [neg_one_mul,Real.sin_neg,Real.sin_pi_div_six]
      norm_num

theorem annular_original_cross_sources (b : Bool) {u : ℝ} (hu : u = 1 ∨ u = -1) :
    annularSignedCore b (annularStraightPhase u annularCrossPhase : Real.Angle) =
        annularSignedEdge b (annularLowSource u) ∧
    annularSignedCore b (annularHookPhase (u*(π/6)) : Real.Angle) =
        annularSignedEdge b (annularHighSource u) := by
  obtain ⟨hw,hs⟩ := annular_cross_hook_argument hu
  have hCap : spanCap (u/2) = spanCap (1/2) := by
    rcases hu with rfl | rfl
    · rfl
    · unfold spanCap
      rw [show ((-1 : ℝ)/2)^2 = (1/2)^2 by norm_num]
  have hR : spanB+spanCap (u/2) = annularCrossPhase+2*π := by
    rw [hCap]
    unfold spanB annularCrossPhase
    ring
  refine ⟨original_annular_straight_source b hu annularCrossPhase_mem_open,?_⟩
  rw [original_annular_hook_source b hw,hs,hR,annularHighSource]

theorem annular_straight_derivative (u r : ℝ) :
    HasDerivAt (annularStraightChart u) (1,0) r :=
  (hasDerivAt_id r).prodMk (hasDerivAt_const r (u/8))

theorem annular_hook_derivative (w : ℝ) :
    HasDerivAt annularHookChart (-spanD*Real.sin w,Real.cos w/4) w := by
  unfold annularHookChart
  have h := (hasDerivAt_const w (15/128 : ℝ)).add ((Real.hasDerivAt_cos w).const_mul spanD)
  rw [show -spanD*Real.sin w = 0+spanD*(-Real.sin w) by ring]
  exact h.prodMk ((Real.hasDerivAt_sin w).div_const 4)

/-- The two exact local reads of the original signed core cross transversely
in their shared real angular lift. The determinant uses the displayed
straight and hook arc parameters. -/
theorem original_annular_cross_transverse {u : ℝ} (hu : u = 1 ∨ u = -1) :
    let w := u*(π/6)
    HasDerivAt (annularStraightChart u) (1,0) annularCrossPhase ∧
    HasDerivAt annularHookChart (-spanD*Real.sin w,Real.cos w/4) w ∧
    0 < (1 : ℝ)*(Real.cos w/4) - 0*(-spanD*Real.sin w) := by
  obtain ⟨hw,_⟩ := annular_cross_hook_argument hu
  have hcos := Real.cos_pos_of_mem_Ioo hw
  exact ⟨annular_straight_derivative u _,annular_hook_derivative _,by linarith⟩

end Poincare4D.ActualDesignDatum
