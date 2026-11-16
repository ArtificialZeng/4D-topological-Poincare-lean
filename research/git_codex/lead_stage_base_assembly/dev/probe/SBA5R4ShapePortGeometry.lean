import SBA5R4ShapePortCoordinates
noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.SBA5.R4
open GlobalSelfPlumbing (normalRadius portRadius)
open ThreeStageSmoothAtlas
variable {n : ℕ}

theorem port_outside_base_free (a : FiniteKinkPorts.Label n) (b : ℂ)
    (hd : portRadius < dist b (FiniteKinkPorts.center a))
    (hu : dist b (FiniteKinkPorts.center a) < 1/2) : b ∈ FiniteKinkAtlas.freeBase n := by
  have hb := outside_mem hd.le hu
  refine ⟨cReg_norm_lt (a := a) (p := (b,0)) hu,?_⟩
  intro a'
  have hge : portRadius ≤ dist b (FiniteKinkPorts.center a') := by
    by_contra h
    exact hb.2 (mem_iUnion.mpr ⟨a',mem_ball.mpr (lt_of_not_ge h)⟩)
  by_contra h
  have heq : a = a' := label_eq_of_close hu (le_antisymm (le_of_not_gt h) hge)
  subst a'
  exact (not_le_of_gt hd) (le_of_not_gt h)

theorem port_center_window (a : FiniteKinkPorts.Label n) (b : ℂ)
    (hl : normalRadius < dist b (FiniteKinkPorts.center a))
    (hh : dist b (FiniteKinkPorts.center a) ≤ portRadius) :
    ∃ c : ℂ, ∃ r : ℝ, dist c (FiniteKinkPorts.center a) = portRadius ∧
      0 < r ∧ r < normalRadius ∧ dist b c < r := by
  let z := b-FiniteKinkPorts.center a
  let d := ‖z‖
  have hd : 0 < d := by change 0 < ‖b-FiniteKinkPorts.center a‖; rw [← dist_eq_norm]; linarith [show 0 < normalRadius by norm_num [normalRadius]]
  have hdl : normalRadius < d := by simpa only [d,z,dist_eq_norm] using hl
  have hdu : d ≤ portRadius := by simpa only [d,z,dist_eq_norm] using hh
  let c := FiniteKinkPorts.center a + (portRadius/d) • z
  have hc : dist c (FiniteKinkPorts.center a) = portRadius := by
    dsimp only [c]
    rw [dist_eq_norm,add_sub_cancel_left]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (by norm_num [portRadius]) hd)]
    change portRadius/d*d = portRadius
    exact div_mul_cancel₀ _ hd.ne'
  have hbc : dist b c = portRadius-d := by
    have he : b-c = (1-portRadius/d) • z := by
      rw [sub_smul,one_smul]
      dsimp only [c,z]
      abel
    rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs]
    have hle : 1-portRadius/d ≤ 0 := by have hdv : (1 : ℝ) ≤ portRadius/d := (le_div_iff₀ hd).mpr (by simpa using hdu); linarith
    rw [abs_of_nonpos hle]
    change -(1-portRadius/d)*d = portRadius-d
    rw [neg_sub,sub_mul,div_mul_cancel₀ _ hd.ne',one_mul]
  let r := (normalRadius+portRadius-d)/2
  have hr : 0 < r := by dsimp [r]; norm_num [normalRadius,portRadius] at hdl hdu ⊢; linarith
  have hrr : r < normalRadius := by dsimp [r]; norm_num [normalRadius,portRadius] at hdl ⊢; linarith
  refine ⟨c,r,hc,hr,hrr,?_⟩
  rw [hbc]
  dsimp [r]
  norm_num [normalRadius,portRadius] at hdl ⊢
  linarith
end Poincare4D.SBA5.R4
