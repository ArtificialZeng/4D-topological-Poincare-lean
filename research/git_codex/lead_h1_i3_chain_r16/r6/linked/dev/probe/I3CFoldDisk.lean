import I3CDiskCenter

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Topology
open scoped ContDiff

namespace Poincare4D.H1.Handle.I3C

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Project stereographic coordinates onto the flat disk. The restriction
to the closed disk is bijective, and the other sheet accumulates at zero. -/
def foldDisk (z : E) : E := (2/(1+‖z‖^2)) • z

theorem foldDisk_smooth : ContDiff ℝ ∞ (foldDisk : E → E) :=
  (contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ)) (fun _ => by positivity)).smul contDiff_id

theorem foldDisk_norm (z : E) : ‖foldDisk z‖ = 2*‖z‖/(1+‖z‖^2) := by
  rw [foldDisk,norm_smul,Real.norm_of_nonneg (by positivity)]
  ring

theorem foldDisk_norm_le_one (z : E) : ‖foldDisk z‖ ≤ 1 := by
  rw [foldDisk_norm,div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (‖z‖-1)]

theorem foldDisk_norm_eq_one (z : E) : ‖foldDisk z‖ = 1 ↔ ‖z‖ = 1 := by
  rw [foldDisk_norm,div_eq_iff (by positivity)]
  constructor
  · intro h
    have e : (‖z‖-1)^2 = 0 := by nlinarith
    have ee : (‖z‖-1)*(‖z‖-1) = 0 := by simpa only [pow_two] using e
    exact sub_eq_zero.mp ((mul_eq_zero.mp ee).elim id id)
  · intro h
    norm_num [h]

theorem foldDisk_circle {z : E} (hz : ‖z‖ = 1) : foldDisk z = z := by
  norm_num [foldDisk,hz]

theorem foldDisk_maps : MapsTo (foldDisk : E → E) univ (closedBall 0 1) :=
  fun z _ => mem_closedBall_zero_iff.mpr (foldDisk_norm_le_one z)

private theorem radialFold_strictMono :
    StrictMonoOn (fun r : ℝ => 2*r/(1+r^2)) (Icc 0 1) := by
  intro x hx y hy hxy
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hm : 0 < 1-x*y := by nlinarith [mul_le_mul_of_nonneg_right hx.2 hy.1,
    mul_le_mul_of_nonneg_left hy.2 hx.1]
  nlinarith [mul_pos (sub_pos.mpr hxy) hm]

theorem foldDisk_injOn : InjOn (foldDisk : E → E) (closedBall 0 1) := by
  intro z hz w hw he
  have hNorm := congrArg norm he
  rw [foldDisk_norm,foldDisk_norm] at hNorm
  have hr := radialFold_strictMono.injOn
    ⟨norm_nonneg z,mem_closedBall_zero_iff.mp hz⟩ ⟨norm_nonneg w,mem_closedBall_zero_iff.mp hw⟩ hNorm
  change (2/(1+‖z‖^2)) • z = (2/(1+‖w‖^2)) • w at he
  rw [← hr] at he
  have hh := congrArg (fun u : E => (2/(1+‖z‖^2):ℝ)⁻¹ • u) he
  simpa only [inv_smul_smul₀ (by positivity : (2/(1+‖z‖^2):ℝ) ≠ 0)] using hh

theorem foldDisk_surjOn : SurjOn (foldDisk : E → E) (closedBall 0 1) (closedBall 0 1) := by
  intro z hz
  by_cases h0 : z = 0
  · subst z
    exact ⟨0,mem_closedBall_self (by norm_num),by simp [foldDisk]⟩
  let f := fun r : ℝ => 2*r/(1+r^2)
  have hf : Continuous f := continuous_const.mul continuous_id |>.div
    (continuous_const.add (continuous_id.pow 2)) (fun _ => by positivity)
  have hRange : Icc (f 0) (f 1) ⊆ f '' Icc 0 1 :=
    intermediate_value_Icc (by norm_num) hf.continuousOn
  obtain ⟨r,hr,he⟩ := hRange (show ‖z‖ ∈ Icc (f 0) (f 1) by
    norm_num [f]
    exact mem_closedBall_zero_iff.mp hz)
  let w := (r/‖z‖) • z
  have hw : ‖w‖ = r := by
    rw [norm_smul,Real.norm_of_nonneg (div_nonneg hr.1 (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h0)]
  refine ⟨w,mem_closedBall_zero_iff.mpr (hw.symm ▸ hr.2),?_⟩
  rw [foldDisk,hw,show w = (r/‖z‖) • z from rfl,smul_smul]
  have hc : (2/(1+r^2)) * (r/‖z‖) = 1 := by
    change 2*r/(1+r^2) = ‖z‖ at he
    rw [← he]
    field_simp [show (1+r^2:ℝ) ≠ 0 by positivity]
    have hn := norm_ne_zero_iff.mpr h0
    rw [← he] at hn
    have hr0 : r ≠ 0 := fun h => hn (by simp [h])
    field_simp [hr0]
  rw [hc,one_smul]

theorem foldDisk_fderiv (z v : E) :
    fderiv ℝ foldDisk z v =
      (2/(1+‖z‖^2)) • v - (4 * inner ℝ z v/(1+‖z‖^2)^2) • z := by
  let r := ‖z‖^2
  have hRatio : HasDerivAt (fun t : ℝ => 2/(1+t)) (-2/(1+r)^2) r := by
    have hh := (hasDerivAt_const r (2:ℝ)).div
      ((hasDerivAt_id r).const_add 1) (by dsimp [r]; positivity)
    convert hh using 1
    · rfl
    · simp
  have hs := hRatio.comp_hasFDerivAt z (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hd := (hs.smul (hasFDerivAt_id z)).fderiv
  rw [show fderiv ℝ (foldDisk : E → E) z = _ from hd]
  simp only [add_apply,smul_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,innerSL_apply_apply,Function.comp_apply,id_eq]
  simp only [smul_eq_mul]
  rw [sub_eq_add_neg,← neg_smul]
  congr 2
  dsimp [r]
  ring

theorem foldDisk_rank {z : E} (hz : ‖z‖ ≠ 1) : Injective (fderiv ℝ foldDisk z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  rw [foldDisk_fderiv] at hv
  have hp : 0 < (1+‖z‖^2 : ℝ) := by positivity
  have hn : (1-‖z‖^2 : ℝ) ≠ 0 := by
    intro h
    have hh : (‖z‖-1)*(‖z‖+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hh with h | h
    · exact hz (sub_eq_zero.mp h)
    · linarith [norm_nonneg z]
  have hI := congrArg (inner ℝ z) hv
  simp only [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,inner_zero_right] at hI
  have hPair : (1-‖z‖^2) * inner ℝ z v = 0 := by
    field_simp [hp.ne'] at hI
    nlinarith
  have hZero := (mul_eq_zero.mp hPair).resolve_left hn
  rw [hZero,mul_zero,zero_div,zero_smul,sub_zero] at hv
  exact (smul_eq_zero.mp hv).resolve_left (by positivity)

theorem foldDisk_fderiv_radial_zero {z : E} (hz : ‖z‖ = 1) :
    fderiv ℝ foldDisk z z = 0 := by
  rw [foldDisk_fderiv,real_inner_self_eq_norm_sq,hz]
  norm_num

theorem foldDisk_norm_le_inverse {z : E} (hz : 0 < ‖z‖) : ‖foldDisk z‖ ≤ 2/‖z‖ := by
  rw [foldDisk_norm,div_le_div_iff₀ (by positivity) hz]
  nlinarith

end Poincare4D.H1.Handle.I3C
