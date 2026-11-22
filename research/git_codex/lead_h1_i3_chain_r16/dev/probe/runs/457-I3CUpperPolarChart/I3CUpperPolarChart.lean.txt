import I3CContourCompact

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped ContDiff

namespace Poincare4D.H1.Handle.I3C

def upperPolarDomain : Set (ℝ × ℝ) := Ioo (-(1/2 : ℝ)) (1/2) ×ˢ Ioo (-1) 1

def upperPolarTarget : Set ℂ := {z | 0 < z.im ∧ (1/2 : ℝ) < ‖z‖ ∧ ‖z‖ < 3/2}

def upperUnit (x : ℝ) : ℂ := ⟨x, Real.sqrt (1 - x^2)⟩

def upperPolar (p : ℝ × ℝ) : ℂ := (1 - p.1) • upperUnit p.2

def upperPolarInv (z : ℂ) : ℝ × ℝ := (1 - ‖z‖, z.re / ‖z‖)

theorem square_lt_one_of_mem_coordinate {x : ℝ} (hx : x ∈ Ioo (-1) 1) : x ^ 2 < 1 := by
  have h := mul_pos (show 0 < 1 - x by linarith [hx.2])
    (show 0 < 1 + x by linarith [hx.1])
  nlinarith

private theorem complex_norm_sq (w : ℂ) : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
  rw [Complex.sq_norm,Complex.normSq_apply,pow_two,pow_two]

theorem norm_upperUnit {x : ℝ} (hx : x ∈ Ioo (-1) 1) : ‖upperUnit x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [complex_norm_sq]
  change x ^ 2 + (Real.sqrt (1 - x ^ 2)) ^ 2 = 1 ^ 2
  rw [Real.sq_sqrt (sub_nonneg.mpr (square_lt_one_of_mem_coordinate hx).le)]
  ring

theorem norm_upperPolar {p : ℝ × ℝ} (hp : p ∈ upperPolarDomain) :
    ‖upperPolar p‖ = 1 - p.1 := by
  have h : 0 ≤ 1 - p.1 := by linarith [hp.1.2]
  rw [upperPolar,norm_smul,norm_upperUnit hp.2,Real.norm_eq_abs,abs_of_nonneg h,mul_one]

theorem upperPolar_closed_disk_iff {p : ℝ × ℝ} (hp : p ∈ upperPolarDomain) :
    upperPolar p ∈ closedBall (0 : ℂ) 1 ↔ 0 ≤ p.1 := by
  rw [mem_closedBall_zero_iff,norm_upperPolar hp]
  constructor <;> intro h <;> linarith

theorem upperPolarSphere_iff {p : ℝ × ℝ} (hp : p ∈ upperPolarDomain) :
    upperPolar p ∈ sphere (0 : ℂ) 1 ↔ p.1 = 0 := by
  rw [mem_sphere_zero_iff_norm,norm_upperPolar hp]
  constructor <;> intro h <;> linarith

theorem upperPolarTarget_open : IsOpen upperPolarTarget :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))

theorem upperPolar_maps : MapsTo upperPolar upperPolarDomain upperPolarTarget := by
  intro p hp
  refine ⟨?_,?_,?_⟩
  · change 0 < ((1 - p.1) • upperUnit p.2).im
    rw [Complex.smul_im]
    exact mul_pos (by linarith [hp.1.2]) (Real.sqrt_pos.mpr (sub_pos.mpr (square_lt_one_of_mem_coordinate hp.2)))
  · rw [norm_upperPolar hp]
    linarith [hp.1.2]
  · rw [norm_upperPolar hp]
    linarith [hp.1.1]

theorem upperPolarInv_maps : MapsTo upperPolarInv upperPolarTarget upperPolarDomain := by
  intro z hz
  have hn : 0 < ‖z‖ := by linarith [hz.2.1]
  have hSq : z.re ^ 2 < ‖z‖ ^ 2 := by
    have him : 0 < z.im := hz.1
    rw [complex_norm_sq]; exact lt_add_of_pos_right _ (by positivity : 0 < z.im ^ 2)
  have hA : |z.re| < ‖z‖ := by
    apply (sq_lt_sq₀ (abs_nonneg _) hn.le).mp
    rw [sq_abs]
    exact hSq
  have hRe := abs_lt.mp hA
  change (-(1/2 : ℝ) < 1 - ‖z‖ ∧ 1 - ‖z‖ < 1/2) ∧ (-1 < z.re / ‖z‖ ∧ z.re / ‖z‖ < 1)
  exact ⟨⟨by linarith [hz.2.2],by linarith [hz.2.1]⟩,
    ⟨(lt_div_iff₀ hn).mpr (by linarith [hRe.1]), (div_lt_iff₀ hn).mpr (by linarith [hRe.2])⟩⟩

theorem upperPolar_leftInv : LeftInvOn upperPolarInv upperPolar upperPolarDomain := by
  intro p hp
  apply Prod.ext
  · change 1 - ‖upperPolar p‖ = p.1
    rw [norm_upperPolar hp]; ring
  · change (upperPolar p).re / ‖upperPolar p‖ = p.2
    rw [norm_upperPolar hp,upperPolar,Complex.smul_re]
    change ((1 - p.1) * p.2) / (1 - p.1) = p.2
    have hn : (1 - p.1) ≠ 0 := by linarith [hp.1.2]
    field_simp

theorem upperPolar_rightInv : LeftInvOn upperPolar upperPolarInv upperPolarTarget := by
  intro z hz
  have hn : 0 < ‖z‖ := by linarith [hz.2.1]
  have hR : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := complex_norm_sq z
  have hSq : 1 - (z.re / ‖z‖) ^ 2 = (z.im / ‖z‖) ^ 2 := by
    field_simp [hn.ne']
    linarith only [hR]
  have hI : Real.sqrt (1 - (z.re / ‖z‖) ^ 2) = z.im / ‖z‖ := by
    rw [hSq,Real.sqrt_sq_eq_abs,abs_of_nonneg (div_nonneg hz.1.le hn.le)]
  apply Complex.ext
  · simp only [upperPolar,upperPolarInv,sub_sub_cancel, Complex.smul_re,upperUnit,smul_eq_mul]
    field_simp [hn.ne']
  · simp only [upperPolar,upperPolarInv,sub_sub_cancel, Complex.smul_im,upperUnit,hI,smul_eq_mul]
    field_simp [hn.ne']

theorem upperPolarInv_continuousOn : ContinuousOn upperPolarInv upperPolarTarget :=
  (continuous_const.sub continuous_norm).continuousOn.prodMk
    (Complex.continuous_re.continuousOn.div continuous_norm.continuousOn
      (fun _ hz => by linarith [hz.2.1]))

theorem upperPolar_contDiffOn : ContDiffOn ℝ ∞ upperPolar upperPolarDomain := by
  have h := (contDiff_const.sub contDiff_fst : ContDiff ℝ ∞ (fun p : ℝ × ℝ => 1 - p.1))
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Real.sqrt (1 - p.2 ^ 2)) upperPolarDomain := by
    intro p hp
    have haa : ContDiff ℝ ∞ (fun q : ℝ × ℝ => 1 - q.2 ^ 2) := contDiff_const.sub (contDiff_snd.pow 2)
    exact ((Real.contDiffAt_sqrt (sub_pos.mpr (square_lt_one_of_mem_coordinate hp.2)).ne').comp p
      haa.contDiffAt).contDiffWithinAt
  have hU : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => upperUnit p.2) upperPolarDomain :=
    Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn (contDiff_snd.contDiffOn.prodMk hs)
  exact h.contDiffOn.smul hU

end Poincare4D.H1.Handle.I3C
