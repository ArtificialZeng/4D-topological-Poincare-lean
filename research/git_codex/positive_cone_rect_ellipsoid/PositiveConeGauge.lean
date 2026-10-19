import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.UnitInterval

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped NNReal

namespace Poincare4D.PositiveConeGauge

abbrev Cone (m : ℕ) := EuclideanSpace ℝ (Fin m) × ℝ≥0

variable {m : ℕ}

def energy (w : Cone m) : ℝ := ‖w.1‖^2 + 2*(w.2:ℝ)
def gauge (r₀ h : ℝ) (w : Cone m) : ℝ :=
  max (‖w.1‖/r₀) (Real.sqrt ((w.2:ℝ)/h))

def dilate (a : ℝ) (w : Cone m) : Cone m :=
  (a • w.1, ⟨a^2*(w.2:ℝ),mul_nonneg (sq_nonneg a) w.2.property⟩)

def alpha (r₀ h r₁ : ℝ) (w : Cone m) : ℝ :=
  if w=0 then 1 else r₁*gauge r₀ h w / Real.sqrt (energy w)

def factor (r₀ h r₁ : ℝ) (s : unitInterval) (w : Cone m) : ℝ :=
  (1-(s:ℝ))+(s:ℝ)*alpha r₀ h r₁ w

def forward (r₀ h r₁ : ℝ) (s : unitInterval) (w : Cone m) : Cone m :=
  dilate (factor r₀ h r₁ s w) w

def backward (r₀ h r₁ : ℝ) (s : unitInterval) (w : Cone m) : Cone m :=
  dilate (factor r₀ h r₁ s w)⁻¹ w

def rectangle (r₀ h : ℝ) : Set (Cone m) := {w | ‖w.1‖ ≤ r₀ ∧ (w.2:ℝ) ≤ h}
def ellipsoid (r₁ : ℝ) : Set (Cone m) := {w | energy w ≤ r₁^2}

@[simp] theorem dilate_zero (a : ℝ) : dilate a (0 : Cone m) = 0 := by
  apply Prod.ext
  · change a • (0 : EuclideanSpace ℝ (Fin m)) = 0
    simp
  · apply NNReal.eq
    change a^2*(0:ℝ)=0
    ring

@[simp] theorem forward_zero (r₀ h r₁ : ℝ) (s : unitInterval) :
    forward r₀ h r₁ s (0 : Cone m) = 0 := dilate_zero _

@[simp] theorem backward_zero (r₀ h r₁ : ℝ) (s : unitInterval) :
    backward r₀ h r₁ s (0 : Cone m) = 0 := dilate_zero _

@[simp] theorem dilate_one (w : Cone m) : dilate 1 w = w := by
  apply Prod.ext
  · change (1:ℝ) • w.1 = w.1
    simp
  · apply NNReal.eq
    change (1:ℝ)^2*(w.2:ℝ)=(w.2:ℝ)
    ring

@[simp] theorem dilate_dilate (a b : ℝ) (w : Cone m) :
    dilate a (dilate b w) = dilate (a*b) w := by
  apply Prod.ext
  · simp [dilate, smul_smul]
  · apply NNReal.eq
    change a^2*(b^2*(w.2:ℝ))=(a*b)^2*(w.2:ℝ)
    ring

@[simp] theorem forward_zero_time (r₀ h r₁ : ℝ) (w : Cone m) :
    forward r₀ h r₁ 0 w = w := by
  simp [forward, factor]

theorem energy_nonneg (w : Cone m) : 0 ≤ energy w := by
  unfold energy
  positivity

@[simp] theorem energy_zero : energy (0 : Cone m) = 0 := by simp [energy]

@[simp] theorem energy_eq_zero_iff (w : Cone m) : energy w = 0 ↔ w=0 := by
  constructor
  · intro hw
    have ht := w.2.property
    have hsq := sq_nonneg ‖w.1‖
    have hv : ‖w.1‖=0 := by
      have hz : ‖w.1‖^2=0 := by
        apply le_antisymm _ (sq_nonneg _)
        exact (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ)≤2) w.2.property)).trans hw.le
      exact sq_eq_zero_iff.mp hz
    apply Prod.ext
    · exact norm_eq_zero.mp hv
    · apply NNReal.eq
      change (w.2:ℝ)=0
      dsimp [energy] at hw
      nlinarith
  · rintro rfl
    exact energy_zero

theorem energy_pos (w : Cone m) (hw : w≠0) : 0 < energy w :=
  lt_of_le_of_ne (energy_nonneg w) (Ne.symm (mt (energy_eq_zero_iff w).mp hw))

theorem energy_dilate (a : ℝ) (w : Cone m) :
    energy (dilate a w) = a^2*energy w := by
  change ‖a • w.1‖^2+2*(a^2*(w.2:ℝ))=a^2*(‖w.1‖^2+2*(w.2:ℝ))
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem dilate_ne_zero (a : ℝ) (ha : a≠0) (w : Cone m) (hw : w≠0) :
    dilate a w ≠ 0 := by
  intro h
  have he := congrArg energy h
  rw [energy_dilate, energy_zero] at he
  exact (mul_ne_zero (pow_ne_zero 2 ha) (ne_of_gt (energy_pos w hw))) he

theorem gauge_nonneg (r₀ h : ℝ) (w : Cone m) : 0 ≤ gauge r₀ h w :=
  (Real.sqrt_nonneg _).trans (le_max_right _ _)

@[simp] theorem gauge_zero (r₀ h : ℝ) : gauge r₀ h (0 : Cone m) = 0 := by
  simp [gauge]

theorem gauge_dilate (r₀ h a : ℝ) (ha : 0≤a) (w : Cone m) :
    gauge r₀ h (dilate a w) = a*gauge r₀ h w := by
  have ht : (a^2*(w.2:ℝ))/h = a^2*((w.2:ℝ)/h) := by ring
  change max (‖a • w.1‖/r₀) (Real.sqrt ((a^2*(w.2:ℝ))/h)) = a*gauge r₀ h w
  simp only [gauge, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
  rw [ht, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  rw [mul_div_assoc, mul_max_of_nonneg _ _ ha]

theorem gauge_pos (r₀ h : ℝ) (hr₀ : 0<r₀) (hh : 0<h)
    (w : Cone m) (hw : w≠0) : 0<gauge r₀ h w := by
  by_contra hB
  have hB0 := le_of_not_gt hB
  have hvdiv : ‖w.1‖/r₀≤0 := (le_max_left _ _).trans hB0
  have hv : w.1=0 := norm_eq_zero.mp (le_antisymm
    (by simpa using (div_le_iff₀ hr₀).mp hvdiv) (norm_nonneg _))
  have hroot : Real.sqrt ((w.2:ℝ)/h)=0 :=
    le_antisymm ((le_max_right _ _).trans hB0) (Real.sqrt_nonneg _)
  have ht : (w.2:ℝ)=0 := by
    have hd : (w.2:ℝ)/h=0 := by
      calc
        _ = Real.sqrt ((w.2:ℝ)/h)^2 := (Real.sq_sqrt (by positivity)).symm
        _ = 0 := by rw [hroot]; norm_num
    exact (div_eq_zero_iff).mp hd |>.resolve_right hh.ne'
  exact hw (Prod.ext hv (NNReal.eq ht))

theorem alpha_pos (r₀ h r₁ : ℝ) (hr₀ : 0<r₀) (hh : 0<h) (hr₁ : 0<r₁)
    (w : Cone m) : 0<alpha r₀ h r₁ w := by
  by_cases hw : w=0
  · simp [alpha,hw]
  · simp only [alpha, ite_eq_right hw]
    exact div_pos (mul_pos hr₁ (gauge_pos r₀ h hr₀ hh w hw))
      (Real.sqrt_pos.2 (energy_pos w hw))

theorem alpha_dilate (r₀ h r₁ a : ℝ) (ha : 0<a) (w : Cone m) :
    alpha r₀ h r₁ (dilate a w) = alpha r₀ h r₁ w := by
  by_cases hw : w=0
  · simp [hw]
  · have hd := dilate_ne_zero a ha.ne' w hw
    simp only [alpha, ite_eq_right hw, ite_eq_right hd]
    rw [gauge_dilate r₀ h a ha.le, energy_dilate,
      Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
    field_simp

 theorem factor_pos (r₀ h r₁ : ℝ) (hr₀ : 0<r₀) (hh : 0<h) (hr₁ : 0<r₁)
    (s : unitInterval) (w : Cone m) : 0<factor r₀ h r₁ s w := by
  have ha := alpha_pos r₀ h r₁ hr₀ hh hr₁ w
  have hs₀ := s.property.1
  have hs₁ := s.property.2
  dsimp [factor]
  by_cases hs : (s:ℝ)=0
  · simp [hs]
  · have hsa := mul_pos (lt_of_le_of_ne hs₀ (Ne.symm hs)) ha
    linarith

theorem factor_dilate (r₀ h r₁ a : ℝ) (ha : 0<a)
    (s : unitInterval) (w : Cone m) :
    factor r₀ h r₁ s (dilate a w) = factor r₀ h r₁ s w := by
  simp only [factor, alpha_dilate r₀ h r₁ a ha]

theorem backward_forward (r₀ h r₁ : ℝ) (hr₀ : 0<r₀) (hh : 0<h) (hr₁ : 0<r₁)
    (s : unitInterval) (w : Cone m) :
    backward r₀ h r₁ s (forward r₀ h r₁ s w)=w := by
  have hp := factor_pos r₀ h r₁ hr₀ hh hr₁ s w
  unfold backward forward
  rw [factor_dilate r₀ h r₁ _ hp, dilate_dilate, inv_mul_cancel₀ hp.ne', dilate_one]

theorem forward_backward (r₀ h r₁ : ℝ) (hr₀ : 0<r₀) (hh : 0<h) (hr₁ : 0<r₁)
    (s : unitInterval) (w : Cone m) :
    forward r₀ h r₁ s (backward r₀ h r₁ s w)=w := by
  have hp := factor_pos r₀ h r₁ hr₀ hh hr₁ s w
  unfold backward forward
  rw [factor_dilate r₀ h r₁ _ (inv_pos.2 hp), dilate_dilate,
    mul_inv_cancel₀ hp.ne', dilate_one]

theorem forward_boundary_iff (r₀ h r₁ : ℝ)
    (hr₀ : 0<r₀) (hh : 0<h) (hr₁ : 0<r₁)
    (s : unitInterval) (w : Cone m) :
    (forward r₀ h r₁ s w).2=0 ↔ w.2=0 := by
  have hp := factor_pos r₀ h r₁ hr₀ hh hr₁ s w
  constructor
  · intro ht
    have ht' := congrArg (fun x : ℝ≥0 => (x:ℝ)) ht
    change (factor r₀ h r₁ s w)^2*(w.2:ℝ)=0 at ht'
    exact NNReal.eq ((mul_eq_zero.mp ht').resolve_left (pow_ne_zero 2 hp.ne'))
  · intro ht
    apply NNReal.eq
    change (factor r₀ h r₁ s w)^2*(w.2:ℝ)=0
    rw [ht]
    simp

theorem forward_preserves_rays (r₀ h r₁ : ℝ) (a : ℝ) (ha : 0<a)
    (s : unitInterval) (w : Cone m) :
    forward r₀ h r₁ s (dilate a w)=dilate a (forward r₀ h r₁ s w) := by
  unfold forward
  rw [factor_dilate r₀ h r₁ a ha, dilate_dilate, dilate_dilate, mul_comm]

end Poincare4D.PositiveConeGauge
