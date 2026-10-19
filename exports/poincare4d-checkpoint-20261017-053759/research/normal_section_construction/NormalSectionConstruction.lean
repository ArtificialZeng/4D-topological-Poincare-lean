import Poincare4D.GlobalPlumbingPushOff
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! An actual bounded continuous normal field. Its cutoff values and bounds
are proved from the explicit formulas, not supplied as geometric hypotheses.
No zero-set, index, relative-intersection or preferred-framing result is assumed. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.NormalSectionConstruction
open Set Metric Topology Function ContinuousMap
open GlobalSelfPlumbing GlobalPlumbingCore GlobalPlumbingPushOff

def alpha (z : Plane) : ℝ := min 1 (max 0 (4*‖z‖-7))
def beta (b : Bool) (z : Plane) : ℝ :=
  min 1 (max 0 (4-8*dist z (GlobalSelfPlumbing.center b)))
def weight (z : Plane) : ℝ := beta false z+beta true z

def polynomial (z : Plane) : Plane :=
  (z^2+(9/4:Plane)*(1-(alpha z:Plane)))/9

def field (z : Plane) : Plane :=
  (1-(weight z:Plane))*polynomial z+(weight z:Plane)

@[fun_prop] theorem continuous_alpha : Continuous alpha := by unfold alpha; fun_prop
@[fun_prop] theorem continuous_beta (b : Bool) : Continuous (beta b) := by unfold beta; fun_prop
@[fun_prop] theorem continuous_weight : Continuous weight := (continuous_beta false).add (continuous_beta true)
@[fun_prop] theorem continuous_polynomial : Continuous polynomial := by unfold polynomial; fun_prop
@[fun_prop] theorem continuous_field : Continuous field := by unfold field; fun_prop

theorem alpha_nonneg (z : Plane) : 0≤alpha z :=
  le_min (by norm_num) (le_max_left _ _)

theorem alpha_le_one (z : Plane) : alpha z≤1 := min_le_left _ _

theorem alpha_eq_zero_of_norm_le {z : Plane} (hz : ‖z‖≤7/4) : alpha z=0 := by
  unfold alpha
  rw [max_eq_left (by linarith)]
  norm_num

theorem alpha_eq_one_of_norm_ge {z : Plane} (hz : 2≤‖z‖) : alpha z=1 := by
  unfold alpha
  apply min_eq_left
  exact (by linarith : (1:ℝ)≤4*‖z‖-7).trans (le_max_right _ _)

theorem beta_nonneg (b : Bool) (z : Plane) : 0≤beta b z :=
  le_min (by norm_num) (le_max_left _ _)

theorem beta_le_one (b : Bool) (z : Plane) : beta b z≤1 := min_le_left _ _

theorem beta_eq_one_of_dist_le (b : Bool) {z : Plane}
    (hz : dist z (GlobalSelfPlumbing.center b)≤3/8) : beta b z=1 := by
  unfold beta
  apply min_eq_left
  exact (by linarith : (1:ℝ)≤4-8*dist z (GlobalSelfPlumbing.center b)).trans (le_max_right _ _)

theorem beta_eq_zero_of_dist_ge (b : Bool) {z : Plane}
    (hz : 1/2≤dist z (GlobalSelfPlumbing.center b)) : beta b z=0 := by
  unfold beta
  rw [max_eq_left (by linarith)]
  norm_num

theorem beta_pos_iff_dist_lt (b : Bool) (z : Plane) :
    0<beta b z ↔ dist z (GlobalSelfPlumbing.center b)<1/2 := by
  unfold beta
  rw [lt_min_iff]
  constructor
  · rintro ⟨_,h⟩
    have hh : 0<4-8*dist z (GlobalSelfPlumbing.center b) :=
      (lt_max_iff.mp h).resolve_left (lt_irrefl _)
    linarith
  · intro h
    exact ⟨by norm_num,(by linarith : (0:ℝ)<4-8*dist z (GlobalSelfPlumbing.center b)).trans_le
      (le_max_right _ _)⟩

theorem support_beta_subset_ball (b : Bool) :
    Function.support (beta b)⊆ball (GlobalSelfPlumbing.center b) (1/2) := by
  intro z hz
  apply (beta_pos_iff_dist_lt b z).mp
  exact lt_of_le_of_ne (beta_nonneg b z) (Ne.symm hz)

theorem disjoint_support_beta :
    Disjoint (Function.support (beta false)) (Function.support (beta true)) := by
  rw [disjoint_left]
  intro z hf ht
  have h1 := support_beta_subset_ball false hf
  have h2 := support_beta_subset_ball true ht
  have h := dist_triangle (GlobalSelfPlumbing.center false) z (GlobalSelfPlumbing.center true)
  rw [dist_center_of_ne (by decide : false≠true),dist_comm (GlobalSelfPlumbing.center false) z] at h
  change dist z (GlobalSelfPlumbing.center false)<1/2 at h1
  change dist z (GlobalSelfPlumbing.center true)<1/2 at h2
  linarith

theorem beta_other_eq_zero (b : Bool) (z : Plane) (hb : beta b z≠0) : beta (!b) z=0 := by
  by_contra h
  cases b
  · exact disjoint_left.mp disjoint_support_beta hb h
  · exact disjoint_left.mp disjoint_support_beta h hb

theorem weight_nonneg (z : Plane) : 0≤weight z :=
  add_nonneg (beta_nonneg false z) (beta_nonneg true z)

theorem weight_le_one (z : Plane) : weight z≤1 := by
  by_cases h : beta false z=0
  · simpa [weight,h] using beta_le_one true z
  · have ht : beta true z=0 := by simpa using beta_other_eq_zero false z h
    simpa [weight,ht] using beta_le_one false z

theorem weight_eq_one_of_dist_le (b : Bool) {z : Plane}
    (hz : dist z (GlobalSelfPlumbing.center b)≤3/8) : weight z=1 := by
  have hb := beta_eq_one_of_dist_le b hz
  have hother := beta_other_eq_zero b z (by rw [hb]; norm_num)
  cases b <;> simpa [weight,hb,hother]

theorem norm_le_dist_center_add_one (b : Bool) (z : Plane) :
    ‖z‖≤dist z (GlobalSelfPlumbing.center b)+1 := by
  have h := dist_triangle z (GlobalSelfPlumbing.center b) (0:Plane)
  have hc : ‖GlobalSelfPlumbing.center b‖=1 := by cases b <;> simp [GlobalSelfPlumbing.center]
  simpa only [dist_zero_right,hc] using h

theorem beta_eq_zero_of_norm_ge (b : Bool) {z : Plane} (hz : 2≤‖z‖) : beta b z=0 :=
  beta_eq_zero_of_dist_ge b (by linarith [norm_le_dist_center_add_one b z])

theorem weight_eq_zero_of_norm_ge {z : Plane} (hz : 2≤‖z‖) : weight z=0 := by
  simp [weight,beta_eq_zero_of_norm_ge false hz,beta_eq_zero_of_norm_ge true hz]

theorem polynomial_of_alpha_zero {z : Plane} (h : alpha z=0) :
    polynomial z=(z^2+9/4)/9 := by simp [polynomial,h]

theorem polynomial_of_alpha_one {z : Plane} (h : alpha z=1) : polynomial z=z^2/9 := by
  simp [polynomial,h]

theorem field_of_weight_zero {z : Plane} (h : weight z=0) : field z=polynomial z := by
  simp [field,h]

theorem field_of_weight_one {z : Plane} (h : weight z=1) : field z=1 := by
  simp [field,h]

theorem field_hole_constant (b : Bool) {z : Plane}
    (hz : dist z (GlobalSelfPlumbing.center b)≤3/8) : field z=1 :=
  field_of_weight_one (weight_eq_one_of_dist_le b hz)

theorem field_outer_band {z : Plane} (hz : 2≤‖z‖) : field z=z^2/9 := by
  rw [field_of_weight_zero (weight_eq_zero_of_norm_ge hz)]
  exact polynomial_of_alpha_one (alpha_eq_one_of_norm_ge hz)

theorem norm_real_coe_nonneg (a : ℝ) (ha : 0≤a) : ‖(a:Plane)‖=a := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]

theorem norm_one_sub_real_coe (a : ℝ) (ha : a≤1) : ‖(1:Plane)-(a:Plane)‖=1-a := by
  rw [←Complex.ofReal_one,←Complex.ofReal_sub]
  exact norm_real_coe_nonneg _ (sub_nonneg.mpr ha)

theorem norm_polynomial_le_one {z : Plane} (hz : ‖z‖≤3) : ‖polynomial z‖≤1 := by
  by_cases h2 : ‖z‖≤2
  · have hs : ‖z^2‖≤4 := by rw [norm_pow]; nlinarith [norm_nonneg z]
    have ht : ‖(9/4:Plane)*(1-(alpha z:Plane))‖≤9/4 := by
      rw [norm_mul,norm_one_sub_real_coe _ (alpha_le_one z)]
      norm_num
      nlinarith [alpha_nonneg z,alpha_le_one z]
    calc
      ‖polynomial z‖ = ‖z^2+(9/4:Plane)*(1-(alpha z:Plane))‖/9 := by
        rw [polynomial,norm_div]
        norm_num
      _ ≤ (4+9/4)/9 := div_le_div_of_nonneg_right
        ((norm_add_le _ _).trans (add_le_add hs ht)) (by norm_num)
      _ ≤ 1 := by norm_num
  · rw [polynomial_of_alpha_one (alpha_eq_one_of_norm_ge (le_of_lt (lt_of_not_ge h2))),norm_div,norm_pow]
    norm_num
    nlinarith [norm_nonneg z]

theorem norm_field_le_one (x : SourceDisk) : ‖field (x:Plane)‖≤1 := by
  have hp := norm_polynomial_le_one (mem_closedBall_zero_iff.mp x.2)
  have hw := weight_le_one (x:Plane)
  have hn := weight_nonneg (x:Plane)
  calc
    ‖field (x:Plane)‖ ≤ ‖(1-(weight (x:Plane):Plane))*polynomial (x:Plane)‖+
        ‖(weight (x:Plane):Plane)‖ := norm_add_le _ _
    _ = (1-weight (x:Plane))*‖polynomial (x:Plane)‖+weight (x:Plane) := by
      rw [norm_mul,norm_one_sub_real_coe _ hw,norm_real_coe_nonneg _ hn]
    _ ≤ (1-weight (x:Plane))*1+weight (x:Plane) :=
      add_le_add (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hw)) le_rfl
    _ = 1 := by ring

def normalSection (negative : Bool) (w : NormalDisk) : C(SourceDisk,NormalDisk) where
  toFun x := ⟨(w:Plane)*KinkyPlumbing.planeTwist (!negative) (field (x:Plane)),
    mem_closedBall_zero_iff.mpr (by
      rw [norm_mul,KinkyPlumbing.norm_planeTwist]
      exact ((mul_le_mul_of_nonneg_left (norm_field_le_one x) (norm_nonneg (w:Plane))).trans_eq
        (mul_one _)).trans (mem_closedBall_zero_iff.mp w.2))⟩
  continuous_toFun :=
    (continuous_const.mul ((KinkyPlumbing.planeTwist (!negative)).continuous.comp
      (continuous_field.comp continuous_subtype_val))).subtype_mk _

theorem normalSection_apply (negative : Bool) (w : NormalDisk) (x : SourceDisk) :
    (normalSection negative w x:Plane)=
      (w:Plane)*KinkyPlumbing.planeTwist (!negative) (field (x:Plane)) := rfl

theorem normalSection_hole_constant (negative b : Bool) (w : NormalDisk) (x : SourceDisk)
    (hx : dist (x:Plane) (GlobalSelfPlumbing.center b)≤3/8) :
    normalSection negative w x=w := by
  apply Subtype.ext
  rw [normalSection_apply,field_hole_constant b hx]
  cases negative <;> simp [KinkyPlumbing.planeTwist]

theorem normalSection_outer_band (negative : Bool) (w : NormalDisk) (x : SourceDisk)
    (hx : 2≤‖(x:Plane)‖) :
    (normalSection negative w x:Plane)=
      (w:Plane)*KinkyPlumbing.planeTwist (!negative) ((x:Plane)^2/9) := by
  rw [normalSection_apply,field_outer_band hx]

theorem continuous_normalSection_joint (negative : Bool) :
    Continuous (fun p : SourceDisk×NormalDisk => normalSection negative p.2 p.1) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_snd).mul
    ((KinkyPlumbing.planeTwist (!negative)).continuous.comp
      (continuous_field.comp (continuous_subtype_val.comp continuous_fst)))

end Poincare4D.NormalSectionConstruction
