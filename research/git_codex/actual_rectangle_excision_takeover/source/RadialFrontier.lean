import RectangleBasics
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology unitInterval
open scoped Classical
namespace Poincare4D.RectangleExcisionTakeover
open RectangleRadialExcision ActualIntegerFramingObstruction

theorem boundaryPoint_mem {τ : ℝ} (S : ScalarInput τ) (z : Circle) :
    boundaryPoint τ z  ∈  rectangle :=
  (ray_mem_iff S z (radius τ z) (radius_pos S z).le).mpr le_rfl

theorem boundaryPoint_frontier {τ : ℝ} (S : ScalarInput τ) (z : Circle) :
    boundaryPoint τ z  ∈  frontier rectangle := by
  refine ⟨subset_closure (boundaryPoint_mem S z), ?_⟩
  intro hi
  have hc : Continuous (fun s : ℝ => center τ+(s:ℂ)*(z:ℂ)) := by fun_prop
  have ho := (isOpen_interior : IsOpen (interior rectangle)).preimage hc
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp ho (radius τ z) hi
  have hd : dist (radius τ z+ε/2) (radius τ z)  <  ε := by
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos (by positivity : 0 < ε/2)]
    linarith
  have hm := interior_subset (hsub hd)
  have hl := (ray_mem_iff S z (radius τ z+ε/2) (by linarith [radius_pos S z])).mp hm
  linarith

theorem boundaryPoint_continuous {τ : ℝ} (S : ScalarInput τ) :
    Continuous (boundaryPoint τ) := by
  exact continuous_const.add ((Complex.continuous_ofReal.comp S.2.1).mul continuous_subtype_val)

def direction (τ : ℝ) (q : ℂ) (hq : q≠center τ) : Circle :=
  ⟨(q-center τ)/(‖q-center τ‖:ℂ), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq))⟩

theorem direction_ray (τ : ℝ) (q : ℂ) (hq : q≠center τ) :
    center τ+(‖q-center τ‖:ℂ)*(direction τ q hq : ℂ)=q := by
  have hn : (‖q-center τ‖:ℂ)≠0 := by
    exact_mod_cast (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq))
  change center τ+(‖q-center τ‖:ℂ)*((q-center τ)/(‖q-center τ‖:ℂ))=q
  field_simp
  ring

theorem ray_lt_interior {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) (S : ScalarInput τ)
    (z : Circle) (s : ℝ) (hs : 0 ≤ s) (hlt : s < radius τ z) :
    center τ+(s:ℂ)*(z:ℂ) ∈ interior rectangle := by
  have hp := radius_pos S z
  have ha : 0 ≤ s/radius τ z := div_nonneg hs hp.le
  have hb : 0 < 1-s/radius τ z := by
    have := (div_lt_one hp).mpr hlt
    linarith
  have hh := rectangle_convex.combo_self_interior_mem_interior
    (boundaryPoint_mem S z) (center_interior τ h0 h1) ha hb (by ring)
  have hpC : (radius τ z : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  convert hh using 1
  simp only [boundaryPoint,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one]
  field_simp [hpC]
  ring

theorem frontier_radius {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) (S : ScalarInput τ)
    (q : frontier rectangle) :
    ∃ (hq : q.val≠center τ), radius τ (direction τ q.val hq)=‖q.val-center τ‖ := by
  have hq : q.val≠center τ := by
    intro h
    exact q.property.2 (h.symm ▸ center_interior τ h0 h1)
  refine ⟨hq, ?_⟩
  have hn : 0 < ‖q.val-center τ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq)
  have hm : q.val ∈ rectangle := by simpa only [rectangle_closed.closure_eq] using q.property.1
  have hle : ‖q.val-center τ‖  ≤  radius τ (direction τ q.val hq) := by
    apply (ray_mem_iff S _ _ hn.le).mp
    simpa only [direction_ray] using hm
  apply le_antisymm _ hle
  by_contra hnle
  have hlt := lt_of_not_ge hnle
  have hi := ray_lt_interior h0 h1 S (direction τ q.val hq) _ hn.le hlt
  rw [direction_ray] at hi
  exact q.property.2 hi
end Poincare4D.RectangleExcisionTakeover
