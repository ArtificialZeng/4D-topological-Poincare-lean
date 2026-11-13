import PCA2ReadoutDef

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead.PCA2
open ThreeStageSmoothAtlas
open BoundaryPeriodicLocal (epsilon phaseConstant leftParameter rightParameter)

/-- The PL negative base stays in one unwrapped angular strip for every longitudinal parameter. -/
theorem negative_base_zero_bounds (u v : ℝ) :
    Real.pi/2+v/2 ≤ (collarBase true 0 (u,v)).2 ∧
      (collarBase true 0 (u,v)).2 ≤ 3*Real.pi/2+v/2 := by
  simp only [collarBase, ite_true, smoothGraph_zero]
  unfold BoundaryLocalFlowbox.graph
  by_cases h : u+v/2 ≤ Real.pi/2
  · rw [max_eq_right (by linarith : u+v/2-Real.pi/2 ≤ 0),
      max_eq_right (by linarith [Real.pi_pos] : u+v/2-3*Real.pi/2 ≤ 0)]
    constructor <;> linarith [Real.pi_pos]
  · by_cases h' : u+v/2 ≤ 3*Real.pi/2
    · rw [max_eq_left (by linarith : 0 ≤ u+v/2-Real.pi/2),
        max_eq_right (by linarith : u+v/2-3*Real.pi/2 ≤ 0)]
      constructor <;> linarith
    · rw [max_eq_left (by linarith [Real.pi_pos] : 0 ≤ u+v/2-Real.pi/2),
        max_eq_left (by linarith : 0 ≤ u+v/2-3*Real.pi/2)]
      constructor <;> linarith [Real.pi_pos]

def localArgCenter (negative : Bool) : ℝ := if negative then Real.pi else Real.pi/2

theorem collar_phase_windows (negative : Bool) (d u v w : ℝ)
    (hd : 0 ≤ d) (hd' : d ≤ 1/32) (hv : |v| ≤ 1/16) (hw : |w| ≤ 1/16) :
    |(collarAngle negative d ((collarBase negative d (u,v)).1,
      (collarBase negative d (u,v)).2,w)).2.1-localArgCenter negative| < Real.pi ∧
    |(collarAngle negative d ((collarBase negative d (u,v)).1,
      (collarBase negative d (u,v)).2,w)).2.2-localArgCenter negative| < Real.pi := by
  let b := collarBase negative d (u,v)
  obtain ⟨hs0,hs1⟩ := smoothWeight_bounds d b.1
  have hsw : |smoothWeight d b.1*w| ≤ 1/16 := by
    rw [abs_mul,abs_of_nonneg hs0]
    exact (mul_le_mul_of_nonneg_right hs1 (abs_nonneg w)).trans (by simpa using hw)
  have hsw' : |(1-smoothWeight d b.1)*w| ≤ 1/16 := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1-smoothWeight d b.1)]
    exact (mul_le_mul_of_nonneg_right (by linarith : 1-smoothWeight d b.1 ≤ 1) (abs_nonneg w)).trans (by simpa using hw)
  obtain ⟨hvl,hvu⟩ := abs_le.mp hv
  obtain ⟨hsl,hsu⟩ := abs_le.mp hsw
  obtain ⟨hstl,hstu⟩ := abs_le.mp hsw'
  have hdiff := base_phase_depth_lip negative d u v hd
  obtain ⟨hdl,hdu⟩ := abs_le.mp hdiff
  cases negative with
  | false =>
    simp only [collarAngle, localArgCenter, epsilon, phaseConstant, Bool.false_eq_true,
      ↓reduceIte, one_mul, neg_mul] 
    have hb : b.2 = Real.pi/2+v/2 := rfl
    change |b.2+smoothWeight d b.1*w-Real.pi/2| < Real.pi ∧
      |-b.2+Real.pi+(1-smoothWeight d b.1)*w-Real.pi/2| < Real.pi
    rw [hb]
    constructor <;> rw [abs_lt] <;> constructor <;> linarith [Real.two_le_pi]
  | true =>
    simp only [collarAngle, localArgCenter, epsilon, phaseConstant, ite_true,
      neg_one_mul, neg_neg, neg_mul, one_mul, add_zero]
    obtain ⟨hb0,hb1⟩ := negative_base_zero_bounds u v
    change |b.2+ -(smoothWeight d b.1*w)-Real.pi| < Real.pi ∧
      |b.2+(1-smoothWeight d b.1)*w-Real.pi| < Real.pi
    change -(d/2) ≤ b.2-(collarBase true 0 (u,v)).2 at hdl
    change b.2-(collarBase true 0 (u,v)).2 ≤ d/2 at hdu
    constructor <;> rw [abs_lt] <;> constructor <;> linarith [Real.two_le_pi]

theorem actual_local_phase_windows {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PieceParameters sign k) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) C.ε) :
    |(collarCoordR (sign k) C.lam (toCollar q)).2.2.1-localArgCenter (sign k)| < Real.pi ∧
    |(collarCoordR (sign k) C.lam (toCollar q)).2.2.2-localArgCenter (sign k)| < Real.pi := by
  have hv : |q.2.re| ≤ 1/16 := (Complex.abs_re_le_norm _).trans (hq.1.2.1.le.trans C.small)
  have hw : |q.2.im| ≤ 1/16 := (Complex.abs_im_le_norm _).trans (hq.1.2.1.le.trans C.small)
  have hd : 0 ≤ regDepth C.lam (-q.1.im) q.2 := Real.sqrt_nonneg _
  have hd' : regDepth C.lam (-q.1.im) q.2 ≤ 1/32 := by
    have hb := regDepth_le_add C.profile (neg_nonneg.mpr hq.2) q.2
    have hD := (neg_le_abs q.1.im).trans_lt hq.1.1
    linarith [C.fits,C.η_small]
  exact collar_phase_windows (sign k) _ _ _ _ hd hd' hv hw

end Poincare4D.ParentCollarLead.PCA2
