import SourceBoundaryNormalization
import Mathlib.Topology.Algebra.Module.Cardinality

/-! Construct genuine smooth embedded exit arcs in a disk, avoiding a finite
set of source obstacles. The initial point is arbitrary in the open disk and
the endpoint arbitrary on its boundary. No clean arc is supplied as input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreReembedding.FiniteObstacleExitArc
open Set Filter Metric Topology
open scoped ContDiff

def coefficient (c t : ℝ) : ℂ := (t : ℂ)+(c*t*(1-t) : ℝ)*Complex.I

def arc (p q : ℂ) (c t : ℝ) : ℂ := p+coefficient c t*(q-p)

@[simp] theorem coefficient_re (c t : ℝ) : (coefficient c t).re=t := by simp [coefficient]
@[simp] theorem coefficient_im (c t : ℝ) : (coefficient c t).im=c*t*(1-t) := by simp [coefficient]
@[simp] theorem arc_zero (p q : ℂ) (c : ℝ) : arc p q c 0=p := by simp [arc,coefficient]
@[simp] theorem arc_one (p q : ℂ) (c : ℝ) : arc p q c 1=q := by simp [arc,coefficient]

theorem contDiff_arc (p q : ℂ) (c : ℝ) : ContDiff ℝ ∞ (arc p q c) := by
  have hi : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  have hb : ContDiff ℝ ∞ (fun t : ℝ => c*t*(1-t)) := by fun_prop
  exact contDiff_const.add ((hi.add ((Complex.ofRealCLM.contDiff.comp hb).mul contDiff_const)).mul contDiff_const)

theorem arc_injective {p q : ℂ} (hpq : q-p≠0) (c : ℝ) : Function.Injective (arc p q c) := by
  intro s t h
  have hc := mul_right_cancel₀ hpq (add_left_cancel h)
  simpa only [coefficient_re] using congrArg Complex.re hc

theorem hasDerivAt_arc (p q : ℂ) (c t : ℝ) :
    HasDerivAt (arc p q c) ((1+(c*(1-2*t) : ℝ)*Complex.I)*(q-p)) t := by
  have hi : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  have h := (hi.add (((hi.const_mul (c : ℂ)).mul (hi.const_sub 1)).mul_const Complex.I)).mul_const (q-p)
  have hd : ((1 + ((c : ℂ)*1*(1-(t : ℂ))+(c : ℂ)*(t : ℂ)*(-1))*Complex.I)*(q-p)) =
      (1+(c*(1-2*t) : ℝ)*Complex.I)*(q-p) := by push_cast; ring
  rw [hd] at h
  apply (h.const_add p).congr_of_eventuallyEq
  filter_upwards [] with s
  simp only [arc,coefficient,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one]
  rfl

theorem deriv_arc (p q : ℂ) (c t : ℝ) :
    deriv (arc p q c) t=(1+(c*(1-2*t) : ℝ)*Complex.I)*(q-p) :=
  (hasDerivAt_arc p q c t).deriv

theorem arc_regular {p q : ℂ} (hpq : q-p≠0) (c t : ℝ) : deriv (arc p q c) t≠0 := by
  rw [deriv_arc]
  apply mul_ne_zero _ hpq
  intro h
  have hh := congrArg Complex.re h
  norm_num at hh

/-- The bend is smaller than the radial clearance of the original interior
point. This controls the entire arc, including arbitrarily near its exit. -/
theorem arc_in_open_disk {p q : ℂ} {c t : ℝ}
    (_hp : ‖p‖<1) (hq : ‖q‖=1) (hc : 0≤c)
    (hsmall : c*‖q-p‖<1-‖p‖) (ht : t∈Ioo (0 : ℝ) 1) : ‖arc p q c t‖<1 := by
  have he : arc p q c t=(1-t : ℝ) • p+(t : ℝ) • q+(c*t*(1-t) : ℝ) • (Complex.I*(q-p)) := by
    simp only [arc,coefficient,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one,
      Complex.ofReal_mul]
    ring
  have ht0 : 0≤t := ht.1.le
  have ht1 : 0≤1-t := sub_nonneg.mpr ht.2.le
  have hc0 : 0≤c*t*(1-t) := mul_nonneg (mul_nonneg hc ht0) ht1
  have hb : ‖arc p q c t‖ ≤ (1-t)*‖p‖+t+c*t*(1-t)*‖q-p‖ := by
    rw [he]
    calc
      _ ≤ ‖(1-t : ℝ) • p+(t : ℝ) • q‖+‖(c*t*(1-t) : ℝ) • (Complex.I*(q-p))‖ := norm_add_le _ _
      _ ≤ (‖(1-t : ℝ) • p‖+‖(t : ℝ) • q‖)+‖(c*t*(1-t) : ℝ) • (Complex.I*(q-p))‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ = _ := by rw [norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg ht0,Real.norm_of_nonneg ht1,
        Real.norm_of_nonneg hc0,norm_mul,Complex.norm_I,hq]; ring
  have hct : c*t*‖q-p‖ < 1-‖p‖ := by
    have hcn : 0≤c*‖q-p‖ := mul_nonneg hc (norm_nonneg _)
    nlinarith
  have hmul := mul_lt_mul_of_pos_left hct (sub_pos.mpr ht.2)
  nlinarith

theorem radial_derivative_pos {p q : ℂ} {c : ℝ}
    (hq : ‖q‖=1) (hc : 0≤c) (hsmall : c*‖q-p‖<1-‖p‖) :
    0 < ((deriv (arc p q c) 1)/q).re := by
  have hq0 : q≠0 := by intro h; simp [h] at hq
  have hpRe : (p/q).re≤‖p‖ := by
    simpa only [norm_div,hq,div_one] using Complex.re_le_norm (p/q)
  have hvIm : -‖q-p‖≤((q-p)/q).im := by
    have hh := (abs_le.mp (Complex.abs_im_le_norm ((q-p)/q))).1
    simpa only [norm_div,hq,div_one] using hh
  have hm := mul_le_mul_of_nonneg_left hvIm hc
  have hvRe : ((q-p)/q).re=1-(p/q).re := by
    rw [sub_div,div_self hq0]
    simp
  have hd : (deriv (arc p q c) 1)/q=(1-(c : ℂ)*Complex.I)*((q-p)/q) := by
    rw [deriv_arc]
    push_cast
    ring
  rw [hd]
  simp only [Complex.mul_re,Complex.sub_re,Complex.one_re,Complex.mul_im,
    Complex.ofReal_re,Complex.I_re,mul_zero,Complex.ofReal_im,Complex.I_im,
    mul_one,sub_zero,Complex.sub_im,Complex.one_im,zero_sub]
  rw [hvRe]
  nlinarith

/-- The actual exit velocity is transverse to the actual unit-circle tangent. -/
theorem boundary_transverse {p q : ℂ} {c : ℝ}
    (hq : ‖q‖=1) (hc : 0≤c) (hsmall : c*‖q-p‖<1-‖p‖) :
    LinearIndependent ℝ (![deriv (arc p q c) 1,q*Complex.I] : Fin 2 → ℂ) := by
  have hq0 : q≠0 := by intro h; simp [h] at hq
  have hrad := radial_derivative_pos hq hc hsmall
  apply LinearIndependent.pair_iff.mpr
  intro a b hab
  have he : (a : ℂ)*(deriv (arc p q c) 1/q)+(b : ℂ)*Complex.I=0 := by
    have hh := congrArg (fun z : ℂ => z/q) hab
    simpa [Complex.real_smul,add_div,mul_div_assoc,hq0,mul_div_cancel_left₀] using hh
  have ha : a=0 := by
    have hh := congrArg Complex.re he
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Complex.I_re,mul_zero,Complex.zero_re,add_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_right (ne_of_gt hrad)
  have hb : b=0 := by
    rw [ha] at he
    have hh := congrArg Complex.im he
    simpa using hh
  exact ⟨ha,hb⟩

/-- For each obstacle there is at most one bad bend parameter. -/
def badParameter (p q b : ℂ) : ℝ :=
  ((b-p)/(q-p)).im / (((b-p)/(q-p)).re*(1-((b-p)/(q-p)).re))

theorem bend_eq_bad_of_hit {p q b : ℂ} (hpq : q-p≠0) {c t : ℝ}
    (ht : t∈Ioo (0 : ℝ) 1) (h : arc p q c t=b) : c=badParameter p q b := by
  have he : (b-p)/(q-p)=coefficient c t := by
    rw [← h]
    simp [arc,hpq]
  unfold badParameter
  rw [he,coefficient_re,coefficient_im]
  have ht0 : t≠0 := ne_of_gt ht.1
  have ht1 : 1-t≠0 := ne_of_gt (sub_pos.mpr ht.2)
  field_simp

/-- Arbitrary endpoints in the genuine unit disk, with simultaneous avoidance
of every obstacle. All-time regularity and injectivity are consequences of
the explicit constructed arc, not supplied assumptions. -/
theorem exists_finite_avoiding_exit_arc (p q : ℂ) (hp : ‖p‖<1) (hq : ‖q‖=1)
    (B : Set ℂ) (hB : B.Finite) :
    ∃ α : ℝ → ℂ, ContDiff ℝ ∞ α ∧ Function.Injective α ∧
      α 0=p ∧ α 1=q ∧ (∀ t,deriv α t≠0) ∧
      0 < ((deriv α 1)/q).re ∧
      LinearIndependent ℝ (![deriv α 1,q*Complex.I] : Fin 2 → ℂ) ∧
      (∀ t∈Ioo (0 : ℝ) 1,‖α t‖<1 ∧ α t∉B) := by
  have hpq : q-p≠0 := by
    intro h
    have hqp := sub_eq_zero.mp h
    rw [hqp] at hq
    linarith
  have hn : 0<‖q-p‖ := norm_pos_iff.mpr hpq
  let η : ℝ := (1-‖p‖)/‖q-p‖
  have hη : 0<η := div_pos (sub_pos.mpr hp) hn
  let C : Set ℝ := badParameter p q '' B
  have hC : C.Countable := (hB.image (badParameter p q)).countable
  obtain ⟨c,hcC,hc⟩ := (hC.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hη)
  have hsmall : c*‖q-p‖<1-‖p‖ := (lt_div_iff₀ hn).mp hc.2
  refine ⟨arc p q c,contDiff_arc p q c,arc_injective hpq c,arc_zero p q c,
    arc_one p q c,arc_regular hpq c,radial_derivative_pos hq hc.1.le hsmall,boundary_transverse hq hc.1.le hsmall,?_⟩
  intro t ht
  refine ⟨arc_in_open_disk hp hq hc.1.le hsmall ht,?_⟩
  intro hb
  exact hcC ⟨arc p q c t,hb,(bend_eq_bad_of_hit hpq ht rfl).symm⟩

end Poincare4D.CoreReembedding.FiniteObstacleExitArc
