import CutoffRadialTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCutoffRadialRoot
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open NativeCriticalAttachment ActualJointRoundingContract

variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel 5) H} {f : X → ℝ} {c η : ℝ}
  {D : MorseChart 5 2 (by decide) c I f}

def cap (q : RoundingData D η) (a : ℝ) : ℝ := smoothCap q.ε q.r q.δ a

def cutoff (q : RoundingData D η) (a w : ℝ) : ℝ :=
  Real.smoothTransition ((a+w-q.R₀^2)/(q.R₁^2-q.R₀^2))

/-- Scalar expression of the full original family, including the radial cutoff. -/
def scalar (q : RoundingData D η) (t a w : ℝ) : ℝ :=
  (w-((1-t)*cap q a+t*(a+2*q.ε))+
    (1-t)*(cap q a-a+2*q.ε)*cutoff q a w)/2

variable (q : RoundingData D η) {b : ℝ} (hb : 0<b) (hq : Ratios q b)

include hb hq

theorem radius_sq : q.r^2=b/4 := by
  rw [hq.2.1,div_pow,Real.sq_sqrt hb.le]
  norm_num

omit hb hq in
theorem gap_pos : 0<q.R₁^2-q.R₀^2 := by
  have h := q.transition
  have hd := q.δ_pos
  linarith

theorem inner_bound : 8*b/5 ≤ q.R₀^2 := by
  have h := q.big
  rw [radius_sq q hb hq,hq.1,hq.2.2.1] at h
  linarith

theorem outer_bound : 18*b/5 < q.R₁^2 := by
  have h := q.transition
  rw [hq.2.2.1] at h
  have hi := inner_bound q hb hq
  linarith

theorem cap_bounds {a : ℝ} (ha : a≤3*b/4) :
    b/5 ≤ cap q a ∧ cap q a ≤ b/4 ∧ a-b/2 ≤ cap q a := by
  have hr := radius_sq q hb hq
  have he := hq.1
  have hd := hq.2.2.1
  have hl := smoothCap_ge_sub (ε:=q.ε) (r:=q.r) (t:=a) q.δ_pos
  have hu : cap q a ≤ q.r^2 := by
    exact smoothCap_le_max_sub.trans (max_le le_rfl (by linarith))
  have hn : a-2*q.ε-q.r^2≤0 := by linarith
  have htr := Real.smoothTransition.le_one ((a-(q.r^2+2*q.ε-q.δ))/(2*q.δ))
  have hmul := mul_le_mul_of_nonpos_left htr hn
  have hg : a-2*q.ε ≤ cap q a := by
    dsimp [cap,smoothCap]
    nlinarith only [hmul]
  dsimp only [cap]
  dsimp only [cap] at hu hg
  constructor
  · linarith
  constructor <;> linarith

theorem beta_nonneg {a : ℝ} (ha : a≤3*b/4) :
    0≤cap q a-a+2*q.ε := by
  have h := (cap_bounds q hb hq ha).2.2
  rw [hq.1]
  linarith

omit hb hq in
theorem scalar_continuous (t a : ℝ) : Continuous (scalar q t a) := by
  unfold scalar cutoff
  fun_prop

theorem scalar_strictMono {a t : ℝ} (ha : a≤3*b/4) (ht : t≤1) :
    StrictMono (scalar q t a) := by
  intro w₁ w₂ hw
  have hg := gap_pos q
  have hcut : cutoff q a w₁ ≤ cutoff q a w₂ := by
    apply Real.smoothTransition.monotone
    exact div_le_div_of_nonneg_right (by linarith) hg.le
  have hm := mul_le_mul_of_nonneg_left hcut
    (mul_nonneg (sub_nonneg.mpr ht) (beta_nonneg q hb hq ha))
  dsimp only [scalar]
  linarith

theorem cutoff_at_cap {a : ℝ} (ha : a≤3*b/4) : cutoff q a (cap q a)=0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg
  · have hC := (cap_bounds q hb hq ha).2.1
    have hR := inner_bound q hb hq
    linarith
  · exact (gap_pos q).le

theorem scalar_at_cap_nonpos {a t : ℝ} (ha : a≤3*b/4) (ha0 : 0≤a)
    (ht0 : 0≤t) : scalar q t a (cap q a)≤0 := by
  have hC := (cap_bounds q hb hq ha).2.1
  have hm : t*(cap q a-a-2*q.ε)≤0 :=
    mul_nonpos_of_nonneg_of_nonpos ht0 (by rw [hq.1]; linarith)
  unfold scalar
  rw [cutoff_at_cap q hb hq ha]
  nlinarith only [hm]

theorem scalar_at_upper_nonneg {a t : ℝ} (ha : a≤3*b/4) (ha0 : 0≤a)
    (ht1 : t≤1) : 0≤scalar q t a (a+b/2) := by
  have hC := (cap_bounds q hb hq ha).2.1
  have hB := beta_nonneg q hb hq ha
  have htr : 0≤cutoff q a (a+b/2) := Real.smoothTransition.nonneg _
  have h1 : 0≤(1-t)*(a+b/2-cap q a) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 := mul_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hB) htr
  unfold scalar
  rw [hq.1] at *
  nlinarith only [h1,h2]

theorem exists_unique_scalar_root {a t : ℝ} (ha : a≤3*b/4) (ha0 : 0≤a)
    (ht : t∈Icc 0 1) :
    ∃! w : ℝ, w∈Icc (cap q a) (a+b/2) ∧ scalar q t a w=0 := by
  have hC := (cap_bounds q hb hq ha).2.1
  have hle : cap q a≤a+b/2 := by linarith
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc hle (scalar_continuous q t a).continuousOn
    ⟨scalar_at_cap_nonpos q hb hq ha ha0 ht.1,
      scalar_at_upper_nonneg q hb hq ha ha0 ht.2⟩
  refine ⟨w,⟨hw,he⟩,?_⟩
  intro v hv
  exact (scalar_strictMono q hb hq ha ht.2).injective (hv.2.trans he.symm)

theorem scalar_zero {a : ℝ} (ha : a≤3*b/4) : scalar q 0 a (cap q a)=0 := by
  unfold scalar
  rw [cutoff_at_cap q hb hq ha]
  ring

omit hb in
theorem scalar_one (a : ℝ) : scalar q 1 a (a+b/2)=0 := by
  unfold scalar
  rw [hq.1]
  ring

omit hb hq in
theorem scalar_hasDerivAt_time (t a w : ℝ) :
    HasDerivAt (fun s => scalar q s a w)
      ((cap q a-a-2*q.ε-(cap q a-a+2*q.ε)*cutoff q a w)/2) t := by
  have h := (((hasDerivAt_const t w).sub
    (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul_const (cap q a) |>.add
      ((hasDerivAt_id t).mul_const (a+2*q.ε)))).add
    ((((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul_const
      (cap q a-a+2*q.ε)).mul_const (cutoff q a w))).div_const 2
  convert h using 1
  · funext s
    rfl
  · ring

theorem scalar_time_deriv_le {a : ℝ} (ha : a≤3*b/4) (ha0 : 0≤a) (t w : ℝ) :
    deriv (fun s => scalar q s a w) t ≤ -b/8 := by
  rw [(scalar_hasDerivAt_time q t a w).deriv]
  have hC := (cap_bounds q hb hq ha).2.1
  have hprod := mul_nonneg (beta_nonneg q hb hq ha) (Real.smoothTransition.nonneg
    ((a+w-q.R₀^2)/(q.R₁^2-q.R₀^2)))
  change 0≤(cap q a-a+2*q.ε)*cutoff q a w at hprod
  rw [hq.1] at *
  linarith

end Poincare4D.ActualCutoffRadialRoot
