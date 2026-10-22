import CutoffRadialModel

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

/-- The frozen raw model statement, proved from the actual rounding scales. -/
theorem actualCutoffRadialTarget_holds : actualCutoffRadialTarget (D:=D) (η:=η) := by
  intro q b hb hq t u ht hu
  obtain ⟨w,hw,huniq⟩ := exists_unique_scalar_root q hb hq hu (sq_nonneg _) ht
  have hC := (cap_bounds q hb hq hu).1
  have hlow : b/5≤w := hC.trans hw.1.1
  have hwpos : 0<w := by linarith
  have hout : 2*b<q.R₁^2 := by have h := outer_bound q hb hq; linarith
  refine ⟨w,hw.1,hlow,hwpos,?_,?_,hout,?_⟩
  · intro y hy
    rw [actual_model_eq_scalar q t u y hy hwpos.le]
    exact hw.2
  · intro w' hw' heq
    obtain ⟨y,hy⟩ := exists_norm_eq Pos (show (0:ℝ)≤1 by norm_num)
    have hw'pos : 0≤w' := by have h := hw'.1; change cap q (‖u‖^2)≤w' at h; linarith
    apply huniq w'
    refine ⟨hw',?_⟩
    rw [←actual_model_eq_scalar q t u y hy hw'pos]
    exact heq y hy
  · intro y hy
    refine ⟨?_,actual_radial_derivative_ge q hb hq ht.2 u hu y hy hwpos.le,
      actual_time_derivative_le q hb hq t u hu y hy hwpos.le⟩
    rw [radialPoint_norm_sq u y hy hwpos.le]
    have h := hw.1.2
    linarith

/-- A direction-independent root for use by the subsequent genuine native field.
Outside the closed parameter set this selection is assigned zero; local smooth
extensions will therefore be stated explicitly rather than asserting global
smoothness of this totalized selection. -/
def radialRoot (q : RoundingData D η) (b : ℝ) (hb : 0<b) (hq : Ratios q b)
    (t a : ℝ) : ℝ :=
  if h : 0≤a ∧ a≤3*b/4 ∧ t∈Icc 0 1 then
    (exists_unique_scalar_root q hb hq h.2.1 h.1 h.2.2).exists.choose
  else 0

theorem radialRoot_spec (q : RoundingData D η) {b : ℝ} (hb : 0<b) (hq : Ratios q b)
    {t a : ℝ} (ha0 : 0≤a) (ha : a≤3*b/4) (ht : t∈Icc 0 1) :
    radialRoot q b hb hq t a∈Icc (cap q a) (a+b/2) ∧
      scalar q t a (radialRoot q b hb hq t a)=0 := by
  rw [radialRoot,dite_eq_left ⟨ha0,ha,ht⟩]
  exact (exists_unique_scalar_root q hb hq ha ha0 ht).exists.choose_spec

theorem radialRoot_unique (q : RoundingData D η) {b : ℝ} (hb : 0<b) (hq : Ratios q b)
    {t a w : ℝ} (ha0 : 0≤a) (ha : a≤3*b/4) (ht : t∈Icc 0 1)
    (hw : scalar q t a w=0) : w=radialRoot q b hb hq t a :=
  (scalar_strictMono q hb hq ha ht.2).injective
    (hw.trans (radialRoot_spec q hb hq ha0 ha ht).2.symm)

theorem radialRoot_zero (q : RoundingData D η) {b : ℝ} (hb : 0<b) (hq : Ratios q b)
    {a : ℝ} (ha0 : 0≤a) (ha : a≤3*b/4) :
    radialRoot q b hb hq 0 a=cap q a :=
  (radialRoot_unique q hb hq ha0 ha (by norm_num) (scalar_zero q hb hq ha)).symm

theorem radialRoot_one (q : RoundingData D η) {b : ℝ} (hb : 0<b) (hq : Ratios q b)
    {a : ℝ} (ha0 : 0≤a) (ha : a≤3*b/4) :
    radialRoot q b hb hq 1 a=a+b/2 :=
  (radialRoot_unique q hb hq ha0 ha (by norm_num) (scalar_one q hq a)).symm

end Poincare4D.ActualCutoffRadialRoot
