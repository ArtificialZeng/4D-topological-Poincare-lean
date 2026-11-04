import ZeroFinishTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSuspensionZeroFinish

open DifferentialGeometry.Analysis.ODE
open ProperCobordism NativeComparisonTransport NativeJointSuspension NativeSuspensionFlow
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {H : CappedCylinder (U : Set P) × ℝ → ℝ} {ε : ℝ}

/-- Confinement for arbitrary initial parameters, from the actual global
velocity bounds, with no active or zero-level premise. -/
theorem time_from_bounds (S : GeneralComparisonSuspension U H ε)
    (x : CappedCylinder (U : Set P)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1-s)) :
    (S.dynamics.flow (x,s) t).2 ∈ Icc (0 : ℝ) 1 := by
  let F := S.dynamics
  have hm : Monotone (fun u => (F.flow (x,s) u).2) :=
    monotone_of_deriv_nonneg (fun u => (F.time_derivative (x,s) u).differentiableAt)
      (fun u => by rw [(F.time_derivative (x,s) u).deriv]; exact (S.time_bounds _).1)
  have ha : Antitone (fun u => (F.flow (x,s) u).2-u) := by
    apply antitone_of_deriv_nonpos
      (fun u => ((F.time_derivative (x,s) u).sub (hasDerivAt_id u)).differentiableAt)
    intro u
    rw [((F.time_derivative (x,s) u).sub (hasDerivAt_id u)).deriv]
    linarith [(S.time_bounds (F.flow (x,s) u)).2]
  have hlo := hm ht.1
  have hhi := ha ht.1
  dsimp only at hlo hhi
  rw [F.initial] at hlo hhi
  dsimp only at hlo hhi
  constructor <;> linarith [ht.2,hs.1,hs.2]

omit [T2Space P] in
/-- A genuine zero at an in-strip parameter belongs to the original active
projection. This is derived from the actual cutoff-one law. -/
theorem active_of_zero (S : GeneralComparisonSuspension U H ε)
    (x : CappedCylinder (U : Set P)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : H (x,s)=0) : x ∈ S.active := by
  have hb : |H (x,s)| ≤ 2*ε := by
    rw [hz,abs_zero]
    exact (mul_pos (by norm_num) S.positive).le
  have hχ := S.χ_one (x,s) hb hs
  have ht : (x,s) ∈ tsupport S.χ :=
    subset_closure (by rw [mem_support,hχ]; exact one_ne_zero)
  rw [S.active_eq]
  exact ⟨(x,s),ht,rfl⟩

/-- Exact time from any original starting parameter on an active segment. -/
theorem time_from_active (S : GeneralComparisonSuspension U H ε)
    (x : CappedCylinder (U : Set P)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ S.active) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1-s)) :
    (S.dynamics.flow (x,s) t).2=s+t := by
  let F := S.dynamics
  have hd : ∀u ∈ Icc (0 : ℝ) (1-s),
      HasDerivAt (fun v => (F.flow (x,s) v).2) 1 u := by
    intro u hu
    exact (F.time_derivative (x,s) u).congr_deriv
      (S.time_unit_active _ ((F.active_iff (x,s) u).mpr hx) (time_from_bounds S x s hs hu))
  exact eq_of_has_deriv_right_eq (f':=fun _ => 1)
    (fun u hu => (hd u ⟨hu.1,hu.2.le⟩).hasDerivWithinAt)
    (fun u _ => by
      simpa only [zero_add] using
        ((hasDerivAt_const u s).add (hasDerivAt_id u)).hasDerivWithinAt)
    ((F.solves (x,s)).continuous.snd.continuousOn)
    ((continuous_const.add continuous_id).continuousOn)
    (by rw [F.initial]; simp) t ht

/-- Full arbitrary-start zero-fibre and exact remaining-time theorem for
the SAME chosen complete suspension. -/
theorem zero_from (S : GeneralComparisonSuspension U H ε)
    (x : CappedCylinder (U : Set P)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : H (x,s)=0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1-s)) :
    (S.dynamics.flow (x,s) t).2=s+t ∧ H (S.dynamics.flow (x,s) t)=0 := by
  let F := S.dynamics
  have hL : 0 < 2*ε := mul_pos (by norm_num) S.positive
  have hd (u : ℝ) := hasDerivAt_df_comp_integralCurve H S.H_smooth S.Z
    (F.solves (x,s)) u
  have hder : ∀u ∈ Icc (0 : ℝ) (1-s), |H (F.flow (x,s) u)| ≤ 2*ε →
      deriv (fun v => H (F.flow (x,s) v)) u=0 := by
    intro u hu hb
    change deriv (H ∘ F.flow (x,s)) u=0
    rw [(hd u).deriv]
    exact S.level_rate_zero _ hb (time_from_bounds S x s hs hu)
  have hzero : H (F.flow (x,s) 0)=0 := by rw [F.initial]; exact hz
  exact ⟨time_from_active S x s hs (active_of_zero S x s hs hz) ht,
    scalar_zero_of_band_derivative (fun u => (hd u).differentiableAt) hL hder
      (by constructor <;> linarith [hs.2] : (0 : ℝ) ∈ Icc (0 : ℝ) (1-s))
      hzero t ht⟩

theorem actual_zero_finish : zeroFinishTarget := by
  intro P _ _ _ _ U H ε S x s hs hz t ht
  exact zero_from S x s hs hz ht

#print axioms time_from_bounds
#print axioms active_of_zero
#print axioms time_from_active
#print axioms zero_from
#print axioms actual_zero_finish

end Poincare4D.ActualSuspensionZeroFinish
