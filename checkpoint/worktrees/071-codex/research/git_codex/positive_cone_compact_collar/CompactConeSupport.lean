import CompactConeHomeomorph

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped NNReal
namespace Poincare4D.PositiveConeCompactCollar
open PositiveConeGauge
variable {m : ℕ}

/-- A kernel-checked nonvacuity gate for the numerical configuration. -/
theorem config_nonempty : Nonempty Config := by
  refine ⟨⟨1,1,1,4,by norm_num,by norm_num,by norm_num,?_,by norm_num⟩⟩
  norm_num
  have hs : Real.sqrt (3:ℝ)^2=3 := Real.sq_sqrt (by norm_num)
  nlinarith only [hs,Real.sqrt_nonneg (3:ℝ)]

theorem ellipsoid_isCompact (R : ℝ) (hR : 0≤R) :
    IsCompact (ellipsoid (m:=m) R) := by
  have hc : IsClosed (ellipsoid (m:=m) R) := isClosed_le continuous_energy continuous_const
  apply ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).prod
    (isCompact_Icc (a:=(0:ℝ≥0)) (b:=⟨R^2,sq_nonneg R⟩))).of_isClosed_subset hc
  intro w hw
  have ht : 0≤(w.2:ℝ) := by positivity
  change ‖w.1‖^2+2*(w.2:ℝ)≤R^2 at hw
  refine ⟨?_,⟨by positivity,?_⟩⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    nlinarith only [hw,ht,norm_nonneg w.1,hR]
  · apply NNReal.coe_le_coe.mp
    change (w.2:ℝ)≤R^2
    nlinarith only [hw,sq_nonneg ‖w.1‖,ht]

/-- The fixed outer energy ball is invariant in both directions. -/
theorem compactForward_outer_mem_iff (C : Config) (s : unitInterval) (w : Cone m) :
    compactForward C s w∈ellipsoid C.outer ↔ w∈ellipsoid C.outer := by
  constructor
  · intro hout
    by_contra hin
    have hgt : C.outer^2<energy w := lt_of_not_ge hin
    rw [compactForward_fixed C s w hgt.le] at hout
    exact hin hout
  · intro hin
    by_contra hout
    have hgt : C.outer^2<energy (compactForward C s w) := lt_of_not_ge hout
    have hfix := compactBackward_fixed C s (compactForward C s w) hgt.le
    have heq : w=compactForward C s w := (compactBackward_forward C s w).symm.trans hfix
    rw [←heq] at hout
    exact hout hin

/-- Displacement is measured in the original ambient vector/real-time space;
NNReal is not given an artificial additive-group structure. -/
def displacement (C : Config) (s : unitInterval) (w : Cone m) :
    EuclideanSpace ℝ (Fin m) × ℝ :=
  ((compactForward C s w).1-w.1,((compactForward C s w).2:ℝ)-(w.2:ℝ))

theorem displacement_tsupport_subset (C : Config) (s : unitInterval) :
    tsupport (displacement (m:=m) C s)⊆ellipsoid C.outer := by
  apply closure_minimal _ (isClosed_le continuous_energy continuous_const)
  intro w hw
  by_contra hin
  have hgt : C.outer^2<energy w := lt_of_not_ge hin
  have hfix := compactForward_fixed C s w hgt.le
  exact hw (by simp [displacement,hfix])

theorem displacement_hasCompactSupport (C : Config) (s : unitInterval) :
    HasCompactSupport (displacement (m:=m) C s) :=
  (ellipsoid_isCompact C.outer C.outer_pos.le).of_isClosed_subset
    isClosed_closure (displacement_tsupport_subset C s)

#print axioms displacement_hasCompactSupport
end Poincare4D.PositiveConeCompactCollar
