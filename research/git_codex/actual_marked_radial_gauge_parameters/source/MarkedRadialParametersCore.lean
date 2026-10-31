import MaskedPhaseScaleContinuity
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualMarkedRadialGaugeParameters
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualSameGMarkedRadialGauge
open ActualSameGNormalDiskRounding ActualParametricRadialShell


variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}
  (Dov : SameGMarkedOverlap cap g C P G c β a S R U)

theorem actual_base_zero_not_support (base : MarkedGaugeBaseData Dov) :
    (0:ℂ)∉tsupport base.bump := by
  intro h
  exact (base.support_in_base h).2 (mem_singleton 0)

#check actual_base_zero_not_support

open Lean Elab Command in
run_cmd do liftIO <| IO.println "PASSED actual_base_zero_not_support"

/-- The actual bump is identically zero in a neighborhood of the phase
singularity. This proves joint continuity there without normalizing zero. -/
theorem actual_scale_continuous (base : MarkedGaugeBaseData Dov)
    (hNorm : Continuous (fun p : Circle × Circle => ‖circleNormalBlock Dov p.1 p.2.val‖)) :
    Continuous (fun q : (ℝ × ℂ) × Circle => markedGaugeScale Dov base q.1 q.2) := by
  have hLocal : ∀ᶠ z : ℂ in 𝓝 0,base.bump z=0 :=
    notMem_tsupport_iff_eventuallyEq.mp (actual_base_zero_not_support Dov base)
  simpa only [markedGaugeScale] using
    (continuous_masked_phase_scale
      (fun q : Circle × Circle => ‖circleNormalBlock Dov q.1 q.2.val‖)
      hNorm base.bump hLocal)



#check actual_scale_continuous

open Lean Elab Command in
run_cmd do liftIO <| IO.println "PASSED actual_scale_continuous"

theorem actual_scale_bounds (base : MarkedGaugeBaseData Dov) (m M : ℝ)
    (hBound : ∀ theta u : Circle,m≤‖circleNormalBlock Dov theta u.val‖ ∧
      ‖circleNormalBlock Dov theta u.val‖≤M)
    (p : ℝ × ℂ) (u : Circle) :
    min 1 m≤markedGaugeScale Dov base p u ∧ markedGaugeScale Dov base p u≤max 1 M := by
  have hc := clippedTime_bounds p.1
  have hb := base.bounds p.2
  have ha : clippedTime p.1*base.bump p.2∈Icc (0:ℝ) 1 :=
    ⟨mul_nonneg hc.1 hb.1,
      (mul_le_mul_of_nonneg_left hb.2 hc.1).trans (by simpa only [mul_one] using hc.2)⟩
  exact convex_scale_bounds _ _ m M ha (hBound (direction p.2) u)

theorem actual_scale_initial (base : MarkedGaugeBaseData Dov) (z : ℂ) (u : Circle) :
    markedGaugeScale Dov base (0,z) u=1 := by
  have hc : clippedTime 0=0 := clippedTime_on_unit 0 ⟨le_rfl,zero_le_one⟩
  simp only [markedGaugeScale,hc,zero_mul,add_zero]

theorem actual_scale_outside (base : MarkedGaugeBaseData Dov)
    (t : ℝ) (z : ℂ) (u : Circle) (hz : z∉tsupport base.bump) :
    markedGaugeScale Dov base (t,z) u=1 := by
  have hb : base.bump z=0 := image_eq_zero_of_notMem_tsupport hz
  simp only [markedGaugeScale,hb,mul_zero,zero_mul,add_zero]

theorem actual_scale_circle (base : MarkedGaugeBaseData Dov)
    (t : ℝ) (theta u : Circle) :
    markedGaugeScale Dov base (t,theta.val) u=
      (1-clippedTime t)+clippedTime t*‖circleNormalBlock Dov theta u.val‖ := by
  have hDir : direction theta.val=theta := by
    simpa only [one_smul] using direction_smul_circle 1 zero_lt_one theta
  rw [markedGaugeScale,base.one,hDir]
  ring

end Poincare4D.ActualMarkedRadialGaugeParameters
#print axioms Poincare4D.ActualMarkedRadialGaugeParameters.actual_scale_continuous
