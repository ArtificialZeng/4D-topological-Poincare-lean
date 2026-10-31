import MarkedRadialParametersScalar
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
  apply continuous_iff_continuousAt.mpr
  intro p
  have hZC : Continuous (fun q : (ℝ × ℂ) × Circle => q.1.2) :=
    continuous_snd.comp continuous_fst
  by_cases hz : p.1.2=0
  · have hLocal : ∀ᶠ z : ℂ in 𝓝 0,base.bump z=0 :=
      notMem_tsupport_iff_eventuallyEq.mp (actual_base_zero_not_support Dov base)
    have hZ : Tendsto (fun q : (ℝ × ℂ) × Circle => q.1.2) (𝓝 p) (𝓝 p.1.2) :=
      hZC.continuousAt
    rw [hz] at hZ
    have hBump : ∀ᶠ q : (ℝ × ℂ) × Circle in 𝓝 p,base.bump q.1.2=0 := hZ.eventually hLocal
    have hEq : (fun q : (ℝ × ℂ) × Circle => markedGaugeScale Dov base q.1 q.2)
        =ᶠ[𝓝 p] (fun _ : (ℝ × ℂ) × Circle => (1:ℝ)) := by
      filter_upwards [hBump] with q hq
      simp only [markedGaugeScale,hq,mul_zero,zero_mul,add_zero]
    exact (continuousAt_const : ContinuousAt
      (fun _ : (ℝ × ℂ) × Circle => (1:ℝ)) p).congr_of_eventuallyEq hEq
  · have hDir : ContinuousAt (fun q : (ℝ × ℂ) × Circle => direction q.1.2) p :=
      (direction_continuousAt hz).comp hZC.continuousAt
    have hNormal : ContinuousAt
        (fun q : (ℝ × ℂ) × Circle => ‖circleNormalBlock Dov (direction q.1.2) q.2.val‖) p :=
      hNorm.continuousAt.comp (hDir.prodMk continuous_snd.continuousAt)
    have hTime : ContinuousAt (fun q : (ℝ × ℂ) × Circle => clippedTime q.1.1) p :=
      clippedTime_continuous.continuousAt.comp
        (continuous_fst.comp continuous_fst).continuousAt
    have hBump : ContinuousAt (fun q : (ℝ × ℂ) × Circle => base.bump q.1.2) p :=
      base.bump.continuous.continuousAt.comp hZC.continuousAt
    have hOne : ContinuousAt (fun _ : (ℝ × ℂ) × Circle => (1:ℝ)) p := continuousAt_const
    exact hOne.add ((hTime.mul hBump).mul (hNormal.sub hOne))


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
