import GenuineTorusPhaseJet

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapGenuineTorusCount
open Set Function Filter Metric Topology
open ActualIntegerFrequencyTwistPatch EndpointFlatTwistStrip
open ActualCurvedTorusPhaseReduction
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
  AddCommGroup.toAddCommMonoid

/-- At a genuine phase zero the varying radial multiplier contributes no derivative term. -/
theorem torusReading_hasFDerivAt_zero (beta : ℂ) (epsilon : ℝ) (m : ℤ) (q : Plane)
    (hz : phaseLift beta epsilon (sourceClock m q)=0) :
    HasFDerivAt (torusReading beta epsilon m)
      (q.2 • ((fderiv ℝ (phaseLift beta epsilon) (sourceClock m q)).comp
        (clockLinear (clockScalar m q.1)))) q := by
  have hp := ((phaseLift_smooth beta epsilon).differentiable (by simp)
    (sourceClock m q)).hasFDerivAt
  have hf := hp.comp q (sourceClock_hasFDerivAt m q)
  have hv : HasFDerivAt (fun z : Plane => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    hasFDerivAt_snd
  convert hv.smul hf using 1
  · funext w
    exact torusReading_factor beta epsilon m w
  · simp [hz]

theorem scalar_identity_isInvertible (v : ℝ) (hv : v≠0) :
    (v • ContinuousLinearMap.id ℝ Plane).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := v⁻¹ • ContinuousLinearMap.id ℝ Plane)
  · apply ContinuousLinearMap.ext
    intro w
    simp [smul_smul,hv]
  · apply ContinuousLinearMap.ext
    intro w
    simp [smul_smul,hv]

/-- True two-normal-reading regularity, conditional only on the genuine phase and clock jets. -/
theorem torusReading_regular_of_phase (beta : ℂ) (epsilon : ℝ) (m : ℤ) (q : Plane)
    (hv : 0<q.2) (hz : phaseLift beta epsilon (sourceClock m q)=0)
    (hp : (fderiv ℝ (phaseLift beta epsilon) (sourceClock m q)).IsInvertible)
    (hk : (clockLinear (clockScalar m q.1)).IsInvertible) :
    (fderiv ℝ (torusReading beta epsilon m) q).IsInvertible := by
  rw [(torusReading_hasFDerivAt_zero beta epsilon m q hz).fderiv]
  have h := (scalar_identity_isInvertible q.2 (ne_of_gt hv)).comp (hp.comp hk)
  simpa only [ContinuousLinearMap.smul_comp,ContinuousLinearMap.id_comp] using h

end Poincare4D.ActualUnitCapGenuineTorusCount
#print axioms Poincare4D.ActualUnitCapGenuineTorusCount.torusReading_regular_of_phase
