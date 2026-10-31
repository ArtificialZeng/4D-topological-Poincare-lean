import SameGProtectedFieldRegular

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGProtectedNormalField
open Set Function Metric Topology
open scoped Manifold ContDiff BigOperators
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualSameGProtectedAmbientCollar
open ActualIntegerFramingObstruction ActualOriginalNormalGermFootInputs
open ActualProtectedBoundaryNormalSeed ActualRelativeProtectedNormalField
open ActualSameGGlobalPushOff ActualSameGGlobalSignedPushOff ActualSameGPushOffNativeSign
open ActualSameGVariablePushOffCollisions ActualSameGVariableFieldEuler ActualBoundaryIntegerDegreeBridge
open ActualPrescribedGammaComplementHomotopy

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {beta : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c beta a}
  {R : MarkedBoundaryRefinement cap g C c beta a S} {U : Set X}

open ActualPrescribedGammaNonlinearWinding

/-- Literal boundary evaluation of the CONSTRUCTED field, not a substituted
normal loop or a zero-only equivalence. -/
theorem protected_boundary_loop_eq
    {M : MarkedBoundaryFrame cap c beta} (D : NormalizedMarkedComparison cap P G c beta M)
    (r : ℝ) (hr : 0<r) (h : ℂ → ℂ) (hh : ContDiff ℝ ∞ h)
    (hb : ∀ z∈sphere (0 : ℂ) 1,h z≠0)
    (htrace : ∀ theta : Circle,h (theta : ℂ)=r • (D.reading theta).val) :
    boundaryLoop zero_lt_one hh.continuous.continuousOn hb=scaledReading r hr D.reading := by
  apply ContinuousMap.ext
  intro theta
  apply Subtype.ext
  change h ((1 : ℝ) • (theta : ℂ))=r • (D.reading theta).val
  simpa only [one_smul] using htrace theta

 theorem protected_boundary_integer
    {M : MarkedBoundaryFrame cap c beta} (D : NormalizedMarkedComparison cap P G c beta M)
    (r : ℝ) (hr : 0<r) (h : ℂ → ℂ) (hh : ContDiff ℝ ∞ h)
    (hb : ∀ z∈sphere (0 : ℂ) 1,h z≠0)
    (htrace : ∀ theta : Circle,h (theta : ℂ)=r • (D.reading theta).val) :
    integerWinding (boundaryLoop zero_lt_one hh.continuous.continuousOn hb)=D.integer.value := by
  rw [protected_boundary_loop_eq D r hr h hh hb htrace]
  exact (scaledReading_winding r hr D.reading).trans D.integer.value_eq_integerWinding.symm

/-- Internal actual field construction discharges all former field,
regularity/finite-zero/boundary assumptions, then consumes the TRUE Euler
and physical whole-complement Gamma producers on the same G/GD/B. -/
theorem sameGProtectedNormalFieldTarget_holds : sameGProtectedNormalFieldTarget := by
  intro X _ _ _ _ cap g hc C P G hfree oX c beta a S R U Dov B M D GD
  obtain ⟨gamma,seed⟩ := exists_actual_seed Dov B D GD
  obtain ⟨seed⟩ := seed
  obtain ⟨h,hs,hprotected,hclose,hreg,hfinite⟩ := exists_regular_seed_field Dov GD seed
  have hsmall := regular_field_small Dov GD seed h hclose
  have hfeet := regular_field_feet Dov GD seed h hprotected
  have hboundary := regular_field_boundary Dov D GD seed h hprotected
  have hb := regular_field_boundary_nonzero Dov GD seed h hprotected
  have A := regular_field_constraints Dov GD seed h hsmall hfeet
  obtain ⟨E⟩ := actualVariableFieldEulerFromDataTarget_holds X cap hc P G hfree oX
    GD h seed.delta A hs hfinite hb hreg
  have hInteger := protected_boundary_integer D seed.r seed.r_pos h hs hb hboundary
  have hTotal := E.boundary_total
  rw [hInteger] at hTotal
  refine ⟨{
    gamma := gamma
    seed := seed
    h := h
    smooth := hs
    protected_trace := hprotected
    seed_close := hclose
    small := hsmall
    feet := hfeet
    constraints := A
    boundary := hboundary
    boundary_nonzero := hb
    regular := hreg
    finite_zeros := hfinite
    radius_lt_B := seed.r_lt_bound.trans gamma.radius_lt
    euler := E
    boundary_integer := hInteger
    actual_total := hTotal
    path := gamma.path seed.r seed.r_pos seed.r_lt_bound
    initial := ?_
    terminal := gamma.terminal seed.r seed.r_pos seed.r_lt_bound
    ambient := ?_ }⟩
  · intro theta
    rw [hboundary theta]
    exact gamma.initial seed.r seed.r_pos seed.r_lt_bound theta
  · intro q
    rw [hboundary q.2]
    exact gamma.ambient seed.r seed.r_pos seed.r_lt_bound q
end Poincare4D.ActualSameGProtectedNormalField
#print axioms Poincare4D.ActualSameGProtectedNormalField.sameGProtectedNormalFieldTarget_holds
