import SameGProtectedFieldSeed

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

/-- Actual root mask+Sard factory, protecting the entire original closed feet
and original unit circle. No finite/regular field is assumed. -/
theorem exists_regular_seed_field
    (Dov : SameGMarkedOverlap cap g C P G c beta a S R U)
    (GD : SameGGlobalPushOffData G) {rBound : ℝ}
    (seed : ProtectedBoundarySeed (wholeSourceFeet G) (normalGerm Dov) (GD.epsilon/2) rBound) :
    ∃ h : ℂ → ℂ,ContDiff ℝ ∞ h ∧
      EqOn h seed.h0 (wholeSourceFeet G ∪ sphere (0 : ℂ) 1) ∧
      (∀ z,dist (h z) (seed.h0 z)<GD.epsilon/4) ∧
      (∀ z∈zeroSource disk h,LinearMap.det (fderiv ℝ h z).toLinearMap≠0) ∧
      (zeroSource disk h).Finite := by
  have hA : IsClosed (wholeSourceFeet G ∪ sphere (0 : ℂ) 1) :=
    (wholeSourceFeet_compact (G := G)).isClosed.union isClosed_sphere
  obtain ⟨h,hs,ht,hclose,hreg,hfinite⟩ := actual_protected_finite_normal_field seed.h0 seed.smooth
    (wholeSourceFeet G ∪ sphere (0 : ℂ) 1) hA seed.protected_nonzero disk
    (isCompact_closedBall (0 : ℂ) 1) (GD.epsilon/4) (div_pos GD.epsilon_pos (by norm_num))
  exact ⟨h,hs,ht,hclose,fun z hz => hreg z hz.1 hz.2,hfinite⟩

/-- True arithmetic margin: perturbation <epsilon/4 plus the seed bound
(epsilon/2)/4 stays strictly below the SAME caller GD.epsilon. -/
theorem regular_field_small
    (Dov : SameGMarkedOverlap cap g C P G c beta a S R U)
    (GD : SameGGlobalPushOffData G) {rBound : ℝ}
    (seed : ProtectedBoundarySeed (wholeSourceFeet G) (normalGerm Dov) (GD.epsilon/2) rBound)
    (h : ℂ → ℂ) (hclose : ∀ z,dist (h z) (seed.h0 z)<GD.epsilon/4) :
    ∀ z,‖h z‖<GD.epsilon := by
  intro z
  have hn : ‖h z‖≤dist (h z) (seed.h0 z)+‖seed.h0 z‖ := by
    simpa only [dist_eq_norm,sub_add_cancel] using norm_add_le (h z-seed.h0 z) (seed.h0 z)
  have hs := seed.uniform_quarter z
  have hc := hclose z
  have hp := GD.epsilon_pos
  linarith

 theorem regular_field_feet
    (Dov : SameGMarkedOverlap cap g C P G c beta a S R U)
    (GD : SameGGlobalPushOffData G) {rBound : ℝ}
    (seed : ProtectedBoundarySeed (wholeSourceFeet G) (normalGerm Dov) (GD.epsilon/2) rBound)
    (h : ℂ → ℂ) (htrace : EqOn h seed.h0 (wholeSourceFeet G ∪ sphere (0 : ℂ) 1)) :
    EqOn h (fun _ => seed.delta) (wholeSourceFeet G) := by
  intro z hz
  exact (htrace (Or.inl hz)).trans (seed.feet hz)

 theorem regular_field_boundary
    (Dov : SameGMarkedOverlap cap g C P G c beta a S R U)
    {M : MarkedBoundaryFrame cap c beta} (D : NormalizedMarkedComparison cap P G c beta M)
    (GD : SameGGlobalPushOffData G) {rBound : ℝ}
    (seed : ProtectedBoundarySeed (wholeSourceFeet G) (normalGerm Dov) (GD.epsilon/2) rBound)
    (h : ℂ → ℂ) (htrace : EqOn h seed.h0 (wholeSourceFeet G ∪ sphere (0 : ℂ) 1)) :
    ∀ theta : Circle,h (theta : ℂ)=seed.r • (D.reading theta).val := by
  intro theta
  rw [htrace (Or.inr theta.property),seed.boundary _ theta.property,normalGerm_circle Dov D theta]

 theorem regular_field_boundary_nonzero
    (Dov : SameGMarkedOverlap cap g C P G c beta a S R U)
    (GD : SameGGlobalPushOffData G) {rBound : ℝ}
    (seed : ProtectedBoundarySeed (wholeSourceFeet G) (normalGerm Dov) (GD.epsilon/2) rBound)
    (h : ℂ → ℂ) (htrace : EqOn h seed.h0 (wholeSourceFeet G ∪ sphere (0 : ℂ) 1)) :
    ∀ z∈sphere (0 : ℂ) 1,h z≠0 := by
  intro z hz
  rw [htrace (Or.inr hz)]
  exact seed.protected_nonzero z (Or.inr hz)

/-- BOTH complete closed G.delta feet feed the actual variable constraints. -/
theorem regular_field_constraints
    (Dov : SameGMarkedOverlap cap g C P G c beta a S R U)
    (GD : SameGGlobalPushOffData G) {rBound : ℝ}
    (seed : ProtectedBoundarySeed (wholeSourceFeet G) (normalGerm Dov) (GD.epsilon/2) rBound)
    (h : ℂ → ℂ) (hsmall : ∀ z,‖h z‖<GD.epsilon)
    (hfeet : EqOn h (fun _ => seed.delta) (wholeSourceFeet G)) :
    VariableFieldConstraints GD h seed.delta := by
  refine ⟨fun z _ => mem_ball_zero_iff.mpr (hsmall z),
    mem_ball_zero_iff.mpr (seed.delta_small.trans (half_lt_self GD.epsilon_pos)),
    seed.delta_nonzero,?_,?_⟩
  · intro i v hv
    apply hfeet
    exact mem_iUnion.mpr ⟨i,Or.inl ⟨v,hv,rfl⟩⟩
  · intro i v hv
    apply hfeet
    exact mem_iUnion.mpr ⟨i,Or.inr ⟨v,hv,rfl⟩⟩
end Poincare4D.ActualSameGProtectedNormalField
#print axioms Poincare4D.ActualSameGProtectedNormalField.exists_regular_seed_field
#print axioms Poincare4D.ActualSameGProtectedNormalField.regular_field_constraints
