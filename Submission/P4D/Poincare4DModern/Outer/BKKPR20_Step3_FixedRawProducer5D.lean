import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_FixedRawGeometry5D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContinuousMap ContDiff Manifold BigOperators

/-- One fixed raw geometry and one actual prepared smooth neck witness,
without control-scale quantification. All scale and whole-loop control
is supplied by the proved fixed-geometry recontrol theorem. -/
def Step3FixedRawProducerResidual5D : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius} (S : BoundedSpreadPure23Data5D hU D eU δ_in)
    (_pkg : BoundedSpreadCobordismPackage5D S)
    (_hδ_small : ∀ t : HalfLine, δ_in t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (_hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
        δ_in (S.Wctrl.r (cappedBottom U (L₀ (t, x))))),
    let M_mid := BKKPR20MiddleLevel5D S
    letI : ChartedSpace Euc4 M_mid :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    ∀ (orient : SmoothOrientation4D M_mid) (A : BKKPR20Step2Data5D hU S.Wctrl orient),
    ∃ A' : BKKPR20Step2Data5D hU S.Wctrl orient,
      ∀ (θ_S θ_T : A'.ι → SphereS2) (p : A'.ι → M_mid),
        (∀ i, (A'.belt i).core (θ_S i) = p i) →
        (∀ i, (A'.att (A'.perm i)).core (θ_T i) = p i) →
        (∀ i, manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (A'.belt i) (θ_S i))
          (annularSphereLocalCoreMap4D (A'.att (A'.perm i)) (θ_T i))
          (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)) = 1) →
        ∃ (χ : Type) (pairX : χ → A'.ι) (pairY : χ → A'.κ),
          ∃ F : Step3LocallyFiniteGeometry5D A'.belt A'.att A'.perm p pairX pairY,
          let X := step3_fixedRawGeometry A' F
            (isSmoothStablyParallelizable4D_regularLevel_cappedCylinder
              S.F_self_smooth_int S.regular_level_five_halves)
          Nonempty (Step3PreparedSmoothNeckWitness5D orient X.C X.S_big)


theorem step3_prepared_smooth_obligation_of_fixedRawProducer
    (h : Step3FixedRawProducerResidual5D) : BKKPR20Step3Obligation5D_preparedSmoothNecks := by
  classical
  intro P _ _ _ _ _ _ U hU D eU δ_in S pkg hδ L₀ htrack
  let : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  dsimp only
  intro orient A
  obtain ⟨A', hA'⟩ := h S pkg hδ L₀ htrack orient A
  refine ⟨A', ?_⟩
  intro θ_S θ_T p hpS hpT hdiag
  obtain ⟨χ, pairX, pairY, F, hF⟩ := hA' θ_S θ_T p hpS hpT hdiag
  refine ⟨χ, pairX, pairY, ?_⟩
  let Y := step3_fixedRawGeometry A' F
    (isSmoothStablyParallelizable4D_regularLevel_cappedCylinder
      S.F_self_smooth_int S.regular_level_five_halves)
  obtain ⟨W⟩ : Nonempty (Step3PreparedSmoothNeckWitness5D orient Y.C Y.S_big) := hF
  intro δ_det
  obtain ⟨X,hW⟩ := exists_step3_fixedSmoothWitness_allScales A' F Y.C Y.S_big
    Y.hsub Y.hbs Y.hbc Y.hSpin W δ_det
  exact ⟨X.r, X.hr, X.hp, X.C, X.S_sys, X.S_big, X.hφ, X.hs, X.hc,
    X.hbs, X.hbc, X.hfill, X.hSpin, hW⟩

#print axioms step3_prepared_smooth_obligation_of_fixedRawProducer

end Poincare4DModern.Outer
