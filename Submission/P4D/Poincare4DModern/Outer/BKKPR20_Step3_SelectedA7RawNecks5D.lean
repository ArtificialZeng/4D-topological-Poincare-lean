import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_OuterCollarProducer5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_FixedRawProducer5D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContinuousMap ContDiff Manifold BigOperators

/-- The raw collar family is no longer a residual: it is constructed
from the actual selected geometric-dual output and diagonal marks. Do not
quantify over unrelated geometric dual packages or prepared L/G data. -/
def Step3SelectedA7RawNeckProducerResidual5D : Prop :=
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
    ∃ (A' : BKKPR20Step2Data5D hU S.Wctrl orient)
      (G : Step3GeometricDualPackage_A7 A'.belt A'.att),
      ∀ (θ_S θ_T : A'.ι → SphereS2) (p : A'.ι → M_mid),
        ∀ (hpS : ∀ i, (A'.belt i).core (θ_S i) = p i)
          (hpT : ∀ i, (A'.att (A'.perm i)).core (θ_T i) = p i)
          (hdiag : ∀ i, manifoldTransverseSign4D orient
          (annularSphereLocalCoreMap4D (A'.belt i) (θ_S i))
          (annularSphereLocalCoreMap4D (A'.att (A'.perm i)) (θ_T i))
          (sphereLocalCoord4D (θ_S i)) (sphereLocalCoord4D (θ_T i)) = 1),
        let Col := Classical.choice
          (exists_step3_outerCollarAvoidingDuals_5d A' G θ_S θ_T p hpS hpT hdiag)
        let F := G.toLocallyFiniteGeometry Col
        let X := step3_fixedRawGeometry A' F
          (isSmoothStablyParallelizable4D_regularLevel_cappedCylinder
            S.F_self_smooth_int S.regular_level_five_halves)
        Nonempty (Step3PreparedSmoothNeckWitness5D orient X.C X.S_big)



theorem step3_fixedRawProducer_of_selectedA7Necks
    (h : Step3SelectedA7RawNeckProducerResidual5D) : Step3FixedRawProducerResidual5D := by
  classical
  intro P _ _ _ _ _ _ U hU D eU δ_in S pkg hδ L₀ htrack
  let : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  dsimp only
  intro orient A
  obtain ⟨A',G,hA'⟩ := h S pkg hδ L₀ htrack orient A
  refine ⟨A', ?_⟩
  intro θ_S θ_T p hpS hpT hdiag
  let Col := Classical.choice
    (exists_step3_outerCollarAvoidingDuals_5d A' G θ_S θ_T p hpS hpT hdiag)
  exact ⟨Col.χ, Col.pairX, Col.pairY, G.toLocallyFiniteGeometry Col,
    hA' θ_S θ_T p hpS hpT hdiag⟩

theorem step3_prepared_smooth_obligation_of_selectedA7Necks
    (h : Step3SelectedA7RawNeckProducerResidual5D) : BKKPR20Step3Obligation5D_preparedSmoothNecks :=
  step3_prepared_smooth_obligation_of_fixedRawProducer
    (step3_fixedRawProducer_of_selectedA7Necks h)

#print axioms step3_fixedRawProducer_of_selectedA7Necks
#print axioms step3_prepared_smooth_obligation_of_selectedA7Necks

end Poincare4DModern.Outer
