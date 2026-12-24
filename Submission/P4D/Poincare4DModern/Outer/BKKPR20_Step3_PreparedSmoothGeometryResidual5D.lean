import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_PreparedGeometryResidual5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_PreparedSmoothNeckWitness5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Candidate corrected selected-output contract; existing scale and prepared-input producers are reused. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContinuousMap ContDiff Manifold BigOperators

/-- Joint residual for the chosen raw geometry and prepared neck outputs.
The controlled data is computed from F by the proved producer; the residual
does not quantify over arbitrary C, systems, or disc/sphere inputs. -/
def Step3PreparedSmoothProducerResidual5D : Prop :=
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
          ∀ δ_det : ControlRadius,
            let X := step3ChosenScaleGeometry A' F
              (isSmoothStablyParallelizable4D_regularLevel_cappedCylinder
                S.F_self_smooth_int S.regular_level_five_halves) δ_det
            Nonempty (Step3PreparedSmoothNeckWitness5D orient X.C X.S_big)

/-- Proposed selected-output neck interface. Unlike the universal frozen and
regular-typing variants, the neck is supplied for one prepared witness. -/
def BKKPR20Step3Obligation5D_preparedSmoothNecks : Prop :=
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
          ∀ δ_det : ControlRadius,
          ∃ (r : M_mid → HalfLine)
            (_hr : Continuous r)
            (_hr_prop : Filter.Tendsto r (Filter.cocompact M_mid) (Filter.cocompact HalfLine))
            (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det) A'.ι A'.κ χ
              A'.belt A'.att A'.perm p pairX pairY)
            (S_sys : AnnularSphereCollarDualSystem r δ_det (A'.ι ⊕ A'.κ) χ)
            (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (A'.ι ⊕ A'.κ) χ),
            (∀ l : χ, HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
              (C.φ l '' whitneyModelOuterThickOpen)) ∧
            S_sys.sph = SmoothOuterCollarSystem.sph A'.belt A'.att ∧
            (∀ l : χ, S_sys.colCore l = C.φ l '' whitneyModelOuterCollar) ∧
            S_big.sph = SmoothOuterCollarSystem.sph A'.belt A'.att ∧
            (∀ l : χ, S_big.colCore l = C.φ l '' whitneyModelBigCollar) ∧
            (∀ γ : C(BoundaryS1, M_mid),
              ∃ G : C(ClosedD2, M_mid),
                (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
                ∀ u : ClosedD2, ∃ z : BoundaryS1,
                  dist (r (G u)) (r (γ z)) <
                    min (chainControlRadius δ_det 4 (by omega) (r (G u)))
                      (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r (G u)))) ∧
            (∀ k : χ, IsSpinCompatibleWhitneyCollar (C.φ k)) ∧
            Nonempty (Step3PreparedSmoothNeckWitness5D orient C S_big)

theorem step3_prepared_smooth_obligation_of_producer
    (h : Step3PreparedSmoothProducerResidual5D) : BKKPR20Step3Obligation5D_preparedSmoothNecks := by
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
  intro δ_det
  let X := step3ChosenScaleGeometry A' F
    (isSmoothStablyParallelizable4D_regularLevel_cappedCylinder
      S.F_self_smooth_int S.regular_level_five_halves) δ_det
  exact ⟨X.r, X.hr, X.hp, X.C, X.S_sys, X.S_big, X.hφ, X.hs, X.hc,
    X.hbs, X.hbc, X.hfill, X.hSpin, hF δ_det⟩

#print axioms step3_prepared_smooth_obligation_of_producer

end Poincare4DModern.Outer
