import Poincare4DModern.Outer.BKKPR20_Step3_A7_AttDuals5D
import Poincare4DModern.Outer.BKKPR20_Step3_A7_NonVacuity5D

/-!
# W2-A7 Acceptance: Step 3 Finger-Move Geometric Dual Producer (`a7_closed`)

Unconditionally discharges `Poincare4DModern.Outer.Step3FingerMoveProducer_A7` together with
the non-vacuity witness `step3GeometricDualPackage_A7_nonvacuous` and S3's additive regular-dual
chosen-output certificate `a7_regular_closed` (`exists_step3_fingerMoveProducer_regular_A7`).
-/

set_option autoImplicit false

open scoped Manifold ContDiff
open Poincare4DModern.Core Poincare4DModern.DiffTop Poincare4DModern.Outer

namespace Poincare4DModern.Accept

theorem a7_closed : Poincare4DModern.Outer.Step3FingerMoveProducer_A7 :=
  Poincare4DModern.Outer.step3FingerMoveProducer_A7

theorem a7_regular_closed
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius} (S : BoundedSpreadPure23Data5D hU D eU δ_in)
    (pkg : BoundedSpreadCobordismPackage5D S)
    (hδ_small : ∀ t : HalfLine, δ_in t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
        δ_in (S.Wctrl.r (cappedBottom U (L₀ (t, x))))) :
    let M_mid := BKKPR20MiddleLevel5D S
    letI : ChartedSpace Euc4 M_mid :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    ∀ (orient : SmoothOrientation4D M_mid), BKKPR20Step2Data5D hU S.Wctrl orient →
    ∃ (A' : BKKPR20Step2Data5D hU S.Wctrl orient)
      (G : Step3GeometricDualPackage_A7 A'.belt A'.att),
      ∀ (i : A'.ι ⊕ A'.κ) (w : SphereS2) (v : ClosedD2),
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((G.dual i).framing (w, v)) ∘ annularSphereLocalFramedMap4D (G.dual i) w)
            (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))) :=
  Poincare4DModern.Outer.exists_step3_fingerMoveProducer_regular_A7 S pkg hδ_small L₀ hL₀_track

theorem a7_nonvacuous :
    letI : ChartedSpace Euc4 (SphereS2 × SphereS2) := chartedSpaceS2xS2_A7
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ (SphereS2 × SphereS2) := isManifoldS2xS2_A7
    ∃ (belt : Unit → AnnularCInfFramedSphere (SphereS2 × SphereS2) ∅)
      (att : Unit → AnnularCInfFramedSphere (SphereS2 × SphereS2) ∅),
      Nonempty (Step3GeometricDualPackage_A7 belt att) :=
  Poincare4DModern.Outer.step3GeometricDualPackage_A7_nonvacuous

#print axioms Poincare4DModern.Accept.a7_closed
#print axioms Poincare4DModern.Accept.a7_regular_closed
#print axioms Poincare4DModern.Accept.a7_nonvacuous
#print axioms Poincare4DModern.Outer.exists_step3_fingerMoveProducer_regular_A7

end Poincare4DModern.Accept
