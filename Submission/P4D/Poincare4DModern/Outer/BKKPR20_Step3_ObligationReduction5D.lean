import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_ControlledGeometryReduction5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_MiddleLevelParallelizable5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SphereCoreControl5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_RegularNeckConsumer5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Step 3 reductions. The geometry hypothesis is a residual finger-move,
collar and geometric-dual production problem, with uniform slab spread.
The regular neck interface is a proposed repair of the frozen universal one. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContinuousMap ContDiff Manifold BigOperators

/-- A scale-independent residual on the updated Step 2 data. The extra index
predicate permits the separate, stronger no-excess special case. -/
def Step3UnscaledGeometryResidual5D (χOK : Type → Prop) : Prop :=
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
          χOK χ ∧
          Nonempty (Step3UnscaledGeometry5D
            (regular23UpperMiddleRadius (Wctrl := S.Wctrl)
              (reindexRegular23Cobordism5D A'.R A'.eι A'.eκ))
            A'.belt A'.att A'.perm p pairX pairY)

/-- Residual geometric production with no restriction on the excess index. -/
def Step3GeometryResidual5D : Prop :=
  Step3UnscaledGeometryResidual5D (fun _ => True)

/-- A sufficient, stronger geometric cancellation hypothesis for the frozen
statement, which bypasses its problematic nonempty-family neck requirement.
Not asserted to hold in the real Step 3 construction. -/
def Step3GeometricCancellationResidual5D : Prop :=
  Step3UnscaledGeometryResidual5D IsEmpty

/-- All the frozen Step 3 conclusions except the neck producer. -/
def Step3ControlledGeometryObligation5D (χOK : Type → Prop) : Prop :=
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
          χOK χ ∧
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
            (∀ k : χ, IsSpinCompatibleWhitneyCollar (C.φ k))

/-- Proposed Step 3 interface with the neck builder restricted to regular data. -/
def BKKPR20Step3Obligation5D_regularNecks : Prop :=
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
            Step3RegularNeckBuilder5D orient C S_big

/-- Residual regular neck production at the actual two-scale geometric interface.
No assertion of its existence is made here. -/
def Step3RegularNeckProduction5D : Prop :=
  ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {r : M → HalfLine} (hr : Continuous r)
    (hp : Tendsto r (cocompact M) (cocompact HalfLine))
    {δ_det : ControlRadius} {ι κ χ : Type}
    {belt : ι → AnnularCInfFramedSphere M ∅}
    {att : κ → AnnularCInfFramedSphere M ∅}
    {perm : ι ≃ κ} {p : ι → M} {pairX : χ → ι} {pairY : χ → κ}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det) ι κ χ belt att perm p pairX pairY)
    (S_sys : AnnularSphereCollarDualSystem r δ_det (ι ⊕ κ) χ)
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι ⊕ κ) χ),
    (∀ l : χ, HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
      (C.φ l '' whitneyModelOuterThickOpen)) →
    S_sys.sph = SmoothOuterCollarSystem.sph belt att →
    (∀ l : χ, S_sys.colCore l = C.φ l '' whitneyModelOuterCollar) →
    S_big.sph = SmoothOuterCollarSystem.sph belt att →
    (∀ l : χ, S_big.colCore l = C.φ l '' whitneyModelBigCollar) →
    (∀ γ : C(BoundaryS1, M),
      ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1,
          dist (r (G u)) (r (γ z)) <
            min (chainControlRadius δ_det 4 (by omega) (r (G u)))
              (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r (G u)))) →
    (∀ k : χ, IsSpinCompatibleWhitneyCollar (C.φ k)) →
    Step3RegularNeckBuilder5D orient C S_big

/-- All scales of the control, loop filling, spin and dual-system conclusions
follow from one scale-independent geometric package. -/
theorem step3_controlled_geometry_of_unscaled
    {χOK : Type → Prop} (h : Step3UnscaledGeometryResidual5D χOK) :
    Step3ControlledGeometryObligation5D χOK := by
  classical
  intro P _ _ _ _ _ _ U hU D eU δ_in S pkg hδ L₀ htrack
  let M_mid := BKKPR20MiddleLevel5D S
  let : ChartedSpace Euc4 M_mid :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  dsimp only
  intro orient A
  obtain ⟨A', hA'⟩ := h S pkg hδ L₀ htrack orient A
  refine ⟨A', ?_⟩
  intro θ_S θ_T p hpS hpT hdiag
  obtain ⟨χ, pairX, pairY, hχ, ⟨J⟩⟩ := hA' θ_S θ_T p hpS hpT hdiag
  refine ⟨χ, pairX, pairY, hχ, ?_⟩
  intro δ_det
  obtain ⟨r, hr, hp, hfill, hPair⟩ := exists_rescaled_middleLevel_loop_filling_for_step3_5d
    S.Wctrl (reindexRegular23Cobordism5D A'.R A'.eι A'.eκ) A'.ctrl eU J.B δ_det
  have hSP : IsSmoothStablyParallelizable4D M_mid :=
    isSmoothStablyParallelizable4D_regularLevel_cappedCylinder S.F_self_smooth_int
      S.regular_level_five_halves
  obtain ⟨C, S_sys, S_big, hφ, hs, hc, hbs, hbc, hSpin⟩ :=
    J.assemble hSP hr δ_det (fun x y hh => (hPair x y hh).1)
      A'.combinedSphere_injective A'.combinedSphere_bijective_fderiv
      A'.combinedSphere_core_locallyFinite A'.combinedSphere_core_inter_finite
  exact ⟨r, hr, hp, C, S_sys, S_big, hφ, hs, hc, hbs, hbc, hfill, hSpin⟩

/-- Conditional repaired Step 3, with exactly the five geometric/control
conjuncts, loop filling, and spin of the frozen statement. Only the neck input
contract is strengthened. -/
theorem step3_regular_obligation_of_residuals
    (hGeom : Step3GeometryResidual5D) (hNeck : Step3RegularNeckProduction5D) :
    BKKPR20Step3Obligation5D_regularNecks := by
  classical
  intro P _ _ _ _ _ _ U hU D eU δ_in S pkg hδ L₀ htrack
  let : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  dsimp only
  intro orient A
  obtain ⟨A', hA'⟩ := step3_controlled_geometry_of_unscaled (χOK := fun _ => True) hGeom S pkg hδ L₀ htrack orient A
  refine ⟨A', ?_⟩
  intro θ_S θ_T p hpS hpT hdiag
  obtain ⟨χ, pairX, pairY, _, hχ⟩ := hA' θ_S θ_T p hpS hpT hdiag
  refine ⟨χ, pairX, pairY, ?_⟩
  intro δ_det
  obtain ⟨r, hr, hp, C, S_sys, S_big, hφ, hs, hc, hbs, hbc, hfill, hSpin⟩ := hχ δ_det
  exact ⟨r, hr, hp, C, S_sys, S_big, hφ, hs, hc, hbs, hbc, hfill, hSpin,
    hNeck orient hr hp C S_sys S_big hφ hs hc hbs hbc hfill hSpin⟩

/-- The original neck structure exists over an empty index family, entirely
independently of the (possibly singular) input parametrizations. -/
def emptyDoubleTubedCliffordNeckFamily5D
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {r : M → HalfLine} {δ_det : ControlRadius} {ι κ χ : Type} [IsEmpty χ]
    {belt : ι → AnnularCInfFramedSphere M ∅}
    {att : κ → AnnularCInfFramedSphere M ∅}
    {perm : ι ≃ κ} {p : ι → M} {pairX : χ → ι} {pairY : χ → κ}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι κ χ belt att perm p pairX pairY)
    (discCInf : ∀ k : χ, CInfFramedDisc (C.b_int k))
    (L : χ → AnnularCInfFramedSphere M ∅) :
    DoubleTubedCliffordNeckFamily orient C discCInf L := by
  constructor <;> first
  | exact fun k => isEmptyElim k
  | exact locallyFinite_of_finite _

/-- A sufficient reduction of the unchanged frozen target in the special
case of geometric cancellation. The stronger no-excess hypothesis is not
claimed to be a consequence of algebraic cancellation. -/
theorem step3_frozen_of_geometric_cancellation
    (hGeom : Step3GeometricCancellationResidual5D) : BKKPR20Step3Obligation5D := by
  classical
  intro P _ _ _ _ _ _ U hU D eU δ_in S pkg hδ L₀ htrack
  let : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  dsimp only
  intro orient A
  obtain ⟨A', hA'⟩ := step3_controlled_geometry_of_unscaled (χOK := IsEmpty) hGeom S pkg hδ L₀ htrack orient A
  refine ⟨A', ?_⟩
  intro θ_S θ_T p hpS hpT hdiag
  obtain ⟨χ, pairX, pairY, hEmpty, hχ⟩ := hA' θ_S θ_T p hpS hpT hdiag
  letI : IsEmpty χ := hEmpty
  refine ⟨χ, pairX, pairY, ?_⟩
  intro δ_det
  obtain ⟨r, hr, hp, C, S_sys, S_big, hφ, hs, hc, hbs, hbc, hfill, hSpin⟩ := hχ δ_det
  refine ⟨r, hr, hp, C, S_sys, S_big, hφ, hs, hc, hbs, hbc, hfill, hSpin, ⟨?_⟩⟩
  intro discCInf L _ _ _ _ _ _ _
  exact emptyDoubleTubedCliffordNeckFamily5D orient C discCInf L

#print axioms step3_controlled_geometry_of_unscaled
#print axioms step3_regular_obligation_of_residuals
#print axioms step3_frozen_of_geometric_cancellation

end Poincare4DModern.Outer
