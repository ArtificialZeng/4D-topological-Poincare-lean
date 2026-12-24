import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_LocallyFiniteGeometryReduction5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_PreparedNeckWitness5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Prepared-output residual: the raw geometry producer chooses A', collars and
geometric duals. The control and spin assembly is performed by a theorem.
Necks are required only on the resulting chosen scale data and only for a
prepared existential disc/sphere witness, not for arbitrary inputs. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContinuousMap ContDiff Manifold BigOperators

structure Step3ChosenScaleGeometry5D
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (δ_det : ControlRadius) {ι κ χ : Type}
    (belt : ι → AnnularCInfFramedSphere M ∅)
    (att : κ → AnnularCInfFramedSphere M ∅)
    (perm : ι ≃ κ) (p : ι → M) (pairX : χ → ι) (pairY : χ → κ) where
  r : M → HalfLine
  hr : Continuous r
  hp : Tendsto r (cocompact M) (cocompact HalfLine)
  C : SmoothOuterCollarSystem r (step3CollarRadius δ_det) ι κ χ belt att perm p pairX pairY
  S_sys : AnnularSphereCollarDualSystem r δ_det (ι ⊕ κ) χ
  S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι ⊕ κ) χ
  hφ : ∀ l : χ, HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
    (C.φ l '' whitneyModelOuterThickOpen)
  hs : S_sys.sph = SmoothOuterCollarSystem.sph belt att
  hc : ∀ l : χ, S_sys.colCore l = C.φ l '' whitneyModelOuterCollar
  hbs : S_big.sph = SmoothOuterCollarSystem.sph belt att
  hbc : ∀ l : χ, S_big.colCore l = C.φ l '' whitneyModelBigCollar
  hfill : ∀ γ : C(BoundaryS1, M),
    ∃ G : C(ClosedD2, M),
      (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
      ∀ u : ClosedD2, ∃ z : BoundaryS1,
        dist (r (G u)) (r (γ z)) <
          min (chainControlRadius δ_det 4 (by omega) (r (G u)))
            (chainControlRadius (step3CollarRadius δ_det) 4 (by omega) (r (G u)))
  hSpin : ∀ k : χ, IsSpinCompatibleWhitneyCollar (C.φ k)

section Chosen
variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ_in : ControlRadius}
  {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ_in}
  {M : Type} [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {orient : SmoothOrientation4D M}
  (A : BKKPR20Step2Data5D hU Wctrl orient)
  {χ : Type} {p : A.ι → M} {pairX : χ → A.ι} {pairY : χ → A.κ}
  (F : Step3LocallyFiniteGeometry5D A.belt A.att A.perm p pairX pairY)
  (hSP : IsSmoothStablyParallelizable4D M) (δ_det : ControlRadius)

include F hSP

/-- The scale assembly is a producer, not an assumption on an arbitrary pair
of dual systems. -/
theorem exists_chosenScaleGeometry_of_locallyFinite :
    Nonempty (Step3ChosenScaleGeometry5D δ_det A.belt A.att A.perm p pairX pairY) := by
  obtain ⟨b, hb, hb_prop, _, hfill₀⟩ :=
    exists_middleLevel_const_loop_filling_5d Wctrl
      (reindexRegular23Cobordism5D A.R A.eι A.eκ) A.ctrl eU
  have hb' : IsProperMap b := isProperMap_iff_tendsto_cocompact.2 ⟨hb, hb_prop⟩
  obtain ⟨τ, hτ, hτp, hK⟩ :=
    exists_slow_coarsening_for_locallyFinite_compact_family b hb' F.K F.compact F.lf
  let b' := τ ∘ b
  let J := F.rebase (fun x => (b' x).1) hK
  have hb'p := isProperMap_iff_tendsto_cocompact.1 (hτp.comp hb')
  let B := max (4 * (A.ctrl.K : ℝ) + 2) 2
  have hB : 0 < B := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right _ _)
  obtain ⟨r, _, hr, hp, hpair⟩ :=
    exists_proper_controlRescaling_for_step3 b' hb'p.1 hb'p.2 B hB δ_det
  obtain ⟨C, S_sys, S_big, hφ, hs, hc, hbs, hbc, hSpin⟩ :=
    J.assemble hSP hr δ_det
      (fun x y hh => (hpair x y (hh.trans (le_max_right _ _))).1)
      A.combinedSphere_injective A.combinedSphere_bijective_fderiv
      A.combinedSphere_core_locallyFinite A.combinedSphere_core_inter_finite
  refine ⟨⟨r, hr, hp, C, S_sys, S_big, hφ, hs, hc, hbs, hbc, ?_, hSpin⟩⟩
  intro γ
  obtain ⟨G, hG, hnear⟩ := hfill₀ γ
  refine ⟨G, hG, fun u => ?_⟩
  obtain ⟨z, hz⟩ := hnear u
  have hτ_le := hτ.dist_le_mul (b (G u)) (b (γ z))
  simp only [Subtype.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hτ_le
  exact ⟨z, (hpair _ _ (hτ_le.trans (hz.trans (le_max_left _ _)))).1⟩

/-- A fixed chosen scale output of the proved producer. -/
def step3ChosenScaleGeometry :
    Step3ChosenScaleGeometry5D δ_det A.belt A.att A.perm p pairX pairY :=
  Classical.choice (exists_chosenScaleGeometry_of_locallyFinite A F hSP δ_det)

/-- The strengthened disc/sphere input certificate is itself produced for
the chosen control/collar system; the remaining witness requirement is the
geometric double tube, not the existence of regular disc and L data. -/
theorem step3ChosenScaleGeometry_preparedInput :
    let X := step3ChosenScaleGeometry A F hSP δ_det
    Nonempty (Step3PreparedNeckInput5D orient X.C X.S_big) := by
  classical
  let X := step3ChosenScaleGeometry A F hSP δ_det
  exact exists_preparedNeckInput_4d X.hr orient X.C X.hφ X.S_sys X.hs X.hc
    X.S_big X.hbs X.hbc X.hfill X.hSpin

end Chosen

/-- Joint residual for the chosen raw geometry and prepared neck outputs.
The controlled data is computed from F by the proved producer; the residual
does not quantify over arbitrary C, systems, or disc/sphere inputs. -/
def Step3PreparedProducerResidual5D : Prop :=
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
            Nonempty (Step3PreparedNeckWitness5D orient X.C X.S_big)

/-- Proposed selected-output neck interface. Unlike the universal frozen and
regular-typing variants, the neck is supplied for one prepared witness. -/
def BKKPR20Step3Obligation5D_preparedNecks : Prop :=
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
            Nonempty (Step3PreparedNeckWitness5D orient C S_big)

theorem step3_prepared_obligation_of_producer
    (h : Step3PreparedProducerResidual5D) : BKKPR20Step3Obligation5D_preparedNecks := by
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

#print axioms exists_chosenScaleGeometry_of_locallyFinite
#print axioms step3ChosenScaleGeometry_preparedInput
#print axioms step3_prepared_obligation_of_producer

end Poincare4DModern.Outer
