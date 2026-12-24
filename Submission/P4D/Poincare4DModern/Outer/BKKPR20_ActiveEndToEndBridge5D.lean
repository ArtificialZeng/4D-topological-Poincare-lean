import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.TwoScaleProp16Interface4D
import Submission.P4D.Poincare4DModern.Outer.SimplyConnectedOrientationAndL0Control5D
import Submission.P4D.Poincare4DModern.Outer.WallTrappedMorseSmaleUnconditional5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_SmoothMorseLayerCobordism5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_BoundedSpreadLayers5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_ReindexCobordism5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_UnconditionalStep3Bridge5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # Conditional capped-cylinder product via BKKPR Chapter 20 and two-scale DET -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContinuousMap ContDiff Manifold BigOperators

/-- Legacy wall-trapped Step 1B obligation (pure same-level wall-trapped Morse structure + boundary collars). -/
def BKKPR20Step1BObligation5D_wallTrapped : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (_hL₀_proper : IsProperMap L₀) (δ_in : ControlRadius),
    ∃ S : WallTrappedSelfIndexedStructure hU D eU δ_in,
      (∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
        (S.critIdx w).1 = 2 ∨ (S.critIdx w).1 = 3) ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
        S.F_self w.1 = ((S.critIdx w).1 : ℝ)) ∧
      Nonempty (CappedBoundaryCollarData5D S) ∧
      (∀ (x : P) (t : unitInterval),
        dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
          δ_in (S.Wctrl.r (cappedBottom U (L₀ (t, x)))))

/-- Step 1B supplies the bounded-spread pure same-level Morse structure, its regular 2/3
cobordism package, and control of the bottom homotopy by the very control map used in the
Morse structure. -/
def BKKPR20Step1BObligation5D : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (_hL₀_proper : IsProperMap L₀) (δ_in : ControlRadius),
    ∃ S : BoundedSpreadPure23Data5D hU D eU δ_in,
      Nonempty (BoundedSpreadCobordismPackage5D S) ∧
      (∀ (x : P) (t : unitInterval),
        dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
          δ_in (S.Wctrl.r (cappedBottom U (L₀ (t, x)))))

/-- Any discharge of the legacy wall-trapped Step 1B obligation immediately discharges the
bounded-spread `BKKPR20Step1BObligation5D` via `BoundedSpreadCobordismPackage5D.ofPure23`. -/
theorem step1B_of_wallTrapped
    (h : BKKPR20Step1BObligation5D_wallTrapped) :
    BKKPR20Step1BObligation5D := by
  intro P _ _ _ _ _ _ U hU D eU L₀ hL₀_proper δ_in
  obtain ⟨S, hPure23, hSameLevel, ⟨C_col⟩, hL₀_track⟩ := h hU D eU L₀ hL₀_proper δ_in
  obtain ⟨pkg⟩ := exists_regular23_cobordism_and_slabControl_of_pure23_morse_5d S hPure23 hSameLevel C_col
  exact ⟨S.toBoundedSpreadPure23 hPure23 hSameLevel,
    ⟨BoundedSpreadCobordismPackage5D.ofPure23 hPure23 hSameLevel pkg⟩, hL₀_track⟩

section RegularMiddleLevel

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ_in : ControlRadius}

/-- The regular level used by the Step 1A package. -/
abbrev BKKPR20MiddleLevel5D (S : BoundedSpreadPure23Data5D hU D eU δ_in) :=
  {w : CappedInterior U // S.F_self w.1 = 5 / 2}

private theorem exists_middleOrientation
    [ContractibleSpace P] (S : BoundedSpreadPure23Data5D hU D eU δ_in) :
    letI : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    Nonempty (SmoothOrientation4D (BKKPR20MiddleLevel5D S)) := by
  obtain ⟨orientP, _⟩ := exists_locallyConst_smoothOrientation_of_contractible (m := 4) (M := P)
  let : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  let orient : SmoothOrientation 4 (BKKPR20MiddleLevel5D S) :=
    inducedRegularLevelOrientation_4d_general (smoothOrientation_of_product_interval U orientP)
      S.F_self_smooth_int S.regular_level_five_halves
  exact ⟨⟨orient.chartSign, orient.chartSign_eq_pm_one, orient.chartSign_compat,
    orient.chartSign_locallyConstant⟩⟩

end RegularMiddleLevel

/-- Step 2 produces the slid cobordism on the original cylinder with its bottom marking,
uniform slab control of the slid cobordism, and annular spheres realizing its tubes and
geometric Kronecker intersection matrix. The handle indices may change under rebinning. -/
structure BKKPR20Step2Data5D
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} (hU : IsOpen U) {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ)
    {M_mid : Type} [MetricSpace M_mid] [ChartedSpace Euc4 M_mid]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid] (orient : SmoothOrientation4D M_mid) where
  ι : Type
  κ : Type
  R : Regular23HandleCobordism5D (CappedCylinder U) P M_mid (⟨U, hU⟩ : TopologicalSpace.Opens P) ι κ
  c₂ : ℕ → ℕ
  c₃ : ℕ → ℕ
  eι : (Σ n, Fin (c₂ n)) ≃ ι
  eκ : (Σ m, Fin (c₃ m)) ≃ κ
  ctrl : Regular23SlabControl5D Wctrl (reindexRegular23Cobordism5D R eι eκ)
  bot_eq : ∀ x : P,
    (R.lo.collarLoHomeo.symm (x, ⟨0, le_rfl, by norm_num⟩)).1.1 = cappedBottom U x

  belt : ι → AnnularCInfFramedSphere M_mid ∅
  att : κ → AnnularCInfFramedSphere M_mid ∅
  hbelt_inj : ∀ i, Function.Injective (belt i).core
  hatt_inj : ∀ j, Function.Injective (att j).core
  hbelt_bij : ∀ (i : ι) (θ : SphereS2) (v : ClosedD2),
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((belt i).framing (θ, v)) ∘ annularSphereLocalFramedMap4D (belt i) θ)
        (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1)))
  hatt_bij : ∀ (j : κ) (θ : SphereS2) (v : ClosedD2),
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((att j).framing (θ, v)) ∘ annularSphereLocalFramedMap4D (att j) θ)
        (euc2ProdToEuc4 (sphereLocalCoord4D θ, v.1)))
  cS : ι → ℝ
  hcS_pos : ∀ i, 0 < cS i
  hcS_le : ∀ i, cS i ≤ 1 / 2
  cT : κ → ℝ
  hcT_pos : ∀ j, 0 < cT j
  hcT_le : ∀ j, cT j ≤ 1 / 2
  hloTube_eq : ∀ (i : ι) (u : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
    R.loTube i (u, θ) = (belt i).framing (θ, ⟨cS i • u.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcS_pos i)]
      have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2
      nlinarith only [hu, hcS_pos i, hcS_le i]⟩)
  hhiTube_eq : ∀ (j : κ) (θ : unitSphere 3) (v : Metric.closedBall (0 : Euc 2) 2),
    R.hiTube j (θ, v) = (att j).framing (θ, ⟨cT j • v.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos j)]
      have hv : ‖v.1‖ ≤ 2 := mem_closedBall_zero_iff.mp v.2
      nlinarith only [hv, hcT_pos j, hcT_le j]⟩)
  perm : ι ≃ κ
  hfin : ∀ i j, {q : SphereS2 × SphereS2 | (belt i).core q.1 = (att j).core q.2}.Finite
  htrans : ∀ i j (q : SphereS2 × SphereS2), (belt i).core q.1 = (att j).core q.2 →
    manifoldTransverseSign4D orient
      (annularSphereLocalCoreMap4D (belt i) q.1)
      (annularSphereLocalCoreMap4D (att j) q.2)
      (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  hkronecker : ∀ i j,
    letI : DecidableEq κ := Classical.decEq κ
    annularAlgInter orient (belt i) (att j) (hfin i j) = if perm i = j then 1 else 0

section CappedCylinder

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ_in : ControlRadius}

/-- Geometric realization of the controlled Step 2 slides on the Step 1A handle package. -/
def BKKPR20Step2Obligation5D : Prop :=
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
    letI : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    ∀ orient : SmoothOrientation4D (BKKPR20MiddleLevel5D S),
      Nonempty (BKKPR20Step2Data5D hU S.Wctrl orient)

/-- Step 3 applies finger moves to produce updated Step 2 data `A'` and supplies the compiled
collar, loop-filling, spin and neck inputs at every DET scale. The collar construction chooses
its excess-pair index set; its built-in `excess_cover` field requires coverage of all excess
intersections. -/
def BKKPR20Step3Obligation5D : Prop :=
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
            Nonempty (∀ (discCInf : ∀ k : χ, CInfFramedDisc (C.b_int k))
              (L : χ → AnnularCInfFramedSphere M_mid ∅),
              (∀ (k : χ) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 63 / 64 → (discCInf k).core u ∉ S_big.ObsAll) →
              (∀ k : χ, Set.range (L k).framing ⊆ C.φ k '' whitneyModelBigCollar) →
              (∀ (k : χ) (w : SphereS2) (v : ClosedD2), |w.1 2| ≤ 7 / 8 → (L k).framing (w, v) ∉ C.K_W) →
              (∀ (k l : χ), Disjoint (Set.range (L k).framing) (Set.range (C.b_int l).map)) →
              Pairwise (Disjoint on fun k : χ => Set.range (L k).framing) →
              (∀ k : χ, ∃ (u₀ : ClosedD2) (w₀ : SphereS2),
                |w₀.1 2| < 3 / 4 ∧
                (∀ (u : ClosedD2) (w : SphereS2), (discCInf k).core u = (L k).core w ↔ u = u₀ ∧ w = w₀) ∧
                manifoldTransverseSign4D orient (discCoreMap4D (discCInf k))
                  (annularSphereLocalCoreMap4D (L k) w₀) u₀.1 (sphereLocalCoord4D w₀) ≠ 0) →
              (∀ k₁ k₂ : χ, k₁ ≠ k₂ → Disjoint (Set.range (discCInf k₁).core) (Set.range (L k₂).core)) →
              DoubleTubedCliffordNeckFamily orient C discCInf L)

private theorem exists_cappedCylinder_product_preserving_bottom
    (hDET : TwoScaleGenuineSmoothCInfDETStatement)
    (hStep1B : BKKPR20Step1BObligation5D)
    (hStep2 : BKKPR20Step2Obligation5D)
    (hStep3 : BKKPR20Step3Obligation5D)
    (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) :
    ∃ e : CappedCylinder U ≃ₜ P × unitInterval, ∀ x : P, e (cappedBottom U x) = (x, 0) := by
  classical
  let δ : ControlRadius := ControlRadius.const (1 / 8) (by norm_num)
  obtain ⟨S, ⟨pkg⟩, hL₀_track⟩ := hStep1B hU D eU L₀ hL₀_proper δ
  let M_mid := BKKPR20MiddleLevel5D S
  let : ChartedSpace Euc4 M_mid :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  obtain ⟨orient⟩ := exists_middleOrientation S
  obtain ⟨A⟩ := hStep2 S pkg (fun _ => le_rfl) L₀ hL₀_track orient
  obtain ⟨A', buildA'⟩ := hStep3 S pkg (fun _ => le_rfl) L₀ hL₀_track orient A
  obtain ⟨θ_S, θ_T, p, _, _, _, _, _, _, _, _, _, hp_S, hp_T, hdiag, _⟩ :=
    extract_excess_pairs_of_kronecker_delta_4d orient A'.belt A'.att A'.hbelt_inj A'.hatt_inj
      A'.perm A'.hfin A'.htrans A'.hkronecker
  let T := mkLocalC1TransversePairData_of_annularSpheres A'.R A'.belt A'.att
    A'.cS A'.hcS_pos A'.hcS_le A'.cT A'.hcT_pos A'.hcT_le A'.hloTube_eq A'.hhiTube_eq A'.perm p θ_S θ_T hp_S hp_T
    (fun i => by
      simpa only [show (A'.belt i).framing (θ_S i, ⟨0, mem_closedBall_self zero_le_one⟩) = p i from hp_S i]
        using A'.hbelt_bij i (θ_S i) ⟨0, mem_closedBall_self zero_le_one⟩)
    (fun i => by
      simpa only [show (A'.att (A'.perm i)).framing (θ_T i, ⟨0, mem_closedBall_self zero_le_one⟩) = p i from hp_T i]
        using A'.hatt_bij (A'.perm i) (θ_T i) ⟨0, mem_closedBall_self zero_le_one⟩)
    (fun i => isManifoldTransverseAt_of_manifoldTransverseSign4D_ne_zero orient
      (by rw [hdiag i]; norm_num))
  obtain ⟨χ, pairX, pairY, buildStep3⟩ := buildA' θ_S θ_T p hp_S hp_T hdiag
  have buildGeom : ∀ δ_det : ControlRadius,
      ∃ (r : M_mid → HalfLine) (G : BKKPR20Step34AnnularGeomData r δ_det A'.ι A'.κ χ),
        G.perm = T.perm ∧ G.p = T.p ∧ G.S_sys.sph = SmoothOuterCollarSystem.sph A'.belt A'.att := by
    intro δ_det
    obtain ⟨r, hr, hr_prop, C, S_sys, S_big, hφ, hS_sph, hS_col, hSb_sph, hSb_col,
      hfill, hSpin, ⟨buildNecks⟩⟩ := buildStep3 δ_det
    obtain ⟨G, hG_perm, hG_p, hG_S⟩ :=
      exists_annularGeomData_of_step2_collars_and_necks_4d hr hr_prop orient
        (fun i => ⟨⟨θ_T i, hp_T i⟩, ⟨θ_S i, hp_S i⟩⟩)
        C hφ S_sys hS_sph hS_col S_big hSb_sph hSb_col hfill hSpin buildNecks
    exact ⟨r, G, hG_perm, hG_p, hG_S ▸ hS_sph⟩
  choose r G hPerm hP hS using buildGeom
  obtain ⟨e, he⟩ := product_of_regular23_and_annularGeomData_and_DET_5d hDET A'.R T
    (fun δ_det => ⟨r δ_det, G δ_det⟩) hPerm hP
    (fun δ_det i => by
      rw [hS δ_det]
      change Set.range (A'.belt i).core = _
      ext m
      have hcore (θ : SphereS2) :
          A'.R.loTube i (⟨0, by simp⟩, (θ : unitSphere 3)) = (A'.belt i).core θ := by
        rw [A'.hloTube_eq i ⟨0, by simp⟩ (θ : unitSphere 3)]
        simp only [smul_zero]; rfl
      exact ⟨fun ⟨θ, hθ⟩ => ⟨(θ : unitSphere 3), (hcore θ).trans hθ⟩,
        fun ⟨θ, hθ⟩ => ⟨(θ : SphereS2), (hcore θ).symm.trans hθ⟩⟩)
    (fun δ_det j => by
      rw [hS δ_det]
      change Set.range (A'.att j).core = _
      ext m
      have hcore (θ : SphereS2) :
          A'.R.hiTube j ((θ : unitSphere 3), ⟨0, by simp⟩) = (A'.att j).core θ := by
        rw [A'.hhiTube_eq j (θ : unitSphere 3) ⟨0, by simp⟩]
        simp only [smul_zero]; rfl
      exact ⟨fun ⟨θ, hθ⟩ => ⟨(θ : unitSphere 3), (hcore θ).trans hθ⟩,
        fun ⟨θ, hθ⟩ => ⟨(θ : SphereS2), (hcore θ).symm.trans hθ⟩⟩)
  exact ⟨e, fun m => A'.bot_eq m ▸ he m⟩

/-- The active Chapter 20 pipeline gives a capped-cylinder product. -/
theorem cappedCylinder_product_of_active_BKKPR20_pipeline_5d
    (hDET : TwoScaleGenuineSmoothCInfDETStatement)
    (hStep1B : BKKPR20Step1BObligation5D)
    (hStep2 : BKKPR20Step2Obligation5D)
    (hStep3 : BKKPR20Step3Obligation5D)
    (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) :
    Nonempty (CappedCylinder U ≃ₜ P × unitInterval) := by
  obtain ⟨e, _⟩ := exists_cappedCylinder_product_preserving_bottom
    hDET hStep1B hStep2 hStep3 hU D eU L₀ hL₀_proper
  exact ⟨e⟩

/-- The same product reduction with the two Chapter 16–18 inputs to two-scale DET. -/
theorem cappedCylinder_product_of_active_BKKPR20_pipeline_and_prop16_and_ch17_18_5d
    (hP1A :
      ∀ (η_fill : ControlRadius),
        let η₀ : ControlRadius := chainControlRadius η_fill 5 (by omega)
        let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
        ∃ (δ_geom : ControlRadius),
          ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
            [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
            (r : M → HalfLine) (K : Set M) (ι : Type)
            (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι),
            ∃ (OG : TwoScaleProp16_1Output P δ_out η_fill)
              (N₀ : OG.κ → Set M)
              (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
              (S_W : OG.κ → CInfFramedSphere M OG.obstacleWExt),
              (∀ k, Disjoint (N₀ k) OG.obstacleW) ∧
              (∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k)) ∧
              (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) ∧
              (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k)) ∧
              (∀ k, Set.range (S_W k).framing ⊆ interior (N₀ k)) ∧
              (∀ k, IsTransverseFramedSphereToStage1 (G_W k) (S_W k)) ∧
              (∀ k₁ k₂, k₁ ≠ k₂ →
                Disjoint (Set.range (S_W k₁).framing) (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
              (∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf)) ∧
              (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap)) ∧
              Pairwise (fun k₁ k₂ =>
                Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
                  (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
              (∀ k₁ k₂, k₁ ≠ k₂ →
                Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
                  (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
              (∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
                (G_W k).stage1.toThickened.intSet))
    (hP1B :
      ∀ (ε : ControlRadius),
        let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
        let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
        let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
        let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
        let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
        let η₀ : ControlRadius := chainControlRadius η_fill 5 (by omega)
        let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
        ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
          [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
          {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
          (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
          (OG : TwoScaleProp16_1Output P δ_out η_fill)
          (N₀ : OG.κ → Set M)
          (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
          (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
          (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
          (S_W : OG.κ → CInfFramedSphere M OG.obstacleWExt)
          (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
          (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k))
          (_hSW_sub : ∀ k, Set.range (S_W k).framing ⊆ interior (N₀ k))
          (_hSW_transv : ∀ k, IsTransverseFramedSphereToStage1 (G_W k) (S_W k))
          (_hSW_offdiag : ∀ k₁ k₂, k₁ ≠ k₂ →
            Disjoint (Set.range (S_W k₁).framing) (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
          (_hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap))
          (_hBody_pw : Pairwise (fun k₁ k₂ =>
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
          (_hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ →
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
            (G_W k).stage1.toThickened.intSet),
          Nonempty (FlatFramedDiskFamilyOutput r K ι P.boundary ε))
    (hStep1B : BKKPR20Step1BObligation5D)
    (hStep2 : BKKPR20Step2Obligation5D)
    (hStep3 : BKKPR20Step3Obligation5D)
    (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) :
    Nonempty (CappedCylinder U ≃ₜ P × unitInterval) :=
  cappedCylinder_product_of_active_BKKPR20_pipeline_5d
    (twoScaleGenuineSmoothCInfDETStatement_of_prop16_and_ch17_18 hP1A hP1B)
    hStep1B hStep2 hStep3 hU D eU L₀ hL₀_proper

end CappedCylinder

end Poincare4DModern.Outer

#print axioms Poincare4DModern.Outer.step1B_of_wallTrapped
#print axioms Poincare4DModern.Outer.cappedCylinder_product_of_active_BKKPR20_pipeline_5d
#print axioms Poincare4DModern.Outer.cappedCylinder_product_of_active_BKKPR20_pipeline_and_prop16_and_ch17_18_5d
