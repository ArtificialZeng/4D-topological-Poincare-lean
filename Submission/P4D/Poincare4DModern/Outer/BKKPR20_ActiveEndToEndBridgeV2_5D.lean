import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.TwoScaleProp16InterfaceV2_4D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ObligationV2_5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_ObligationReduction5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_PreparedGeometryResidual5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The active Chapter 20 capped-cylinder product reduction at the V2 outer
interfaces. The shell-path output of Step 1B is passed to Step 2 without
changing the control map. Both the adopted regular-neck interface and a
prepared-neck alternative are covered. The frozen bridge is unchanged. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContinuousMap ContDiff Manifold BigOperators

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ_in : ControlRadius}

private theorem exists_middleOrientation_v2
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


variable [ContractibleSpace P]

theorem exists_cappedCylinder_product_preserving_bottom_v2
    (hDET : TwoScaleGenuineSmoothCInfDETStatement)
    (hStep1B : BKKPR20Step1BObligation5D_v2)
    (hStep2 : BKKPR20Step2Obligation5D_v2)
    (hStep3 : BKKPR20Step3Obligation5D_regularNecks)
    (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) :
    ∃ e : CappedCylinder U ≃ₜ P × unitInterval, ∀ x : P, e (cappedBottom U x) = (x, 0) := by
  classical
  let δ : ControlRadius := ControlRadius.const (1 / 8) (by norm_num)
  obtain ⟨S, ⟨pkg⟩, hL₀_track, hPaths⟩ := hStep1B hU D eU L₀ hL₀_proper δ
  let M_mid := BKKPR20MiddleLevel5D S
  let : ChartedSpace Euc4 M_mid :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  obtain ⟨orient⟩ := exists_middleOrientation_v2 S
  obtain ⟨A⟩ := hStep2 S pkg hPaths (fun _ => le_rfl) L₀ hL₀_track orient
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
      hfill, hSpin, buildNecks⟩ := buildStep3 δ_det
    obtain ⟨G, hG_perm, hG_p, hG_S⟩ :=
      exists_annularGeomData_of_step2_collars_and_regular_necks_4d hr hr_prop orient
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
theorem cappedCylinder_product_of_active_BKKPR20_pipeline_v2_5d
    (hDET : TwoScaleGenuineSmoothCInfDETStatement)
    (hStep1B : BKKPR20Step1BObligation5D_v2)
    (hStep2 : BKKPR20Step2Obligation5D_v2)
    (hStep3 : BKKPR20Step3Obligation5D_regularNecks)
    (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) :
    Nonempty (CappedCylinder U ≃ₜ P × unitInterval) := by
  obtain ⟨e, _⟩ := exists_cappedCylinder_product_preserving_bottom_v2
    hDET hStep1B hStep2 hStep3 hU D eU L₀ hL₀_proper
  exact ⟨e⟩


#print axioms exists_cappedCylinder_product_preserving_bottom_v2
#print axioms cappedCylinder_product_of_active_BKKPR20_pipeline_v2_5d

/-- Conditional V2 product reduction with the prepared-neck candidate interface.
This alternative is not an assertion of the prepared-neck obligation. -/
theorem exists_cappedCylinder_product_preserving_bottom_preparedNecks_v2
    (hDET : TwoScaleGenuineSmoothCInfDETStatement)
    (hStep1B : BKKPR20Step1BObligation5D_v2)
    (hStep2 : BKKPR20Step2Obligation5D_v2)
    (hStep3 : BKKPR20Step3Obligation5D_preparedNecks)
    (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) :
    ∃ e : CappedCylinder U ≃ₜ P × unitInterval, ∀ x : P, e (cappedBottom U x) = (x, 0) := by
  classical
  let δ : ControlRadius := ControlRadius.const (1 / 8) (by norm_num)
  obtain ⟨S, ⟨pkg⟩, hL₀_track, hPaths⟩ := hStep1B hU D eU L₀ hL₀_proper δ
  let M_mid := BKKPR20MiddleLevel5D S
  let : ChartedSpace Euc4 M_mid :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  let : IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid :=
    (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
  obtain ⟨orient⟩ := exists_middleOrientation_v2 S
  obtain ⟨A⟩ := hStep2 S pkg hPaths (fun _ => le_rfl) L₀ hL₀_track orient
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
      hfill, hSpin, buildNecks⟩ := buildStep3 δ_det
    obtain ⟨G, hG_perm, hG_p, hG_S⟩ :=
      exists_annularGeomData_of_step2_collars_and_prepared_necks_4d hr hr_prop orient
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
theorem cappedCylinder_product_of_active_BKKPR20_preparedNecks_pipeline_v2_5d
    (hDET : TwoScaleGenuineSmoothCInfDETStatement)
    (hStep1B : BKKPR20Step1BObligation5D_v2)
    (hStep2 : BKKPR20Step2Obligation5D_v2)
    (hStep3 : BKKPR20Step3Obligation5D_preparedNecks)
    (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) :
    Nonempty (CappedCylinder U ≃ₜ P × unitInterval) := by
  obtain ⟨e, _⟩ := exists_cappedCylinder_product_preserving_bottom_preparedNecks_v2
    hDET hStep1B hStep2 hStep3 hU D eU L₀ hL₀_proper
  exact ⟨e⟩


#print axioms exists_cappedCylinder_product_preserving_bottom_preparedNecks_v2
#print axioms cappedCylinder_product_of_active_BKKPR20_preparedNecks_pipeline_v2_5d


/-- The V2 pillar inputs imply the V2 outer product, through the
already proved frozen two-scale DET statement. -/
theorem cappedCylinder_product_of_active_BKKPR20_pipeline_and_prop16_and_ch17_18_v2_5d
    (hP1A : hP1A_v2) (hP1B : hP1B_v2)
    (hStep1B : BKKPR20Step1BObligation5D_v2)
    (hStep2 : BKKPR20Step2Obligation5D_v2)
    (hStep3 : BKKPR20Step3Obligation5D_regularNecks)
    (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) :
    Nonempty (CappedCylinder U ≃ₜ P × unitInterval) :=
  cappedCylinder_product_of_active_BKKPR20_pipeline_v2_5d
    (twoScaleGenuineSmoothCInfDETStatement_of_v2 hP1A hP1B)
    hStep1B hStep2 hStep3 hU D eU L₀ hL₀_proper

/-- Candidate prepared-neck analogue of the V2 pillar-to-product consumer.
This is a conditional theorem with the prepared-neck obligation as input. -/
theorem cappedCylinder_product_of_active_BKKPR20_preparedNecks_pipeline_and_prop16_and_ch17_18_v2_5d
    (hP1A : hP1A_v2) (hP1B : hP1B_v2)
    (hStep1B : BKKPR20Step1BObligation5D_v2)
    (hStep2 : BKKPR20Step2Obligation5D_v2)
    (hStep3 : BKKPR20Step3Obligation5D_preparedNecks)
    (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) :
    Nonempty (CappedCylinder U ≃ₜ P × unitInterval) :=
  cappedCylinder_product_of_active_BKKPR20_preparedNecks_pipeline_v2_5d
    (twoScaleGenuineSmoothCInfDETStatement_of_v2 hP1A hP1B)
    hStep1B hStep2 hStep3 hU D eU L₀ hL₀_proper

#print axioms cappedCylinder_product_of_active_BKKPR20_pipeline_and_prop16_and_ch17_18_v2_5d
#print axioms cappedCylinder_product_of_active_BKKPR20_preparedNecks_pipeline_and_prop16_and_ch17_18_v2_5d

end Poincare4DModern.Outer
