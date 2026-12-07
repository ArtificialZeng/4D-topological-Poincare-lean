import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_07_MeridianCoreSlide4D

/-! Lift the continuous meridian slide to the given concrete body without
introducing a new global geometric hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}




set_option maxHeartbeats 800000 in
/-- The precise concrete S31C path is a continuous cylinder of core circles
through the specified chart, with its full image in the certified meridian
envelope and disjoint from all named obstacles. -/
theorem cdx25B_lifted_coreSlide
    (Body : Extra05ESub25BodyData G)
    (Spec : S31CSub25ConcreteShellBodySpec Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus) :
    let y := (Body.branch x).target j
    let t := s2bParBranchTorusIdx y
    let isB := y.2.1.isRight
    let T := (S1.t t.1).torusMap t.2.1
    let τ := Spec.τ_star x j
    let φ := Spec.φ_star x j
    let rg := Spec.r_gap x j
    let rs := Spec.r_seam x j
    ∃ H : C(unitInterval × BoundaryS1, M),
      (∀ u, H (0,u) = T (torusThickMap (s31cMerTubeTorusPt isB τ φ).1
        (s31cMerTubeTorusPt isB τ φ).2 (rg • u.1))) ∧
      (∀ u, H (1,u) = T (torusThickMap (s31cMerTubeTorusPt isB s31cMerTubeSeamAlpha 0).1
        (s31cMerTubeTorusPt isB s31cMerTubeSeamAlpha 0).2 (rs • u.1))) ∧
      Set.range H ⊆ Spec.U_mer x j ∧
      Disjoint (Set.range H) (⋃ z, (Body.branch z).bodyEnv) ∧
      Disjoint (Set.range H)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪
          (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
          SwarmV5Close.v5cStage1ExtObstacle S1 x.1 ∪
          (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) := by
  intro y t isB T τ φ rg rs
  let rc := Spec.r_cross x j
  have hτ : τ ≤ 7/64 := by linarith [(abs_le.mp (Spec.hp_params x j).hτ_abs).2]
  have hsc : rs ≤ rc := (Spec.hRadii x j).2.2.2.1
  have hcg : rc ≤ rg := (Spec.hRadii x j).2.2.2.2.1
  let h := cdx25B_coreSlide isB τ φ rg rc rs
  have hmem (p : unitInterval × BoundaryS1) :
      h p ∈ s31cMerTubeModelPath isB τ φ rg rc rs :=
    cdx25B_coreSlide_mem isB hτ hsc hcg p
  have hdom (p : unitInterval × BoundaryS1) :
      h p ∈ (S1.t t.1).torusOpenDom t.2.1 :=
    Spec.hVinj_dom t (Spec.hPath_sub_Vinj x j (hmem p))
  let H : C(unitInterval × BoundaryS1, M) :=
    ⟨T ∘ h, ((S1.t t.1).htor_cd t.2.1).continuousOn.comp_continuous
      (cdx25B_coreSlide_continuous isB τ φ rg rc rs) hdom⟩
  have hR : Set.range H ⊆ T '' s31cMerTubeModelPath isB τ φ rg rc rs := by
    rintro _ ⟨p, rfl⟩; exact ⟨h p, hmem p, rfl⟩
  refine ⟨H, fun u => ?_, fun u => ?_, ?_, ?_, ?_⟩
  · exact congrArg T (cdx25B_coreSlide_source isB τ φ rg rc rs u)
  · exact congrArg T (cdx25B_coreSlide_target isB τ φ rg rc rs u)
  · exact hR.trans ((Set.image_mono subset_union_right).trans (Spec.hUmer_exit_path x j))
  · exact (Spec.hPath_disj_body x j).mono_left hR
  · exact (Spec.hPath_disj_obs x j).mono_left (hR.trans (Set.image_mono subset_union_right))

#print axioms cdx25B_lifted_coreSlide
end Poincare4DModern.Core
