import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_66A_ActualDescentFramedEntry4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_91_RegularExitCoreEntry4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The new reserved-descent departure is narrowed only after
choosing a sphere-clear actual departure on the very same wide
body. The whole sphere framing, the full bB seam and the entire
open-body/obstacle clearances survive the relative narrowing. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}
  {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
  {ρ_B : Qv.Q.S.κ → ℝ}
  {W : CdxUltra25WideGlobalPlan Sel V ρ_B}
  {GN : CdxUltra25WideGluedNeckAndOuterData W}

/-- No cap supplier, global Case B elimination, or closed-local-fill
guard is assumed: the actual selected wide body already has the
initial regular departure. Narrow only the far end of this departure
so it meets the designated descent reserve with a full positive frame. -/
theorem cdx25B_actual_sphereClearExit_into_descentReserve
    (B : CdxUltra25WideBodyData GN)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g) {τ_m : ℝ} (hτm : 0 < τ_m)
    {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) k) :
    let p : S2BPuncIdx Sel := ⟨x,(B.branch x).puncEquiv j⟩
    let _t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    ∃ (d σ : ℝ) (A : Cdx25B2RegularAnnulus M),
      0 < d ∧ d ≤ 1/16 ∧ 0 < σ ∧ σ ≤ 1 ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        ((B.branch x).bB j).map q) ∧
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) =
        cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
          (torusThickMap (rotAngle2D ((1/8:ℝ)*(σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
            q.1.1.1 ((1+d) • rotAngle2D ((1/8:ℝ)*(σ • (q.1.2 : Euc 2)) 1) torusAntiE0))) ∧
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) ∈ cdxUltra25_selectedDescentReserve W p τ_m) ∧
      Disjoint (A.F '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs B x) ∧
      Disjoint (A.F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪
          ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (A.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing) ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (A.F '' cdx25B_annulus) := by
  intro p t
  obtain ⟨d,hd,hd',hOpen,hClear,hSphere,hSmall⟩ :=
    cdx25B_wide_exit_clear_sphere B x j Sph
  obtain ⟨hU,hSub,hcd,hbij,hinj,hOut,hIn,_,_,_,_⟩ :=
    cdxUltra25_actual_wide_meridianExitAnnulus GN B x j hd hd'
  let A : Cdx25B2RegularAnnulus M := {
    U := cdxUltra25_meridianExitAnnulusDom
    F := cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1 ∘ cdxUltra25_meridianExitAnnulusModel d
    hU := hU, hSub := hSub, hcd := hcd, hbij := hbij, hinj := hinj.mono hSub }
  obtain ⟨σ,hσ,hσ1,hFit⟩ := cdxUltra25_exists_exitFrame_in_descentBand
    (W.old.hp_params p) (W.old.hεmin_pos t) (W.old.hεmin_le p) hd hd'
    (show 0 < τ_m/64 by positivity) (GN.glued p).sgnV1
  obtain ⟨A',hFull,hOpenSub,hOuter,hInner⟩ :=
    cdxUltra25_relative_regularMeridianThin A hσ hσ1
  have hInnerEq (q : attachingRegion) :
      A'.F (handleToEuc4 q.1) =
        cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1
          (torusThickMap (rotAngle2D ((1/8:ℝ)*(σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
            q.1.1.1 ((1+d) • rotAngle2D ((1/8:ℝ)*(σ • (q.1.2 : Euc 2)) 1) torusAntiE0)) := by
    let q' : attachingRegion := ⟨(q.1.1, ⟨σ • q.1.2.1,
      mem_closedBall_zero_iff.mpr (by
        rw [norm_smul,Real.norm_of_nonneg hσ.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) hσ1).trans
          (mem_closedBall_zero_iff.mp q.1.2.2))⟩),q.2⟩
    rw [hInner]
    change A.F (handleToEuc4 q'.1) = _
    change (cdxUltra25_widePlanTEnd W.old p (GN.glued p).sgnV1 ∘ cdxUltra25_meridianExitAnnulusModel d) (handleToEuc4 q'.1) = _
    rw [hIn q']
    simp [cdxUltra25_wideExitRawFramed,q']
    rfl
  refine ⟨d,σ,A',hd,hd',hσ,hσ1,fun q => (hOuter q).trans (hOut q),
    hInnerEq,?_,hOpen.mono_left hOpenSub,hClear.mono_left hFull,hSphere.mono_left hFull,hSmall.mono hFull⟩
  intro q
  rw [hInnerEq]
  have hq : ‖σ • (q.1.2 : Euc 2)‖ ≤ σ := by
    rw [norm_smul,Real.norm_of_nonneg hσ.le]
    exact mul_le_of_le_one_right hσ.le (mem_closedBall_zero_iff.mp q.1.2.2)
  have hfit := hFit q.1.1.1 (σ • q.1.2.1) (mem_sphere_zero_iff_norm.mp q.2) hq
  exact ⟨_,hfit,rfl⟩

#print axioms cdx25B_actual_sphereClearExit_into_descentReserve
end Poincare4DModern.Core
