import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_79_ExitTurnModelLift4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_88_BudgetedNativeTurnChart4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01B_ExitTurnModel4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Use one preselected native chart and native control room.
The actual outgoing radius is bounded by a positive function of
the actual displacement along the seam direction, and the exit
center is within any prescribed relative error of that point. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
section Pointwise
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



theorem cdx25B_wide_budgeted_native_radial_exit
    (B : CdxUltra25WideBodyData GN)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (B.branch x).g)
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv)
      (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1)
    (z : BoundaryS1) {T : ℝ} (hT : 0 < T)
    (budget : ℝ → ℝ) (hBudget : ∀ t > 0, 0 < budget t)
    {c : ℝ} (hc : 0 < c) {Room : Set M} (hRoom : IsOpen Room)
    (hRoomSub : let t := s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1
      (S1.T t.1).stage.toThickened.thickening ⊆ Room)
    (hSmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) Room)
    {U_nat : Set Euc4} (hU_nat : IsOpen U_nat)
    (hU_sub : cdx25B_nativeRetProduct (S1 := S1)
      (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1
      (1+2*Sph.ε_punc) ⊆ U_nat)
    (hU_cd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞
      ((S1.B.base (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1).F
        (S1.ρ (s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1).1)) U_nat)
    (hU_bij : let t := s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1
      ∀ p ∈ U_nat, Function.Bijective (fderiv ℝ
        (chartAt Euc4 ((S1.B.base t.1).F (S1.ρ t.1) p) ∘ (S1.B.base t.1).F (S1.ρ t.1)) p)) :
    let t := s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1
    ∃ (Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) t.1)
      (a_exit : Euc 2) (δ_out R_out t_src : ℝ) (A : Cdx25B2RegularAnnulus M),
      0 < t_src ∧ t_src < T ∧ R_out < 1+budget t_src ∧
      dist a_exit ((S1.C t.1).u t.2.1+((S1.δ t.1).1 t.2.1+t_src) • z.1) < c*t_src ∧
      Sph'.ε_punc = Sph.ε_punc ∧
      Set.range Sph'.D_sph.disc.framing ⊆ Set.range Sph.D_sph.disc.framing ∧
      A.F '' cdx25B_annulus ⊆ Room ∪ (Qv.Q.cornerChart t.1).chart.imgBall ∧
      A.F '' cdx25B_openAnnulus ⊆ (S1.B.base t.1).F (S1.ρ t.1) ''
        (U_nat ∩ {p | R_out < ‖(euc4ToEuc2Prod p).2‖}) ∧
      A.F '' cdx25B_annulus ⊆ (S1.B.base t.1).F (S1.ρ t.1) ''
        (U_nat ∩ {p | R_out ≤ ‖(euc4ToEuc2Prod p).2‖}) ∧
      Sph'.D_sph.disc.core = Sph.D_sph.disc.core ∧
      discCoreMap4D Sph'.D_sph.disc = discCoreMap4D Sph.D_sph.disc ∧
      0 < δ_out ∧ 1 < R_out ∧ R_out < 1+Sph'.ε_punc ∧
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = Sph'.b_punc.map q) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
          (S1.B.base t.1).F (S1.ρ t.1)
            (euc2ProdToEuc4 (a_exit+δ_out • q.1.2.1,R_out • q.1.1.1))) ∧
      Disjoint (A.F '' cdx25B_annulus) (cdxUltra25_directChildCarrierObs B x) ∧
      Disjoint (A.F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪
          ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
      Disjoint (A.F '' cdx25B_annulus)
        (Sph'.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
      HasControlDiameter r (cdx25B_directIncomingRadius η_fill) (A.F '' cdx25B_annulus) := by
  intro t
  have hSeg := cdx25B_wide_budgeted_base_segment_in_room B hFull probe hClear x j Sph z hT
    budget hBudget hRoom hRoomSub hSmall
  obtain ⟨Sph',hCore,hCoreMap,hε,hRange,A,hA,hBound,hHsnd,hHfix,hNative⟩ :=
    cdx25B_carrier_turn_ready_budgeted_native _ t.1 Sph t.2.1 z T Room budget hSeg
  have hU_small : cdx25B_nativeRetProduct (S1 := S1) t.1 (1+Sph'.ε_punc) ⊆ U_nat := by
    rw [hε]
    exact (Set.image_mono (Set.prod_mono Subset.rfl
      (Metric.closedBall_subset_closedBall (by linarith [Sph.hε_pos])))).trans hU_sub
  have ht : 0 < A.t := hA.2.1
  obtain ⟨a_exit,δ_out,R_out,C,E,hδout,hRout,hRlt,hPos,hC_above,hE_above,hE_closed,hCin,hSeam,hEout,hSep,hCW,hEW,hMeet,hCSphere,hESphere,hObs,hExt⟩ :=
    cdx25B_carrier_radial_exit_pieces_of_model
      cdx25B_exit_turn_model4D A hA hHsnd hHfix hNative (mul_pos hc ht)
  obtain ⟨D,hDin,hDout,hDopen,hDclosed,hDW,hCar,hExact,hSphere,hDSmall⟩ :=
    cdx25B_join_radial_exit_pieces B x Sph' hRoom hSmall hMeet C E hCin hSeam hSep hCW hEW
      hCSphere hESphere hObs hU_nat hU_cd hU_bij
      (hC_above.trans (Set.image_mono (Set.inter_subset_inter hU_small Subset.rfl)))
      (hE_above.trans (Set.image_mono (Set.inter_subset_inter hU_small Subset.rfl)))
      (hE_closed.trans (Set.image_mono (Set.inter_subset_inter hU_small Subset.rfl))) hExt
  obtain ⟨_,ht',htT,_,he,_,hR,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := hA
  exact ⟨Sph',a_exit,δ_out,R_out,A.t,D,ht,htT,by linarith,hPos,hε,hRange,hDW,
    hDopen,hDclosed,hCore,hCoreMap,hδout,hRout,by linarith,hDin,
    fun q => (hDout q).trans (hEout q),hCar,hExact,hSphere,hDSmall⟩

end Pointwise
#print axioms cdx25B_wide_budgeted_native_radial_exit
end Poincare4DModern.Core
