import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_66_JoinBaseExitPieces4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBAnn_01B_ExitTurnModel4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Instantiate both regular turns on the actual partner puncture of
the selected wide body, and smooth their shared horizontal frame.
The output is the exact native vertical base exit, before the separate
torus-side seam transition and shell corridor. -/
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



theorem cdx25B_wide_vertical_base_exit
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
    (z : BoundaryS1) {T : ℝ} (hT : 0 < T) :
    let t := s2bParBranchTorusIdx (Sel.partner x ((B.branch x).puncEquiv j)).1
    ∃ (Sph' : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (B.branch y).bodyEnv) t.1)
      (a_exit : Euc 2) (δ_out R_out : ℝ) (A : Cdx25B2RegularAnnulus M),
      Sph'.D_sph.disc.core = Sph.D_sph.disc.core ∧
      discCoreMap4D Sph'.D_sph.disc = discCoreMap4D Sph.D_sph.disc ∧
      0 < δ_out ∧ 1 < R_out ∧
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
  obtain ⟨Room,hRoom,hRoomSub,hSmall,Sph',hCore,hCoreMap,A,hA⟩ :=
    cdx25B_wide_turn_ready B hFull probe hClear x j Sph z hT
  obtain ⟨a_exit,δ_out,R_out,C,E,hδout,hRout,hRlt,hCin,hSeam,hEout,hSep,hCW,hEW,hMeet,hCSphere,hESphere,hObs,hExt⟩ :=
    cdx25B_carrier_vertical_exit_pieces_of_model
      (by
        intro Ψ_adj y d_exit R_base R_out δ_w ρ_max hd hδ hRo hGap hρ hdet
        obtain ⟨p_turn,δ_out,c_out,U3,G,hpt,hpty,hδout,hδout_le,hc,hU3,hsub3,hcd3,hbij3,hinj3,hpos3,hb1,hb2,hRange⟩ :=
          childBAnn_model_exitTurn3D Ψ_adj y hd hδ hRo hGap hρ true hdet
        let π (p : Euc4) : Euc 3 := WithLp.toLp 2
          ![‖(euc4ToEuc2Prod p).1‖,(euc4ToEuc2Prod p).2 0,(euc4ToEuc2Prod p).2 1]
        let Ξ (p : Euc4) : Euc4 :=
          euc2ProdToEuc4 (WithLp.toLp 2 ![(G (π p)) 0,(G (π p)) 1],
            ((G (π p)) 2 / ‖(euc4ToEuc2Prod p).1‖) • (euc4ToEuc2Prod p).1)
        let U := {p : Euc4 | (euc4ToEuc2Prod p).1 ≠ 0} ∩ π ⁻¹' U3
        obtain ⟨hU,hSub,hcd,hbij,hinj⟩ :=
          childBAnn_baseLift4D_regular zero_lt_one (by norm_num : (1:ℝ) ≤ 3/2)
            hU3 hsub3 hcd3 hbij3 hinj3 hpos3
        have hEval (s : ℝ) (hs : 0 < s) (q : attachingRegion) :
            Ξ (euc2ProdToEuc4 (s • q.1.1.1,q.1.2.1)) =
              let v := G (WithLp.toLp 2 ![s,q.1.2.1 0,q.1.2.1 1])
              euc2ProdToEuc4 (WithLp.toLp 2 ![v 0,v 1],v 2 • q.1.1.1) := by
          have hns : ‖s • q.1.1.1‖ = s := by
            rw [norm_smul,Real.norm_of_nonneg hs.le,mem_sphere_zero_iff_norm.mp q.2,mul_one]
          have hp : π (euc2ProdToEuc4 (s • q.1.1.1,q.1.2.1)) =
              WithLp.toLp 2 ![s,q.1.2.1 0,q.1.2.1 1] := by
            ext i; fin_cases i <;> simp [π,euc4ToEuc2Prod_euc2ProdToEuc4,hns]
          dsimp only [Ξ]
          rw [hp,euc4ToEuc2Prod_euc2ProdToEuc4,hns,smul_smul,div_mul_cancel₀ _ hs.ne']
        refine ⟨p_turn,δ_out,U,Ξ,hpt,hpty,hδout,hδout_le,hU,hSub,hcd,hbij,hinj,?_,?_,?_⟩
        · intro q
          have hh := hEval 1 zero_lt_one q
          simp only [one_smul] at hh
          change Ξ (euc2ProdToEuc4 (q.1.1.1,q.1.2.1)) = _
          rw [hh,hb1 q.1.2]
          congr 1
          apply Prod.ext
          · ext i; fin_cases i <;> rfl
          · rfl
        · intro q
          rw [hEval (3/2) (by norm_num) q,hb2 q.1.2]
          congr 1
        · intro p hp
          have hπ : (π p) 1 ^ 2 + (π p) 2 ^ 2 ≤ 1 := by
            have hs := EuclideanSpace.norm_sq_eq (euc4ToEuc2Prod p).2
            rw [Fin.sum_univ_two] at hs
            simp only [Real.norm_eq_abs,sq_abs] at hs
            change (euc4ToEuc2Prod p).2 0 ^ 2+(euc4ToEuc2Prod p).2 1 ^ 2 ≤ 1
            nlinarith only [hs,hp.2.2,norm_nonneg (euc4ToEuc2Prod p).2]
          have hc := hRange (π p) hp.1 hp.2.1 hπ
          have hp0 : 0 < ‖(euc4ToEuc2Prod p).1‖ := by linarith [hp.1]
          have hn : ‖(euc4ToEuc2Prod (Ξ p)).2‖ = (G (π p)) 2 := by
            have hpU : p ∈ U := hSub hp
            dsimp only [Ξ]
            rw [euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,Real.norm_of_nonneg
              (div_nonneg (hpos3 _ hpU.2).le hp0.le),div_mul_cancel₀ _ hp0.ne']
          rw [hn]
          simpa [Ξ,π,euc4ToEuc2Prod_euc2ProdToEuc4] using hc)
      A hA
  obtain ⟨D,hDin,hDout,hDW,hCar,hExact,hSphere,hDSmall⟩ :=
    cdx25B_join_base_exit_pieces B x Sph' hRoom hSmall hMeet C E hCin hSeam hSep hCW hEW
      hCSphere hESphere hObs hExt
  exact ⟨Sph',a_exit,δ_out,R_out,D,hCore,hCoreMap,hδout,hRout,hDin,
    fun q => (hDout q).trans (hEout q),hCar,hExact,hSphere,hDSmall⟩

end Pointwise
#print axioms cdx25B_wide_vertical_base_exit
end Poincare4DModern.Core
