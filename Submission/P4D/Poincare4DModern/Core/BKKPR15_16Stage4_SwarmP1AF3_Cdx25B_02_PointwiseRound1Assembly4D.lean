import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_01_PointwiseBranchResolution4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03C2_Stage1ExtHandoff4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Pointwise assembly: keep the frozen witness and all three data packages,
but consume a single jointly chosen body and its two cap families. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private extra05E_bodyBranch_bA_of_punctured extra05E_bodyBranch_bB_of_punctured extra05E_bodyBranch_bA_of_punctured' extra05E_bodyBranch_bB_of_punctured' extra05E_toPushedBranchDataAux extra05E_toPushedBranchData_eq_aux extra05E_toPushedBranchData_bodyEnv extra05E_toPushedBranchData_openCapsEnv_embedded extra05E_toPushedBranchData_openCapsEnv_punctured extra05E_capCastBoundary_extMap' from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04B_Assembly_4D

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

set_option maxHeartbeats 2000000 in
/-- Pointwise V3 assembly, with no cap factory quantified over unrelated bodies. -/
theorem cdx25B_round1_of_joint_data
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (Body : Extra05ESub25BodyData G)
    (chA : Extra05ESub25ChildAData Body)
    (chB : Extra05ESub25ChildBData Body) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  classical
  have hG_small := cdx25B_generic_small G
  have hBody_diam := cdx25B_body_small Body
  have hCA_diam := cdx25B_childA_small Body chA
  have hCB_diam := cdx25B_childB_small Body chB
  let B_push (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :=
    extra05E_toPushedBranchData Body chA chB x
  let R := cdx25B_branchResolution Body chA chB
  have hLoopLe : ∀ t, stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      SwarmV5.swarmGuidePieceRadius η_fill t := fun t =>
    (extra05E_loopFill_twoRoundEta_le η_fill t).trans <|
      (extra05E_twoRoundEta_le_thousandth_r1Whit η_fill t).trans <|
      (show (1 / 1000 : ℝ) * extra05_r1WhitRadius η_fill t ≤ extra05_r1WhitRadius η_fill t by
        linarith [(extra05_r1WhitRadius η_fill).pos t]).trans <|
      (show extra05_r1WhitRadius η_fill t ≤ extra05_r1CapRadius η_fill t by
        rw [extra05E_r1Whit_eq_twelfth_r1Cap η_fill t]
        linarith [(extra05_r1CapRadius η_fill).pos t]).trans <|
      (extra05E_r1Cap_le_topCapRadius η_fill t).trans <|
      (extra05_topCap_le_branchSub η_fill t).trans
        (SwarmV5.swarmTwoRoundBranchSubRadius_le (SwarmV5.swarmGuidePieceRadius η_fill) t)
  obtain ⟨S2_r1, hGA_body, hGB_body, hGA_open, hGB_open, hChildren⟩ :=
    extra05E_stage2_of_pushedDown_branches_with_children S1 hLoopLe R
  -- Helper: `.localFill` ball clearances (diameter, `exactDualCore`, `crescent`, `b_A ∪ b_B`)
  have hLocBall_diam (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus)
      (hnp : ¬ S1.isParTorus l (j.cast (sep.hG_eq l))) :
      HasControlDiameter r (stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill))
        ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
          (p.2 : Euc 2) ∈ OpenD2})) := by
    cases hk : S1.kind l (j.cast (sep.hG_eq l)) with
    | parallelTorus => exact False.elim (hnp (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
    | localFill _ _ _ _ _ _ _ hsm => exact hsm
  have hLoop_le_body : ∀ t, stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      extra05E_r1BodyRadius η_fill t := fun t =>
    (extra05E_loopFill_twoRoundEta_le η_fill t).trans <|
      (extra05E_twoRoundEta_le_thousandth_chain3_body η_fill t).trans <|
      (show (1 / 1000 : ℝ) * chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega) t ≤
        chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega) t by
        linarith [(chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega)).pos t]).trans
        (chainControlRadius_le_self _ (by omega) t)
  have hLoop_le_r1Cap : ∀ t, stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      extra05_r1CapRadius η_fill t := fun t =>
    (extra05E_loopFill_twoRoundEta_le η_fill t).trans <|
      (extra05E_twoRoundEta_le_thousandth_r1Whit η_fill t).trans <|
      (show (1 / 1000 : ℝ) * extra05_r1WhitRadius η_fill t ≤ extra05_r1WhitRadius η_fill t by
        linarith [(extra05_r1WhitRadius η_fill).pos t]).trans <| by
        rw [extra05E_r1Whit_eq_twelfth_r1Cap η_fill t]
        linarith [(extra05_r1CapRadius η_fill).pos t]
  have hLocBall_clear_Zextra (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus)
      (hnp : ¬ S1.isParTorus l (j.cast (sep.hG_eq l))) :
      Disjoint
        ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
          (p.2 : Euc 2) ∈ OpenD2}))
        (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) := by
    have hkj := hClear.2.2.2.1 l (j.cast (sep.hG_eq l))
    cases hk : S1.kind l (j.cast (sep.hG_eq l)) with
    | parallelTorus => exact False.elim (hnp (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
    | localFill =>
      rw [hk] at hkj
      exact hkj.1.mono (Set.image_mono (Set.image_mono (by exact fun p hp => hp.1.le)))
        (subset_union_left.trans subset_union_left)
  have hLocBall_clear_exact (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus)
      (hnp : ¬ S1.isParTorus l (j.cast (sep.hG_eq l))) (m : Qv.Q.S.κ) :
      Disjoint
        ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
          (p.2 : Euc 2) ∈ OpenD2}))
        (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) :=
    (sep.hM1_clear_localFill_closed m l (j.cast (sep.hG_eq l)) hnp).mono
      (Set.image_mono (Set.image_mono (by exact fun p hp => hp.1.le))) subset_union_right
  have hCapBdy_sub_outCaps (m : Qv.Q.S.κ) :
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
        outCaps.toF3S2.clean.carrierUnion := by
    have hA : Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ⊆
        Set.range (outCaps.toF3S2.clean.capA m).disc.framing := by
      rintro _ ⟨p, rfl⟩; exact ⟨p.1, (outCaps.toF3S2.clean.capA m).disc.agrees_boundary p⟩
    have hB : Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
        Set.range (outCaps.toF3S2.clean.capB m).disc.framing := by
      rintro _ ⟨p, rfl⟩; exact ⟨p.1, (outCaps.toF3S2.clean.capB m).disc.agrees_boundary p⟩
    exact (union_subset_union hA hB).trans
      (Set.subset_iUnion (fun k =>
        Set.range (outCaps.toF3S2.clean.capA k).disc.framing ∪
        Set.range (outCaps.toF3S2.clean.capB k).disc.framing) m)
  -- Helper: top-cap classification linking EVERY `t : Extra05TopCapIdx S2_r1` back to either:
  -- (a) a `.localFill` ball, (b) an `.embedded` branch, or (c) an explicit `(chA.CA x j₀)` / `(chB.CB x j₀)`!
  have hTop_all (t : Extra05TopCapIdx S2_r1) :
      HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range (extra05_topCap S2_r1 t).disc.framing) ∧
      (∀ m, Disjoint ((extra05_topCap S2_r1 t).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
         Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)) ∧
      (∀ m, Disjoint (Set.range (extra05_topCap S2_r1 t).disc.core)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
      (∀ m (u v : ClosedD2), (extra05_topCap S2_r1 t).disc.core u = (sep.M_B1 m).disc.core v →
        ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
      (∀ m (u v : ClosedD2), (extra05_topCap S2_r1 t).disc.core u = (sep.M_B1 m).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D (extra05_topCap S2_r1 t).disc)
          (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
      (∀ m, Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
        (extra05_topCap S2_r1 t).disc.core (sep.M_B1 m).disc.core
        {p : ClosedD2 × ClosedD2 | (extra05_topCap S2_r1 t).disc.core p.1 = (sep.M_B1 m).disc.core p.2}
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D (extra05_topCap S2_r1 t).disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1))) := by
    have hDisj_trivial {b' : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
        (C' : SmoothCap4D b') (m : Qv.Q.S.κ)
        (hD : Disjoint (Set.range C'.disc.core) (Set.range (sep.M_B1 m).disc.core)) :
        (∀ u v : ClosedD2, C'.disc.core u = (sep.M_B1 m).disc.core v →
          ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
        (∀ u v : ClosedD2, C'.disc.core u = (sep.M_B1 m).disc.core v →
          IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
        Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
          C'.disc.core (sep.M_B1 m).disc.core
          {p : ClosedD2 × ClosedD2 | C'.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D C'.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1)) := by
      have hNe : ∀ u v : ClosedD2, C'.disc.core u ≠ (sep.M_B1 m).disc.core v := fun u v hEq =>
        Set.disjoint_left.mp hD ⟨u, rfl⟩ ⟨v, hEq.symm⟩
      exact ⟨fun u v h => (hNe u v h).elim, fun u v h => (hNe u v h).elim,
        ⟨(extra05E_capPairInZ_of_disjoint P.orient (extra05_r1CapRadius η_fill)
          (v0Stage4Obs Qv) ∅ C' (sep.M_B1 m) hD).choose⟩⟩
    have hExact_sub_MB (m : Qv.Q.S.κ) :
        Set.range (sep.M_B1 m).disc.core ⊆ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) :=
      subset_union_right
    have hExact_sub_NS (m : Qv.Q.S.κ) :
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆
          SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m) := by
      rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)]
      exact subset_union_left
    have hPar_oneBranch
        (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
        (G_br : SmoothModelGrope4D (extra05E_sub25_parBdry x) 1)
        (hCh : Extra05EBranchChildrenMatch (B_push x) G_br)
        (hOpen_br : G_br.openCapsCarrier ⊆ (B_push x).openCapsEnv)
        (capIsB : Bool) (i : Fin G_br.stage.toThickened.genus) :
        let C_top : SmoothCap4D (if capIsB then G_br.stage.toThickened.basisB i
                                 else G_br.stage.toThickened.basisA i) :=
          match capIsB with | false => G_br.childA i | true => G_br.childB i
        HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range C_top.disc.framing) ∧
        (∀ m, Disjoint (C_top.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
          (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
           Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)) ∧
        (∀ m, Disjoint (Set.range C_top.disc.core)
          (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
        (∀ m (u v : ClosedD2), C_top.disc.core u = (sep.M_B1 m).disc.core v →
          ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
        (∀ m (u v : ClosedD2), C_top.disc.core u = (sep.M_B1 m).disc.core v →
          IsManifoldTransverseAt 4 (discCoreMap4D C_top.disc)
            (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
        (∀ m, Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
          C_top.disc.core (sep.M_B1 m).disc.core
          {p : ClosedD2 × ClosedD2 | C_top.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D C_top.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1))) := by
      cases hBx : Body.branch x with
      | embedded E =>
        have hOpen_eq : (B_push x).openCapsEnv = E.C.disc.framing '' handleInterior :=
          extra05E_toPushedBranchData_openCapsEnv_embedded Body chA chB x hBx
        have hBP : B_push x = .embedded E.C E.hInj E.hOpen_lower :=
          extra05E_toPushedBranchData_eq_aux Body chA chB x hBx
        rw [hBP] at hCh
        have hCar_sub : G_br.carrier ⊆ Set.range E.C.disc.framing := hCh
        cases capIsB
        · dsimp only
          have hFram_sub : Set.range (G_br.childA i).disc.framing ⊆ Set.range E.C.disc.framing :=
            ((extra05_height1_childFraming_sub G_br).1 i).trans
              ((union_subset subset_union_left (SwarmV5.swarmGuide_height1_openCaps_subset_carrier G_br)).trans hCar_sub)
          have hInner_sub_open :
              (G_br.childA i).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2} ⊆
                E.C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
            have h1 : (G_br.childA i).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2} ⊆
                G_br.openCapsCarrier := by
              rintro _ ⟨u, hu, rfl⟩
              exact Or.inl (mem_iUnion.mpr ⟨i, (u, ⟨0, mem_closedBall_self zero_le_one⟩),
                mem_ball_zero_iff.mpr (hu.trans (by norm_num)), rfl⟩)
            exact h1.trans (hOpen_br.trans (hOpen_eq ▸ Set.image_mono (by exact fun p hp => hp.1)))
          have hCore_sub : Set.range (G_br.childA i).disc.core ⊆ Set.range E.C.disc.framing :=
            (G_br.childA i).disc.range_core_subset.trans hFram_sub
          refine ⟨extra05E_sub25_childA_small η_fill (hG_small x) (hFram_sub.trans E.hSub_G),
            fun m => E.hOpen_obs.mono hInner_sub_open
              ((Set.subset_iUnion (fun k =>
                Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
                Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map) m).trans
                (subset_union_right.trans subset_union_left)),
            fun m => (E.hRange_clear_exact m).mono hCore_sub (hExact_sub_NS m),
            fun m => (hDisj_trivial _ m ((E.hRange_clear_exact m).mono hCore_sub (hExact_sub_MB m))).1,
            fun m => (hDisj_trivial _ m ((E.hRange_clear_exact m).mono hCore_sub (hExact_sub_MB m))).2.1,
            fun m => (hDisj_trivial _ m ((E.hRange_clear_exact m).mono hCore_sub (hExact_sub_MB m))).2.2⟩
        · dsimp only
          have hFram_sub : Set.range (G_br.childB i).disc.framing ⊆ Set.range E.C.disc.framing :=
            ((extra05_height1_childFraming_sub G_br).2 i).trans
              ((union_subset subset_union_left (SwarmV5.swarmGuide_height1_openCaps_subset_carrier G_br)).trans hCar_sub)
          have hInner_sub_open :
              (G_br.childB i).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2} ⊆
                E.C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
            have h1 : (G_br.childB i).disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2} ⊆
                G_br.openCapsCarrier := by
              rintro _ ⟨u, hu, rfl⟩
              exact Or.inr (mem_iUnion.mpr ⟨i, (u, ⟨0, mem_closedBall_self zero_le_one⟩),
                mem_ball_zero_iff.mpr (hu.trans (by norm_num)), rfl⟩)
            exact h1.trans (hOpen_br.trans (hOpen_eq ▸ Set.image_mono (by exact fun p hp => hp.1)))
          have hCore_sub : Set.range (G_br.childB i).disc.core ⊆ Set.range E.C.disc.framing :=
            (G_br.childB i).disc.range_core_subset.trans hFram_sub
          refine ⟨extra05E_sub25_childA_small η_fill (hG_small x) (hFram_sub.trans E.hSub_G),
            fun m => E.hOpen_obs.mono hInner_sub_open
              ((Set.subset_iUnion (fun k =>
                Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
                Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map) m).trans
                (subset_union_right.trans subset_union_left)),
            fun m => (E.hRange_clear_exact m).mono hCore_sub (hExact_sub_NS m),
            fun m => (hDisj_trivial _ m ((E.hRange_clear_exact m).mono hCore_sub (hExact_sub_MB m))).1,
            fun m => (hDisj_trivial _ m ((E.hRange_clear_exact m).mono hCore_sub (hExact_sub_MB m))).2.1,
            fun m => (hDisj_trivial _ m ((E.hRange_clear_exact m).mono hCore_sub (hExact_sub_MB m))).2.2⟩
      | punctured Q =>
        have hGen : (Body.branch x).genus = Q.g := by simp [hBx, Extra05ESub25BodyBranch.genus]
        have hBP : B_push x = extra05E_toPushedBranchDataAux Body chA chB x (.punctured Q) hBx :=
          extra05E_toPushedBranchData_eq_aux Body chA chB x hBx
        rw [hBP] at hCh
        dsimp only [extra05E_toPushedBranchDataAux, Extra05EBranchChildrenMatch] at hCh
        rcases hCh with ⟨hG_br, hCA_eq, hCB_eq⟩
        let j₀ : Fin (Body.branch x).genus := (i.cast hG_br).cast hGen.symm
        cases capIsB
        · dsimp only
          obtain ⟨h1, h2⟩ := hCA_eq i
          rw [SwarmV5.swarmGuideCapCastBoundary_framing] at h1
          rw [extra05E_capCastBoundary_extMap'] at h2
          have hCore : (G_br.childA i).disc.core = (chA.CA x j₀).disc.core := by
            ext u; change (G_br.childA i).disc.framing (u, _) = (chA.CA x j₀).disc.framing (u, _)
            exact congrFun (congrArg DFunLike.coe h1) _
          have hCoreMap : discCoreMap4D (G_br.childA i).disc = discCoreMap4D (chA.CA x j₀).disc := by
            funext z; unfold discCoreMap4D; rw [h2]
          refine ⟨by rw [h1]; exact hCA_diam x j₀,
            fun m => by rw [hCore]; exact chA.hInner_clear_capBdy x j₀ m,
            fun m => by rw [hCore]; exact chA.hClear_neckSlab x j₀ m,
            fun m u v hEq => by rw [hCore] at hEq; exact chA.hHit_inner x j₀ m u v hEq,
            fun m u v hEq => by
              rw [hCore] at hEq; rw [hCoreMap]; exact chA.hHit_transv x j₀ m u v hEq,
            fun m => ⟨extra05E_filledPairing_of_eq_framing_extMap P.orient
              (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
              (chA.CA x j₀) (G_br.childA i) (sep.M_B1 m)
              h1 h2 (Classical.choice (chA.hPair x j₀ m))⟩⟩
        · dsimp only
          obtain ⟨h1, h2⟩ := hCB_eq i
          rw [SwarmV5.swarmGuideCapCastBoundary_framing] at h1
          rw [extra05E_capCastBoundary_extMap'] at h2
          have hCore : (G_br.childB i).disc.core = (chB.CB x j₀).disc.core := by
            ext u; change (G_br.childB i).disc.framing (u, _) = (chB.CB x j₀).disc.framing (u, _)
            exact congrFun (congrArg DFunLike.coe h1) _
          have hCoreMap : discCoreMap4D (G_br.childB i).disc = discCoreMap4D (chB.CB x j₀).disc := by
            funext z; unfold discCoreMap4D; rw [h2]
          refine ⟨by rw [h1]; exact hCB_diam x j₀,
            fun m => by rw [hCore]; exact chB.hInner_clear_capBdy x j₀ m,
            fun m => by rw [hCore]; exact chB.hClear_neckSlab x j₀ m,
            fun m u v hEq => by rw [hCore] at hEq; exact chB.hHit_inner x j₀ m u v hEq,
            fun m u v hEq => by
              rw [hCore] at hEq; rw [hCoreMap]; exact chB.hHit_transv x j₀ m u v hEq,
            fun m => ⟨extra05E_filledPairing_of_eq_framing_extMap P.orient
              (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
              (chB.CB x j₀) (G_br.childB i) (sep.M_B1 m)
              h1 h2 (Classical.choice (chB.hPair x j₀ m))⟩⟩
    rcases t with ⟨l, j, branchIsB, capIsB, i⟩
    by_cases hpar : S1.isParTorus l (j.cast (sep.hG_eq l))
    · -- `.parallelTorus` branch
      cases branchIsB
      · have hOpen_br : (S2_r1.GA l j).openCapsCarrier ⊆ (B_push ⟨l, ⟨.inl j, hpar⟩⟩).openCapsEnv := by
          have h := hGA_open l j; unfold SwarmV5.SwarmOblig2BBranchResolution.totalOpenCapsEnv at h
          dsimp only [R, cdx25B_branchResolution] at h; split_ifs at h with hp; exact h; exact (hp hpar).elim
        have hRes := hPar_oneBranch ⟨l, ⟨.inl j, hpar⟩⟩ (S2_r1.GA l j) (hChildren l j hpar).1 hOpen_br capIsB i
        cases capIsB <;> exact hRes
      · have hOpen_br : (S2_r1.GB l j).openCapsCarrier ⊆ (B_push ⟨l, ⟨.inr j, hpar⟩⟩).openCapsEnv := by
          have h := hGB_open l j; unfold SwarmV5.SwarmOblig2BBranchResolution.totalOpenCapsEnv at h
          dsimp only [R, cdx25B_branchResolution] at h; split_ifs at h with hp; exact h; exact (hp hpar).elim
        have hRes := hPar_oneBranch ⟨l, ⟨.inr j, hpar⟩⟩ (S2_r1.GB l j) (hChildren l j hpar).2 hOpen_br capIsB i
        cases capIsB <;> exact hRes
    · -- `.localFill` branch — 100% discharged unconditionally!
      let LB : Set M := (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
        (p.2 : Euc 2) ∈ OpenD2})
      have hFram_sub : Set.range (extra05_topCap S2_r1 ⟨l, j, branchIsB, capIsB, i⟩).disc.framing ⊆ LB := by
        have hBA : (S2_r1.GA l j).bodyCarrier ⊆ LB := by
          have h := hGA_body l j; unfold SwarmV5.SwarmOblig2BBranchResolution.totalBodyEnv at h
          simpa [R, cdx25B_branchResolution, hpar, LB] using h
        have hBB : (S2_r1.GB l j).bodyCarrier ⊆ LB := by
          have h := hGB_body l j; unfold SwarmV5.SwarmOblig2BBranchResolution.totalBodyEnv at h
          simpa [R, cdx25B_branchResolution, hpar, LB] using h
        have hOA : (S2_r1.GA l j).openCapsCarrier ⊆ LB := by
          have h := hGA_open l j; unfold SwarmV5.SwarmOblig2BBranchResolution.totalOpenCapsEnv at h
          simpa [R, cdx25B_branchResolution, hpar, LB] using h
        have hOB : (S2_r1.GB l j).openCapsCarrier ⊆ LB := by
          have h := hGB_open l j; unfold SwarmV5.SwarmOblig2BBranchResolution.totalOpenCapsEnv at h
          simpa [R, cdx25B_branchResolution, hpar, LB] using h
        cases branchIsB <;> cases capIsB
        · exact ((extra05_height1_childFraming_sub (S2_r1.GA l j)).1 i).trans (union_subset hBA hOA)
        · exact ((extra05_height1_childFraming_sub (S2_r1.GA l j)).2 i).trans (union_subset hBA hOA)
        · exact ((extra05_height1_childFraming_sub (S2_r1.GB l j)).1 i).trans (union_subset hBB hOB)
        · exact ((extra05_height1_childFraming_sub (S2_r1.GB l j)).2 i).trans (union_subset hBB hOB)
      have hCore_sub : Set.range (extra05_topCap S2_r1 ⟨l, j, branchIsB, capIsB, i⟩).disc.core ⊆ LB :=
        ((extra05_topCap S2_r1 _).disc.range_core_subset).trans hFram_sub
      refine ⟨(hasControlDiameter_mono_radius hLoop_le_r1Cap (hLocBall_diam l j hpar)).mono hFram_sub,
        fun m => (hLocBall_clear_Zextra l j hpar).mono
          ((Set.image_subset_range _ _).trans hCore_sub)
          ((hCapBdy_sub_outCaps m).trans (subset_union_left.trans subset_union_left)),
        fun m => (hLocBall_clear_exact l j hpar m).mono hCore_sub (hExact_sub_NS m),
        fun m => (hDisj_trivial _ m ((hLocBall_clear_exact l j hpar m).mono hCore_sub (hExact_sub_MB m))).1,
        fun m => (hDisj_trivial _ m ((hLocBall_clear_exact l j hpar m).mono hCore_sub (hExact_sub_MB m))).2.1,
        fun m => (hDisj_trivial _ m ((hLocBall_clear_exact l j hpar m).mono hCore_sub (hExact_sub_MB m))).2.2⟩
  -- **Step 4 (Unconditional — `05E_02`)**: single closed `Z_fill_r2` via `extra05E_closed_Zfill_of_pairings`
  have hTop_lf : LocallyFinite fun t : Extra05TopCapIdx S2_r1 =>
      Set.range (extra05_topCap S2_r1 t).disc.core := by
    let a₀ : attachingRegion := extra05E_baseAttPt
    let brCar (t : Extra05TopCapIdx S2_r1) : Set M :=
      match t with
      | ⟨l, j, false, _, _⟩ => (S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GA l j).openCapsCarrier
      | ⟨l, j, true, _, _⟩ => (S2_r1.GB l j).bodyCarrier ∪ (S2_r1.GB l j).openCapsCarrier
    have hBr_lf : LocallyFinite brCar := by
      refine extra05E_lf_of_finite_fiber_and_control (η := SwarmV5.swarmGuidePieceRadius η_fill) P.continuous_r P.proper_r
        (fun t : Extra05TopCapIdx S2_r1 => t.1) (fun l => ?_)
        (extra05E_stage1_thickening_lf S1) (fun t => ?_) (fun t => ?_)
      · let Fib := Σ (j : Fin (S1.T l).stage.toThickened.genus) (branchIsB : Bool) (_capIsB : Bool),
          Fin (if branchIsB then (S2_r1.GB l j).stage.toThickened.genus
               else (S2_r1.GA l j).stage.toThickened.genus)
        let f : Fib → Extra05TopCapIdx S2_r1 := fun q => ⟨l, q⟩
        have : Finite Fib := inferInstance
        refine (Set.finite_range f).subset ?_
        rintro ⟨l', q⟩ hl'
        change l' = l at hl'; subst hl'; exact ⟨q, rfl⟩
      · rcases t with ⟨l, j, false | true, capIsB, i⟩
        · exact ⟨((S1.T l).stage.toThickened.basisA j).map a₀,
            Or.inl (((S2_r1.GA l j).stage.toThickened.bdry_subset.trans
              (subset_union_left.trans subset_union_left)) ⟨a₀, rfl⟩),
            (S1.T l).stage.toThickened.basisA_subset j ⟨a₀, rfl⟩⟩
        · exact ⟨((S1.T l).stage.toThickened.basisB j).map a₀,
            Or.inl (((S2_r1.GB l j).stage.toThickened.bdry_subset.trans
              (subset_union_left.trans subset_union_left)) ⟨a₀, rfl⟩),
            (S1.T l).stage.toThickened.basisB_subset j ⟨a₀, rfl⟩⟩
      · rcases t with ⟨l, j, false | true, capIsB, i⟩
        · exact S2_r1.branchSmall l (.inl j)
        · exact S2_r1.branchSmall l (.inr j)
    refine hBr_lf.subset fun t => ?_
    rcases t with ⟨l, j, false | true, false | true, i⟩
    · exact ((S2_r1.GA l j).childA i).disc.range_core_subset.trans
        ((extra05_height1_childFraming_sub (S2_r1.GA l j)).1 i)
    · exact ((S2_r1.GA l j).childB i).disc.range_core_subset.trans
        ((extra05_height1_childFraming_sub (S2_r1.GA l j)).2 i)
    · exact ((S2_r1.GB l j).childA i).disc.range_core_subset.trans
        ((extra05_height1_childFraming_sub (S2_r1.GB l j)).1 i)
    · exact ((S2_r1.GB l j).childB i).disc.range_core_subset.trans
        ((extra05_height1_childFraming_sub (S2_r1.GB l j)).2 i)
  have hMB_core_lf : LocallyFinite fun m : Qv.Q.S.κ => Set.range (sep.M_B1 m).disc.core :=
    (extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset
  obtain ⟨Z_fill_r2, hZfill_cl, hZfill_disj, hTop_pair⟩ :=
    extra05E_closed_Zfill_of_pairings (extra05_topCap S2_r1) sep.M_B1 P.orient
      P.continuous_r P.proper_r (extra05_r1CapRadius η_fill)
      hTop_lf hMB_core_lf (fun t m => (hTop_all t).2.2.2.2.2 m)
  -- **Step 5 (Unconditional — `05E_01` + `05E_04B0` + `V0_03B`)**: package literal `V0Round1WitnessV3`!
  have hWhit_le_r1Cap : ∀ t, extra05_r1WhitRadius η_fill t ≤ extra05_r1CapRadius η_fill t := fun t => by
    rw [extra05E_r1Whit_eq_twelfth_r1Cap η_fill t]
    linarith [(extra05_r1CapRadius η_fill).pos t]
  have hRetBase_outCaps : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) outCaps.toF3S2.clean.carrierUnion :=
    fun l => (hClear.2.2.2.2.1 l).mono_right (subset_union_left.trans subset_union_left)
  have hRetBase_probe : ∀ l, Disjoint (S1.B.swarmRetainedBase S1.ρ l) probe.Z_probe :=
    fun l => (hClear.2.2.2.2.1 l).mono_right (subset_union_right.trans subset_union_left)
  -- Helper: body-level properties (`exactDualCore`, `crescent`, `hBody_small`, V3 `openBody_clear_bB`)
  have hBody_props (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) :
      (∀ k, Disjoint (S2_r1.GA l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k)) ∧
            Disjoint (S2_r1.GB l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))) ∧
      (∀ m, Disjoint ((S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GB l j).bodyCarrier)
        ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent)) ∧
      (HasControlDiameter r (extra05E_r1BodyRadius η_fill) (S2_r1.GA l j).bodyCarrier ∧
       HasControlDiameter r (extra05E_r1BodyRadius η_fill) (S2_r1.GB l j).bodyCarrier) ∧
      (∀ m, Disjoint ((S2_r1.GA l j).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisA j).map)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)) ∧
      (∀ m, Disjoint ((S2_r1.GB l j).bodyCarrier \ Set.range ((S1.T l).stage.toThickened.basisB j).map)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)) := by
    by_cases hpar : S1.isParTorus l (j.cast (sep.hG_eq l))
    · let xA : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨l, ⟨.inl j, hpar⟩⟩
      let xB : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := ⟨l, ⟨.inr j, hpar⟩⟩
      have hSubA : (S2_r1.GA l j).bodyCarrier ⊆ (Body.branch xA).bodyEnv := by
        have h := hGA_body l j; unfold SwarmV5.SwarmOblig2BBranchResolution.totalBodyEnv at h
        dsimp only [R, cdx25B_branchResolution] at h; split_ifs at h with hp
        · exact h.trans (le_of_eq (extra05E_toPushedBranchData_bodyEnv Body chA chB xA))
        · exact (hp hpar).elim
      have hSubB : (S2_r1.GB l j).bodyCarrier ⊆ (Body.branch xB).bodyEnv := by
        have h := hGB_body l j; unfold SwarmV5.SwarmOblig2BBranchResolution.totalBodyEnv at h
        dsimp only [R, cdx25B_branchResolution] at h; split_ifs at h with hp
        · exact h.trans (le_of_eq (extra05E_toPushedBranchData_bodyEnv Body chA chB xB))
        · exact (hp hpar).elim
      have hExact (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (k : Qv.Q.S.κ) :
          Disjoint (Body.branch x).bodyEnv (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k)) := by
        cases hBx : Body.branch x with
        | embedded E => simpa [Extra05ESub25BodyBranch.bodyEnv] using E.hRange_clear_exact k
        | punctured Q => simpa [Extra05ESub25BodyBranch.bodyEnv] using Q.hBody_clear_exact k
      have hCresc (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ) :
          Disjoint (Body.branch x).bodyEnv
            ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent) := by
        cases hBx : Body.branch x with
        | embedded E => simpa [Extra05ESub25BodyBranch.bodyEnv] using E.hRange_clear_crescent m
        | punctured Q => simpa [Extra05ESub25BodyBranch.bodyEnv] using Q.hBody_clear_crescent m
      have hOpen_bB (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ) :
          Disjoint ((Body.branch x).bodyEnv \ Set.range (extra05E_sub25_parBdry x).map)
            (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) := by
        cases hBx : Body.branch x with
        | embedded E =>
          have hSub : (Extra05ESub25BodyBranch.embedded E).bodyEnv \ Set.range (extra05E_sub25_parBdry x).map ⊆
              E.C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
            rintro y ⟨⟨p, rfl⟩, hyNotBdy⟩
            refine ⟨p, ?_, rfl⟩
            by_contra hp
            have h1 : ‖(p.1 : Euc 2)‖ = 1 :=
              le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
                (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
            exact hyNotBdy ⟨⟨p, mem_sphere_zero_iff_norm.mpr h1⟩, (E.C.disc.agrees_boundary _).symm⟩
          have hbB_sub : Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ⊆
              v0Stage4Obs Qv :=
            subset_union_right.trans <|
              (Set.subset_iUnion (fun k =>
                Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
                Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map) m).trans
                (subset_union_right.trans subset_union_left)
          exact E.hOpen_obs.mono hSub hbB_sub
        | punctured Q =>
          have hSub : (Extra05ESub25BodyBranch.punctured Q).bodyEnv \ Set.range (extra05E_sub25_parBdry x).map ⊆
              Q.C.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
                ∀ j' : Fin Q.g, Q.δ j' ≤ ‖(p.1 : Euc 2) - Q.u j'‖} ∪
              ⋃ j' : Fin Q.g, Q.torusMap j' '' modelPuncturedTorus4D := by
            rintro y ⟨hyEnv, hyNotBdy⟩
            rcases hyEnv with ⟨p, hp, rfl⟩ | hTor
            · refine Or.inl ⟨p, ⟨?_, hp⟩, rfl⟩
              by_contra hnot
              have h1 : ‖(p.1 : Euc 2)‖ = 1 :=
                le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
                  (le_of_not_gt fun h => hnot (mem_ball_zero_iff.mpr h))
              exact hyNotBdy ⟨⟨p, mem_sphere_zero_iff_norm.mpr h1⟩, (Q.C.disc.agrees_boundary _).symm⟩
            · exact Or.inr hTor
          exact (Q.hOpenBody_clear_bB m).mono_left hSub
      refine ⟨fun k => ⟨(hExact xA k).mono_left hSubA, (hExact xB k).mono_left hSubB⟩,
        fun m => Disjoint.union_left ((hCresc xA m).mono_left hSubA) ((hCresc xB m).mono_left hSubB),
        ⟨(hBody_diam xA).mono hSubA, (hBody_diam xB).mono hSubB⟩,
        fun m => (hOpen_bB xA m).mono_left (sdiff_subset_sdiff_left hSubA),
        fun m => (hOpen_bB xB m).mono_left (sdiff_subset_sdiff_left hSubB)⟩
    · -- `.localFill` branch — 100% discharged unconditionally!
      let LB : Set M := (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
        (p.2 : Euc 2) ∈ OpenD2})
      have hSubA : (S2_r1.GA l j).bodyCarrier ⊆ LB := by
        have h := hGA_body l j; unfold SwarmV5.SwarmOblig2BBranchResolution.totalBodyEnv at h
        simpa [R, cdx25B_branchResolution, hpar, LB] using h
      have hSubB : (S2_r1.GB l j).bodyCarrier ⊆ LB := by
        have h := hGB_body l j; unfold SwarmV5.SwarmOblig2BBranchResolution.totalBodyEnv at h
        simpa [R, cdx25B_branchResolution, hpar, LB] using h
      have hLB_diam : HasControlDiameter r (extra05E_r1BodyRadius η_fill) LB :=
        hasControlDiameter_mono_radius hLoop_le_body (hLocBall_diam l j hpar)
      refine ⟨fun k => ⟨(hLocBall_clear_exact l j hpar k).mono_left hSubA,
          (hLocBall_clear_exact l j hpar k).mono_left hSubB⟩,
        fun m => (hLocBall_clear_Zextra l j hpar).mono (union_subset hSubA hSubB)
          ((Set.subset_iUnion (fun k => (Qv.Q.cornerChart k).chart.scaledEmbed '' v0ModelArchedCrescent) m).trans
            subset_union_right),
        ⟨hLB_diam.mono hSubA, hLB_diam.mono hSubB⟩,
        fun m => (hLocBall_clear_Zextra l j hpar).mono (sdiff_subset.trans hSubA)
          ((subset_union_right.trans (hCapBdy_sub_outCaps m)).trans (subset_union_left.trans subset_union_left)),
        fun m => (hLocBall_clear_Zextra l j hpar).mono (sdiff_subset.trans hSubB)
          ((subset_union_right.trans (hCapBdy_sub_outCaps m)).trans (subset_union_left.trans subset_union_left))⟩
  refine ⟨S2_r1, ⟨{
    toV2 := {
      M_B := sep.M_B1
      validMB := extra05E_validCapBV2_mono hWhit_le_r1Cap sep.validMB1
      hTor_clear_exact := fun k l j => (sep.hM1_clear_stage1Tor k l j).mono_right subset_union_right
      hRetBase_clear_MB := fun k l => (sep.hM1_clear_retBase k l).mono_right subset_union_right
      hRetBase_clear_foreignNeckSlab := fun m l hml =>
        extra05E_retBase_clear_foreignNeckSlab_of_probe probe hRetBase_probe m l hml
      hRetBase_clear_capBdy := fun m l =>
        extra05E_retBase_clear_capBdy_of_outCaps outCaps.toF3S2 hRetBase_outCaps m l
      hS2Body_clear_exact := fun k l j => (hBody_props l j).1 k
      hS2Body_clear_crescent := fun m l j => (hBody_props l j).2.1 m
      hMB_inner_clear_crescent := sep.hMB1_inner_clear_crescent
      hMB_inner_clear_capBdy := sep.hMB1_inner_clear_capBdy
      hTop_inner_clear_capBdy := fun t m => (hTop_all t).2.1 m
      hMB_finDP := sep.hMB1_finDP
      hMB_dp_inner := sep.hMB1_dp_inner
      hMB_finCross := sep.hMB1_finCross
      hMB_cross_inner := sep.hMB1_cross_inner
      hBody_small := fun l j => (hBody_props l j).2.2.1
      hTop_small := fun t => (hTop_all t).1
      hTop_clear_neckSlab := fun k t => (hTop_all t).2.2.1 k
      hTop_hit_inner := fun k t => (hTop_all t).2.2.2.1 k
      hTop_hit_transv := fun k t => (hTop_all t).2.2.2.2.1 k
      Z_fill_r2 := Z_fill_r2
      hZfill_closed := hZfill_cl
      hZfill_disj := hZfill_disj
      hTop_pair := fun k t => hTop_pair t k }
    hGA_openBody_clear_bB := fun l j m => (hBody_props l j).2.2.2.1 m
    hGB_openBody_clear_bB := fun l j m => (hBody_props l j).2.2.2.2 m }⟩⟩


#print axioms cdx25B_round1_of_joint_data
end Poincare4DModern.Core
