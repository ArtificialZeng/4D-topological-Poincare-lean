import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_40_CarrierOnlyStage2Assembler4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_02_PointwiseRound1Assembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03C2_Stage1ExtHandoff4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Direct frozen V3 assembly from carrier-only Stage-2 branch geometry.
The selected child certificate includes precisely the final top-cap
properties, not clearance of closed local-fill puncture balls. -/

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


def cdxUltra25_carrierPush
    (R : CdxUltra25CarrierBranchResolution S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    SwarmV5.SwarmOblig2BPushedCapBranchData (extra05E_sub25_parBdry x)
      (S1.T x.1).stage.toThickened.thickening := by
  rcases x with ⟨k,⟨j | j,h⟩⟩
  · exact R.branchA k j h
  · exact R.branchB k j h

def CdxUltra25TopCapGood
    {b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (C : SmoothCap4D b) : Prop :=
  HasControlDiameter r (extra05_r1CapRadius η_fill) (Set.range C.disc.framing) ∧
  (∀ m, Disjoint (C.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1/2})
    (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
     Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)) ∧
  (∀ m, Disjoint (Set.range C.disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) ∧
  (∀ m (u v : ClosedD2), C.disc.core u = (sep.M_B1 m).disc.core v →
    ‖(u : Euc 2)‖ < 1/2 ∧ ‖(v : Euc 2)‖ < 1/2) ∧
  (∀ m (u v : ClosedD2), C.disc.core u = (sep.M_B1 m).disc.core v →
    IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
  (∀ m, Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
    C.disc.core (sep.M_B1 m).disc.core
    {p : ClosedD2 × ClosedD2 | C.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
    (fun p => manifoldTransverseSign4D P.orient (discCoreMap4D C.disc)
      (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1)))

set_option maxHeartbeats 4000000 in
/-- Pointwise frozen V3 assembly using only actual local-fill carrier avoidance. -/
theorem cdxUltra25_round1_of_carrier_resolution
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (R : CdxUltra25CarrierBranchResolution S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (hBody_diam : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) (cdxUltra25_carrierPush (sep := sep) R x).bodyEnv)
    (hExact : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ),
      Disjoint (cdxUltra25_carrierPush (sep := sep) R x).bodyEnv (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
    (hCresc : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ),
      Disjoint (cdxUltra25_carrierPush (sep := sep) R x).bodyEnv ((Qv.Q.cornerChart m).chart.scaledEmbed '' v0ModelArchedCrescent))
    (hOpen_bB : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (m : Qv.Q.S.κ),
      Disjoint ((cdxUltra25_carrierPush (sep := sep) R x).bodyEnv \ Set.range (extra05E_sub25_parBdry x).map)
        (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map))
    (hParTop : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (G_br : SmoothModelGrope4D (extra05E_sub25_parBdry x) 1),
      Extra05EBranchChildrenMatch (cdxUltra25_carrierPush (sep := sep) R x) G_br →
      G_br.openCapsCarrier ⊆ (cdxUltra25_carrierPush (sep := sep) R x).openCapsEnv →
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G_br.childA i)) ∧
      (∀ i, CdxUltra25TopCapGood (sep := sep) (G_br.childB i))) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  classical
  let B_push := cdxUltra25_carrierPush (sep := sep) R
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
    cdxUltra25_stage2_of_carrier_branches_with_children S1 hLoopLe R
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
      cases capIsB
      · exact (hParTop x G_br hCh hOpen_br).1 i
      · exact (hParTop x G_br hCh hOpen_br).2 i
    rcases t with ⟨l, j, branchIsB, capIsB, i⟩
    by_cases hpar : S1.isParTorus l (j.cast (sep.hG_eq l))
    · -- `.parallelTorus` branch
      cases branchIsB
      · have hOpen_br : (S2_r1.GA l j).openCapsCarrier ⊆ (B_push ⟨l, ⟨.inl j, hpar⟩⟩).openCapsEnv := by
          have h := hGA_open l j; unfold CdxUltra25CarrierBranchResolution.totalOpenCapsEnv at h
          dsimp only at h; split_ifs at h with hp; exact h; exact (hp hpar).elim
        have hRes := hPar_oneBranch ⟨l, ⟨.inl j, hpar⟩⟩ (S2_r1.GA l j) (hChildren l j hpar).1 hOpen_br capIsB i
        cases capIsB <;> exact hRes
      · have hOpen_br : (S2_r1.GB l j).openCapsCarrier ⊆ (B_push ⟨l, ⟨.inr j, hpar⟩⟩).openCapsEnv := by
          have h := hGB_open l j; unfold CdxUltra25CarrierBranchResolution.totalOpenCapsEnv at h
          dsimp only at h; split_ifs at h with hp; exact h; exact (hp hpar).elim
        have hRes := hPar_oneBranch ⟨l, ⟨.inr j, hpar⟩⟩ (S2_r1.GB l j) (hChildren l j hpar).2 hOpen_br capIsB i
        cases capIsB <;> exact hRes
    · -- `.localFill` branch — 100% discharged unconditionally!
      let LB : Set M := (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (sep.hG_eq l))‖ < (S1.δ l).1 (j.cast (sep.hG_eq l)) ∧
        (p.2 : Euc 2) ∈ OpenD2})
      have hFram_sub : Set.range (extra05_topCap S2_r1 ⟨l, j, branchIsB, capIsB, i⟩).disc.framing ⊆ LB := by
        have hBA : (S2_r1.GA l j).bodyCarrier ⊆ LB := by
          have h := hGA_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
          simpa [hpar, LB] using h
        have hBB : (S2_r1.GB l j).bodyCarrier ⊆ LB := by
          have h := hGB_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
          simpa [hpar, LB] using h
        have hOA : (S2_r1.GA l j).openCapsCarrier ⊆ LB := by
          have h := hGA_open l j; unfold CdxUltra25CarrierBranchResolution.totalOpenCapsEnv at h
          simpa [hpar, LB] using h
        have hOB : (S2_r1.GB l j).openCapsCarrier ⊆ LB := by
          have h := hGB_open l j; unfold CdxUltra25CarrierBranchResolution.totalOpenCapsEnv at h
          simpa [hpar, LB] using h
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
      have hSubA : (S2_r1.GA l j).bodyCarrier ⊆ (B_push xA).bodyEnv := by
        have h := hGA_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
        dsimp only at h; split_ifs at h with hp
        · exact h
        · exact (hp hpar).elim
      have hSubB : (S2_r1.GB l j).bodyCarrier ⊆ (B_push xB).bodyEnv := by
        have h := hGB_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
        dsimp only at h; split_ifs at h with hp
        · exact h
        · exact (hp hpar).elim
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
        have h := hGA_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
        simpa [hpar, LB] using h
      have hSubB : (S2_r1.GB l j).bodyCarrier ⊆ LB := by
        have h := hGB_body l j; unfold CdxUltra25CarrierBranchResolution.totalBodyEnv at h
        simpa [hpar, LB] using h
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



#print axioms cdxUltra25_round1_of_carrier_resolution
end Poincare4DModern.Core
