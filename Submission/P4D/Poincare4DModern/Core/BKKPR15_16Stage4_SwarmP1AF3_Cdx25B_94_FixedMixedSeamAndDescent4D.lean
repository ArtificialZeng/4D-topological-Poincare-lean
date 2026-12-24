import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_93_ActualBudgetedSeamReady4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_92_SphereClearDescentEntry4D
import Submission.P4D.Poincare4DModern.Core.GPTLead29MixedHitPuncture4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! On the fixed selected body, the physical mixed hit pins the original
puncture, the actual paired sphere, the budgeted base exit, and the
sphere-clear descent-entry annulus with its literal bB frame.
The middle seam-to-descent tube is not yet supplied. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}

theorem cdx25B_fixed_mixed_budgeted_ready_and_descent
    (D : CdxUltra25SelectedWideBodyData Sel)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hCase : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    {x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (hx : x.2.1.isRight = true) (hy : y.2.1.isRight = false)
    {u v : ClosedD2} (hit : (G.C x).disc.core u = (G.C y).disc.core v)
    {C τ_m : ℝ} (hC : 0 < C) (hτ : 0 < τ_m) :
    ∃ (i : Fin (D.Body.branch x).genus) (hu : u ∈ Sel.P x),
      cdx25p1_selectedPunc D x i = ⟨x,u,hu⟩ ∧
      Sel.partner x ⟨u,hu⟩ = (y,v) ∧ v ∉ Sel.P y ∧
      0 < (D.B.branch x).g ∧
      ∃ Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep (⋃ y, (D.B.branch y).bodyEnv)
        (s2bParBranchTorusIdx (Sel.partner x ((D.B.branch x).puncEquiv (D.f x i))).1).1,
        ∃ A : Cdx25B2RegularAnnulus M, Cdx25BActualBudgetedSeamReady D.B x (D.f x i) C Sph A ∧
        ∃ (d σ : ℝ) (E : Cdx25B2RegularAnnulus M),
          let p := cdx25p1_selectedPunc D x i
          0 < d ∧ d ≤ 1/16 ∧ 0 < σ ∧ σ ≤ 1 ∧
          (∀ q : attachingRegion, E.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
            ((D.Body.branch x).bB i).map q) ∧
          (∀ q : attachingRegion, E.F (handleToEuc4 q.1) =
            cdxUltra25_widePlanTEnd D.W.old p (D.GN.glued p).sgnV1
              (torusThickMap (rotAngle2D ((1/8:ℝ)*(σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
                q.1.1.1 ((1+d) • rotAngle2D ((1/8:ℝ)*(σ • (q.1.2 : Euc 2)) 1) torusAntiE0))) ∧
          (∀ q : attachingRegion, E.F (handleToEuc4 q.1) ∈ cdxUltra25_selectedDescentReserve D.W p τ_m) ∧
          Disjoint (E.F '' cdx25B_openAnnulus) (⋃ w, (D.Body.branch w).bodyEnv) ∧
          Disjoint (E.F '' cdx25B_openAnnulus) (cdxUltra25_directChildCarrierObs D.B x) ∧
          Disjoint (E.F '' cdx25B_annulus)
            (stage3WhitneyObstacle P Qv.Q.S.F' ∪ ⋃ m, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∧
          Disjoint (E.F '' cdx25B_annulus) (Set.range Sph.D_sph.disc.framing) ∧
          HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (E.F '' cdx25B_annulus) := by
  obtain ⟨i,hu,hi,hpartner,hoff,_⟩ := gpt29_mixed_hit_on_fixed_body D hCase hx hy hit
  let j := D.f x i
  obtain ⟨Sph,A,hRdy⟩ := cdx25B_actual_budgeted_seam_ready D.B hFull probe hClear x j hC
  obtain ⟨d,σ,E,hd,hd',hσ,hσ',hOut,hIn,hReserve,hOpen,hExact,hSphere,hSmall⟩ :=
    cdx25B_actual_sphereClearExit_into_descentReserve D.B x j hτ Sph
  have hEnv : (⋃ w, (D.Body.branch w).bodyEnv) = ⋃ w, (D.B.branch w).bodyEnv :=
    congrArg (fun C => ⋃ w, C w) (funext D.hEnv)
  have hBody : (⋃ w, (D.B.branch w).bodyEnv) ⊆ cdxUltra25_directChildCarrierObs D.B x :=
    subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))
  refine ⟨i,hu,hi,hpartner,hoff,Nat.zero_lt_of_lt j.2,Sph,A,hRdy,d,σ,E,hd,hd',hσ,hσ',
    fun q => (hOut q).trans (congrArg (fun b => b.map q) (D.hSelected x i).2.1).symm,
    hIn,hReserve,?_,hOpen,hExact,hSphere,hSmall⟩
  rw [hEnv]
  exact hOpen.mono_right hBody

#print axioms cdx25B_fixed_mixed_budgeted_ready_and_descent
end Poincare4DModern.Core
