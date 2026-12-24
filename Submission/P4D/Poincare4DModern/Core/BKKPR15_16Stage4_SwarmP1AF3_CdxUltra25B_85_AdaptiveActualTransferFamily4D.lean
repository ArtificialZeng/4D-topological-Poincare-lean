import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_81_AdaptiveDonorRims4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_82_SelfHitRetainedPole4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2A_GenericCapsAndVoronoi4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual cap and puncture selection on one fixed separator whose
Stage-1 handoff reserves the angular shell. Every selected crossing has
its own donor and legal framed receiving annulus, with an individual
transfer to that very donor pole. Distinct-sheet and self-hit moves
retain their respective exact deletion formulae. No global compatible
surgery on all branches is asserted. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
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
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)

local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq

/-- Choose an actual generic family and puncture selection using the
frozen obstacles of the given separator. On this same selection, reserve
arbitrarily small disjoint donor bands, retain each complete punctured
donor and its regular half-normal receiving annulus, and perform the
appropriate exact selected-hit point transfer to its assigned donor.
The transfer preserves main exact cores for either intersection class. -/
theorem cdxUltra25B_adaptive_actual_selected_hit_transfers
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    (cutoff : Qv.Q.S.κ → ℝ) (hcut : ∀ k, 0 < cutoff k) :
    ∃ (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
      (Sel : Extra05EPunctureSelection G)
      (α ρ : S2BPuncIdx Sel → ℝ)
      (ha : ∀ p, |α p| ≤ 1/16) (hw : ∀ p, 0 < ρ p) (hw' : ∀ p, ρ p ≤ 1/32)
      (T : ∀ p, SwarmV5.SwarmLiftedParallelTorus Qv (cdxAstra25_partnerBase Sel p)
        false (α p) (ρ p) (ha p) (hw p) (hw' p)),
      let F := fun p => (T p).torusMap ∘ torusNormalScale (1/2)
      let D := fun p => F p '' modelPuncturedTorus4D
      (∀ p, 0 < α p ∧ α p ≤ cutoff (cdxAstra25_partnerBase Sel p) ∧ α p ≤ 1/200 ∧ ρ p ≤ α p/8) ∧
      Pairwise (Disjoint on fun p => (T p).torusMap '' swarmFullThickTorus4D) ∧
      LocallyFinite (fun p => (T p).torusMap '' swarmFullThickTorus4D) ∧
      (∀ p k, Disjoint ((T p).torusMap '' modelPuncturedTorus4D)
          (S1.T k).stage.toThickened.thickening) ∧
      (∀ p k, Disjoint ((T p).torusMap '' swarmFullThickTorus4D)
        (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))) ∧
      (∀ p, Disjoint (D p) (v0AllCapBdy Qv) ∧
        HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill)) (D p) ∧
        ∃ U : Set Euc4, IsOpen U ∧ modelPuncturedTorus4D ⊆ U ∧
          ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (F p) U ∧
          (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F p z) ∘ F p) z)) ∧
          InjOn (F p) modelPuncturedTorus4D) ∧
      ∀ p, let H := F p ∘ torusChordMap
        let y := (Sel.partner p.1 p.2).1
        let e := (T p).torusMap (torusChordMap 0)
        ∃ (c : ℝ) (A : Cdx25B2RegularAnnulus M) (z : ClosedD2),
          0 < c ∧ c < 1/4 ∧
          (∀ q : attachingRegion, A.F (handleToEuc4 q.1) =
            H (euc2ProdToEuc4 (c • q.1.1.1,q.1.2.1))) ∧
          (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
            H (euc2ProdToEuc4 ((1/4:ℝ) • q.1.1.1,q.1.2.1))) ∧
          A.F '' cdx25B_annulus ∩ D p = H '' cdxUltra25_literalDonorRimDom ∧
          Disjoint (A.F '' cdx25B_openAnnulus) (D p) ∧
          (∀ k, Disjoint (D p ∪ A.F '' cdx25B_annulus) (S1.T k).stage.toThickened.thickening) ∧
          Disjoint (D p ∪ A.F '' cdx25B_annulus) (v0AllCapBdy Qv) ∧
          HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill))
            (D p ∪ A.F '' cdx25B_annulus) ∧
          (∀ q, q ≠ p → Disjoint (D p ∪ A.F '' cdx25B_annulus)
            ((T q).torusMap '' swarmFullThickTorus4D)) ∧
          (∀ k, Disjoint (D p ∪ A.F '' cdx25B_annulus)
            (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))) ∧
          ‖z.1‖ < Qv.Q.bandStart y.1 ∧
          (Qv.Q.S.whitney y.1).core z = e ∧
          (∀ j, (S1.δ y.1).1 j < ‖z.1 - (S1.C y.1).u j‖) ∧
          e ∈ S1.B.swarmRetainedBase S1.ρ y.1 ∧
          IsManifoldTransverseAt 4
            (fun q : Euc2 => (T p).torusMap (torusChordMap (euc2ProdToEuc4 (q,0))))
            (discCoreMap4D (Qv.Q.S.whitney y.1)) 0 z.1 ∧
          ((p.1 ≠ y ∧ ∃ C' : SmoothCap4D (s2bParBdry p.1),
            C'.disc.core p.2.1 = e ∧
            (∀ q : attachingRegion, C'.disc.framing q.1 = (G.C p.1).disc.framing q.1) ∧
            Set.range C'.disc.core ∩ Set.range (G.C y).disc.core =
              (Set.range (G.C p.1).disc.core ∩ Set.range (G.C y).disc.core) \
                {(G.C p.1).disc.core p.2.1} ∧
            (∀ w : I, w ≠ p.1 → w ≠ y →
              Set.range C'.disc.core ∩ Set.range (G.C w).disc.core =
                Set.range (G.C p.1).disc.core ∩ Set.range (G.C w).disc.core) ∧
            ∀ k, Disjoint (Set.range C'.disc.core)
              (Set.range (sep.M_A1 k).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))) ∨
          (p.1 = y ∧ ∃ (W : CInfFramedDisc (s2bParBdry p.1)) (a : ℝ),
            0 < a ∧ ball p.2.1.1 a ⊆ OpenD2 ∧
            W.core p.2.1 = e ∧
            (∀ q : StandardHandle, Function.Bijective
              (fderiv ℝ (chartAt Euc4 (W.extMap (handleToEuc4 q)) ∘ W.extMap) (handleToEuc4 q))) ∧
            (∀ q : attachingRegion, W.framing q.1 = (G.C p.1).disc.framing q.1) ∧
            (∀ w : ClosedD2, a ≤ ‖w.1-p.2.1.1‖ → W.core w = (G.C p.1).disc.core w) ∧
            W.core '' {w : ClosedD2 | ‖w.1-p.2.1.1‖ ≤ a} ∩
              W.core '' {w : ClosedD2 | a ≤ ‖w.1-p.2.1.1‖} =
              ((G.C p.1).disc.core '' {w : ClosedD2 | ‖w.1-p.2.1.1‖ ≤ a} ∩
                (G.C p.1).disc.core '' {w : ClosedD2 | a ≤ ‖w.1-p.2.1.1‖}) \
                {(G.C p.1).disc.core p.2.1} ∧
            (∀ w : I, w ≠ p.1 → Set.range W.core ∩ Set.range (G.C w).disc.core =
              Set.range (G.C p.1).disc.core ∩ Set.range (G.C w).disc.core) ∧
            (∀ k, Disjoint (Set.range W.core)
              (Set.range (sep.M_A1 k).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))) ∧
            ∀ k, Disjoint (W.core '' {w : ClosedD2 | (w : Euc2) ∈ OpenD2 ∧
              a ≤ ‖w.1-p.2.1.1‖}) (S1.T k).stage.toThickened.thickening)) := by
  obtain ⟨G,⟨Sel⟩⟩ := s2b_step1_generic_and_selection Qv hLift hFull oc S1 sep
  obtain ⟨α,ρ,ha,hw,hw',T,hnum,hpw,hlf,hStage,hDual,hReg,hHit,hAnn⟩ :=
    cdxUltra25B_adaptive_donor_copies_actual Sel hFull hClear cutoff hcut
  refine ⟨G,Sel,α,ρ,ha,hw,hw',T,hnum,hpw,hlf,hStage,hDual,hReg,?_⟩
  intro p H y e
  obtain ⟨z,hBand,hz,hr,hRet,hTr⟩ := hHit p
  obtain ⟨c,A,hc,hc',hIn,hOut,hRim,hOpen,hSt,hWall,hSmall,hOther,hAnnDual⟩ := hAnn p
  refine ⟨c,A,z,hc,hc',hIn,hOut,hRim,hOpen,hSt,hWall,hSmall,hOther,hAnnDual,
    hBand,hz,hr,hRet,hTr,?_⟩
  have hmem : torusChordMap 0 ∈ swarmFullThickTorus4D := by
    rw [← (show euc2ProdToEuc4 ((0:Euc2),0) = 0 from euc2ProdToEuc4CLM.map_zero)]
    exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (by simp) (by simp)
  have hoff : (Qv.Q.S.whitney y.1).core z ≠ Qv.Q.q y.1 := by
    intro he
    apply disjoint_left.mp (hDual p y.1) ⟨_,hmem,rfl⟩
    rw [← hz,he]
    exact extra05_neckSlab_sub_exactDualCore Qv y.1 (sep.M_B1 y.1) (sep.validMB1.hCollar y.1)
      (cdxAstra25_private_point_mem_exact Qv y.1)
  by_cases hy : p.1 = y
  · refine Or.inr ⟨hy,?_⟩
    have hr' : ∀ i, (S1.δ p.1.1).1 i ≤ ‖z.1 - (S1.C p.1.1).u i‖ := by
      rw [hy]
      exact fun i => (hr i).le
    have hoff' : (Qv.Q.S.whitney p.1.1).core z ≠ Qv.Q.q p.1.1 := by
      rw [hy]
      exact hoff
    have hh := cdxUltra25B_transfer_actual_self_hit_to_retained_point Sel p.1 p.2 hy z hr' hoff'
    have he : (Qv.Q.S.whitney p.1.1).core z = e := by
      rw [hy]
      exact hz
    change ∃ (W : CInfFramedDisc (s2bParBdry p.1)) (a : ℝ),
      0 < a ∧ ball p.2.1.1 a ⊆ OpenD2 ∧ W.core p.2.1 = (Qv.Q.S.whitney p.1.1).core z ∧ _ at hh
    rw [he] at hh
    exact hh
  · refine Or.inl ⟨hy,?_⟩
    have hh := cdxUltra25B_transfer_actual_distinct_hit_to_retained_point Sel p.1 p.2 hy z
      (fun i => (hr i).le) hoff
    change ∃ C' : SmoothCap4D (s2bParBdry p.1),
      C'.disc.core p.2.1 = (Qv.Q.S.whitney y.1).core z ∧ _ at hh
    rw [hz] at hh
    exact hh

#print axioms cdxUltra25B_adaptive_actual_selected_hit_transfers
end Poincare4DModern.Core
