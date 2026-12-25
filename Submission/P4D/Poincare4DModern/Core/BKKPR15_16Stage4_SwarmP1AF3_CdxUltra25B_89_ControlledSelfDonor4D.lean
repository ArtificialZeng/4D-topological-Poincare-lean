import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_88_ControlledSelfStage1_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_75_DonorPoleExactTransfer4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! A self-puncture is moved into the precise retained pole of its
designated transverse donor, by a continuation fixing the retained
part of the same disc (not merely the other branches). The marked
crossing is deleted and the retained cross-partition intersection
equation survives. The excision and donor attachment are separate
geometric operations. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private safeStage safeStage_sub safeStage_bdy safeStage_core interior_to_retained from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_75_DonorPoleExactTransfer4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
local notation "Kobs" => stage3WhitneyObstacle P Qv.Q.S.F'

/-- A selected self-hit reaches any prescribed nonprivate point of the
retained Whitney base, including the actual pole of a reserved donor.
The native body-radius room and the retained part of the moving disc stay controlled, with
the original selected self-crossing deleted. Every other parallel core
intersection and main-cap exact clearance is preserved, and all open
core parameters outside the perturbation patch still clear Stage 1. -/
theorem cdxUltra25B_controlled_localized_self_hit_to_retained_point
    (Sel : Extra05EPunctureSelection G)
    (x : I) (u : Sel.P x) (hself : x = (Sel.partner x u).1)
    (cut : ℝ) (hcut : 0 < cut) (z : ClosedD2)
    (hr : ∀ i, (S1.δ x.1).1 i ≤ ‖z.1 - (S1.C x.1).u i‖)
    (hoff : (Qv.Q.S.whitney x.1).core z ≠ Qv.Q.q x.1) :
    let e := (Qv.Q.S.whitney x.1).core z
    ∃ (W' : CInfFramedDisc (s2bParBdry x)) (a : ℝ) (N : Set M),
      IsOpen N ∧ HasControlDiameter r (extra05E_r1BodyRadius η_fill) N ∧
      (S1.T x.1).stage.toThickened.thickening ⊆ N ∧ Set.range W'.framing ⊆ N ∧
      (∀ k : Qv.Q.S.κ, k ≠ x.1 → Disjoint
        (W'.core '' {w : ClosedD2 | (w : Euc2) ∈ OpenD2})
        (S1.T k).stage.toThickened.thickening) ∧
      0 < a ∧ a ≤ cut ∧ ball u.1.1 a ⊆ OpenD2 ∧
      W'.core u.1 = e ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (W'.extMap (handleToEuc4 p)) ∘ W'.extMap) (handleToEuc4 p))) ∧
      (∀ p : attachingRegion, W'.framing p.1 = (G.C x).disc.framing p.1) ∧
      (∀ w : ClosedD2, a ≤ ‖w.1-u.1.1‖ → W'.core w = (G.C x).disc.core w) ∧
      W'.core '' {w : ClosedD2 | ‖w.1-u.1.1‖ ≤ a} ∩
        W'.core '' {w : ClosedD2 | a ≤ ‖w.1-u.1.1‖} =
        ((G.C x).disc.core '' {w : ClosedD2 | ‖w.1-u.1.1‖ ≤ a} ∩
          (G.C x).disc.core '' {w : ClosedD2 | a ≤ ‖w.1-u.1.1‖}) \
          {(G.C x).disc.core u.1} ∧
      (∀ y : I, y ≠ x → Set.range W'.core ∩ Set.range (G.C y).disc.core =
        Set.range (G.C x).disc.core ∩ Set.range (G.C y).disc.core) ∧
      (∀ m, Disjoint (Set.range W'.core)
        (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
      ∀ k, Disjoint (W'.core '' {w : ClosedD2 | (w : Euc2) ∈ OpenD2 ∧
        a ≤ ‖w.1-u.1.1‖}) (S1.T k).stage.toThickened.thickening := by
  classical
  intro e
  obtain ⟨W,ue,a,N,hNo,hNsmall,hNStage,hNFram,hForeign,ha,haCut,hBall,hue,hDest,hMark,hBij,hBdy,hOut,hSelf,hOther,hMain⟩ :=
    cdxUltra25B_transfer_actual_self_hit_controlled_into_stage1 Sel x u hself cut hcut
  let D := G.C x
  let Aparam : Set ClosedD2 := {w | ‖w.1-u.1.1‖ ≤ a}
  let Tparam : Set ClosedD2 := {w | a ≤ ‖w.1-u.1.1‖}
  let Ret := D.disc.core '' Tparam
  let aPt := D.zeroSheetPush ue
  let Main := ⋃ m, Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)
  let Other := ⋃ y : {y : I // y ≠ x}, Set.range (G.C y.1).disc.core
  let ForS1 := ⋃ k : {k : Qv.Q.S.κ // k ≠ x.1}, (S1.T k.1).stage.toThickened.thickening
  let Ffix := ((Kobs ∪ Set.range (s2bParBdry x).map) ∪ (Main ∪ Other)) ∪ (ForS1 ∪ Ret)
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  let _ : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage
      (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
  have hRetCl : IsClosed Ret :=
    ((isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).isCompact.image
      D.disc.core.continuous).isClosed
  have hOtherCl : IsClosed Other :=
    ((G.lf.subset fun y => (G.C y).disc.range_core_subset).comp_injective
      Subtype.val_injective).isClosed_iUnion fun y =>
        (isCompact_range (G.C y.1).disc.core.continuous).isClosed
  have hForCl : IsClosed ForS1 :=
    ((extra05E_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion
      fun k => (S1.T k.1).stage.toThickened.isCompact_thickening.isClosed
  have hFcl : IsClosed Ffix :=
    ((Qv.Q.S.isClosed_obstacleW.union
      (isCompact_range (s2bParBdry x).isEmbedding.continuous).isClosed).union
      ((s2b_isClosed_iUnion_MA1_exactDualCore sep).union hOtherCl)).union (hForCl.union hRetCl)
  have hStageMain (k : Qv.Q.S.κ) :
      Disjoint ((S1.T x.1).stage.toThickened.thickening)
        (Set.range (sep.M_A1 k).disc.core ∪ Set.range (sep.M_B1 k).disc.core) := by
    rw [S1.stage1_thickening_eq]
    exact (sep.hM1_clear_retBase k x.1).union_left
      (disjoint_iUnion_left.mpr fun j => (sep.hM1_clear_stage1Tor k x.1 j).mono_right
        (fun _ h => h.imp_right Or.inr))
  have hPath := interior_to_retained (sep := sep) x hDest z hr hoff
  have hPathF : JoinedIn (Ffixᶜ ∩ N) aPt e := hPath.mono fun m hm => by
    have hSt := safeStage_sub (S1 := S1) x.1 hm.1
    refine ⟨?_,hNStage hSt⟩
    rintro (((hK|hB)|(hM|hO))|(hFor|hR))
    · exact disjoint_left.mp (S1.T x.1).stage.toThickened.disjoint_K hSt hK
    · exact disjoint_left.mp (safeStage_bdy (sep := sep) x.1 x) hm.1 hB
    · obtain ⟨k,hA|hExact⟩ := mem_iUnion.mp hM
      · exact disjoint_left.mp (hStageMain k) hSt (Or.inl hA)
      · rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k (sep.M_B1 k)
          (sep.validMB1.hCollar k)] at hExact
        rcases hExact with hN|⟨v,_,he⟩
        · exact hm.2 (mem_iUnion.mpr ⟨k,hN⟩)
        · exact disjoint_left.mp (hStageMain k) hSt (Or.inr ⟨v,he⟩)
    · obtain ⟨y,hy⟩ := mem_iUnion.mp hO
      exact disjoint_left.mp (safeStage_core (G := G) x.1 y.1) hm.1 hy
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hFor
      exact disjoint_left.mp (S1.stage1_pw k.2.symm) hSt hk
    · exact disjoint_left.mp (safeStage_core (G := G) x.1 x) hm.1
        (image_subset_range _ _ hR)
  have hRetStage (W'' : CInfFramedDisc (s2bParBdry x))
      (h' : ∀ w : ClosedD2, a ≤ ‖w.1-u.1.1‖ → W''.core w = D.disc.core w) :
      ∀ k, Disjoint (W''.core '' {w : ClosedD2 | (w : Euc2) ∈ OpenD2 ∧
        a ≤ ‖w.1-u.1.1‖}) (S1.T k).stage.toThickened.thickening := by
    intro k
    rw [Set.disjoint_left]
    rintro _ ⟨w,⟨hwO,hwA⟩,rfl⟩ hm
    rw [h' w hwA] at hm
    exact G.open_disj x w hwO (Or.inl (Or.inl (mem_iUnion.mpr ⟨k,hm⟩)))
  by_cases hae : aPt = e
  · exact ⟨W,a,N,hNo,hNsmall,hNStage,hNFram,hForeign,ha,haCut,hBall,hMark.trans hae,
      hBij,hBdy,hOut,hSelf,hOther,hMain,hRetStage W hOut⟩
  obtain ⟨γ,hγ⟩ := hPathF
  obtain ⟨φ,V,_,hVsub,hφout,hMove⟩ :=
    exists_guidingArcPushDiffeo (U := Ffixᶜ ∩ N) (Z := ∅) (K := Ffix)
      (hFcl.isOpen_compl.inter hNo) isClosed_empty isSmooth2DTrace_empty
      (disjoint_compl_left.mono_left (sdiff_subset.trans inter_subset_left)) hae (notMem_empty _) (notMem_empty _) γ hγ
  have hφfix (m : M) (hm : m ∈ Ffix) : φ m = m :=
    hφout m (fun hV => (hVsub hV).1.1 hm)
  have hφN : MapsTo φ N N := by
    intro m hm
    by_contra hnot
    have hfix := hφout (φ m) (fun hV => hnot (hVsub hV).1.2)
    exact hnot ((φ.injective hfix).symm ▸ hm)
  have hφbdy (p : attachingRegion) : φ ((s2bParBdry x).map p) = (s2bParBdry x).map p :=
    hφfix _ (Or.inl (Or.inl (Or.inr ⟨p,rfl⟩)))
  have hφK (m : M) (hm : m ∈ Kobs) : φ m = m :=
    hφfix m (Or.inl (Or.inl (Or.inl hm)))
  let W' := swarmW09B_postcompose_disc W φ hφbdy hφK
  have hCore (w : ClosedD2) : W'.core w = φ (W.core w) := rfl
  have hCoreRange : Set.range W'.core = φ '' Set.range W.core := by
    rw [← range_comp]
    rfl
  have hImg (s : Set ClosedD2) : W'.core '' s = φ '' (W.core '' s) := by
    rw [← image_comp]
    rfl
  have hOut' (w : ClosedD2) (hw : a ≤ ‖w.1-u.1.1‖) : W'.core w = D.disc.core w := by
    rw [hCore,hOut w hw,hφfix _ (Or.inr (Or.inr ⟨w,hw,rfl⟩))]
  have hSelf' : W'.core '' Aparam ∩ W'.core '' Tparam =
        (D.disc.core '' Aparam ∩ D.disc.core '' Tparam) \ {D.disc.core u.1} := by
    rw [hImg,hImg,← image_inter φ.injective]
    have hEq : W.core '' Aparam ∩ W.core '' Tparam =
        (D.disc.core '' Aparam ∩ D.disc.core '' Tparam) \ {D.disc.core u.1} := hSelf
    rw [hEq]
    ext m; constructor
    · rintro ⟨q,hq,rfl⟩
      rwa [hφfix q (Or.inr (Or.inr hq.1.2))]
    · intro hm
      exact ⟨m,hm,hφfix m (Or.inr (Or.inr hm.1.2))⟩
  have hFram : Set.range W'.framing ⊆ N := by
    rintro _ ⟨p,rfl⟩
    exact hφN (hNFram ⟨p,rfl⟩)
  have hForeign' (k : Qv.Q.S.κ) (hk : k ≠ x.1) :
      Disjoint (W'.core '' {w : ClosedD2 | (w : Euc2) ∈ OpenD2})
        (S1.T k).stage.toThickened.thickening := by
    rw [Set.disjoint_left]
    rintro m ⟨w,hw,he⟩ hm
    have hfix : φ m = m := hφfix m (Or.inr (Or.inl (mem_iUnion.mpr ⟨⟨k,hk⟩,hm⟩)))
    rw [hCore] at he
    exact disjoint_left.mp (hForeign k hk) ⟨w,hw,φ.injective (he.trans hfix.symm)⟩ hm
  refine ⟨W',a,N,hNo,hNsmall,hNStage,hFram,hForeign',ha,haCut,hBall,?_,
    swarmW09B_postcompose_disc_bij_fderiv W φ hφbdy hφK hBij,
    fun p => (W'.agrees_boundary p).trans (D.disc.agrees_boundary p).symm,
    hOut',hSelf',?_,?_,hRetStage W' hOut'⟩
  · rw [hCore,hMark]
    exact hMove
  · intro y hy
    have hfix (m : M) (hm : m ∈ Set.range (G.C y).disc.core) : φ m = m :=
      hφfix m (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨y,hy⟩,hm⟩))))
    rw [hCoreRange,← hOther y hy]
    ext m; constructor
    · rintro ⟨⟨q,hq,he⟩,hm⟩
      exact ⟨(φ.injective (he.trans (hfix m hm).symm)) ▸ hq,hm⟩
    · rintro ⟨hm,hy'⟩
      exact ⟨⟨m,hm,hfix m hy'⟩,hy'⟩
  · intro m
    rw [hCoreRange,Set.disjoint_left]
    rintro q ⟨q',hq',he⟩ hq
    have hfix : φ q = q :=
      hφfix q (Or.inl (Or.inr (Or.inl (mem_iUnion.mpr ⟨m,hq⟩))))
    exact disjoint_left.mp (hMain m) ((φ.injective (he.trans hfix.symm)) ▸ hq') hq

#print axioms cdxUltra25B_controlled_localized_self_hit_to_retained_point
end Poincare4DModern.Core
