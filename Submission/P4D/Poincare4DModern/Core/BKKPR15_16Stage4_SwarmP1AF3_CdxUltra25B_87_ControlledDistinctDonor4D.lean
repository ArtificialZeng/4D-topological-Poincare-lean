import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_86_ControlledLocalizedDistinct4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! Keep the full source patch localization and the native body-radius
budget during continuation of the real hit to a prescribed donor pole.
The exact donor rim outside Stage 1 still needs a tube. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private safeStage safeStage_sub safeStage_bdy safeStage_core interior_to_retained from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_75_DonorPoleExactTransfer4D

section Actual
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

/-- Transport one real distinct-sheet puncture to its prescribed retained
donor pole. The whole framed cap has the frozen body control radius
and the open core avoids every nonreceiving Stage-1 body. The
retained source core outside an arbitrarily small chosen patch is
pointwise fixed. The marked pole is inside the receiving body:
excision and exterior tubing are still required. -/
theorem cdxUltra25B_controlled_localized_distinct_hit_to_retained_point
    (Sel : Extra05EPunctureSelection G) (x : I) (u : Sel.P x)
    (hxy : x ≠ (Sel.partner x u).1)
    (d : ℝ) (hd : 0 < d) (z : ClosedD2)
    (hr : ∀ i, (S1.δ (Sel.partner x u).1.1).1 i ≤
      ‖z.1 - (S1.C (Sel.partner x u).1.1).u i‖)
    (hoff : (Qv.Q.S.whitney (Sel.partner x u).1.1).core z ≠ Qv.Q.q (Sel.partner x u).1.1) :
    let y := (Sel.partner x u).1
    let e := (Qv.Q.S.whitney y.1).core z
    ∃ C' : SmoothCap4D (s2bParBdry x),
      HasControlDiameter r (extra05E_r1BodyRadius η_fill) (Set.range C'.disc.framing) ∧
      C'.disc.core u.1 = e ∧
      (∀ w : ClosedD2, d ≤ ‖w.1-u.1.1‖ → C'.disc.core w = (G.C x).disc.core w) ∧
      (∀ k : Qv.Q.S.κ, k ≠ y.1 →
        Disjoint (C'.disc.core '' {w : ClosedD2 | (w : Euc2) ∈ OpenD2})
          (S1.T k).stage.toThickened.thickening) ∧
      (∀ k, Disjoint (C'.disc.core '' {w : ClosedD2 | (w : Euc2) ∈ OpenD2 ∧
        d ≤ ‖w.1-u.1.1‖}) (S1.T k).stage.toThickened.thickening) ∧
      (∀ p : attachingRegion, C'.disc.framing p.1 = (G.C x).disc.framing p.1) ∧
      Set.range C'.disc.core ∩ Set.range (G.C y).disc.core =
        (Set.range (G.C x).disc.core ∩ Set.range (G.C y).disc.core) \
          {(G.C x).disc.core u.1} ∧
      (∀ w : I, w ≠ x → w ≠ y →
        Set.range C'.disc.core ∩ Set.range (G.C w).disc.core =
          Set.range (G.C x).disc.core ∩ Set.range (G.C w).disc.core) ∧
      ∀ k, Disjoint (Set.range C'.disc.core)
        (Set.range (sep.M_A1 k).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k)) := by
  intro y e
  obtain ⟨C',Φ,u_exit,N,hNopen,hNsmall,hNStage,hNFram,hForeign,hu_exit,hStage,hNot,_,hMarked,
    _,hOutside,hBdy,hTarget,hOther,hMain⟩ :=
    cdxUltra25B_transfer_actual_distinct_hit_controlled_localized Sel x u hxy d hd
  have hOut (w : ClosedD2) (hw : d ≤ ‖w.1-u.1.1‖) :
      C'.disc.core w = (G.C x).disc.core w := (hOutside w hw).2
  have hRetStage (C'' : SmoothCap4D (s2bParBdry x))
      (hEq : ∀ w : ClosedD2, d ≤ ‖w.1-u.1.1‖ → C''.disc.core w = (G.C x).disc.core w) :
      ∀ k, Disjoint (C''.disc.core '' {w : ClosedD2 | (w : Euc2) ∈ OpenD2 ∧
        d ≤ ‖w.1-u.1.1‖}) (S1.T k).stage.toThickened.thickening := by
    intro k
    rw [Set.disjoint_left]
    rintro _ ⟨w,⟨hwO,hwD⟩,rfl⟩ hm
    rw [hEq w hwD] at hm
    exact G.open_disj x w hwO (Or.inl (Or.inl (mem_iUnion.mpr ⟨k,hm⟩)))
  let a := (G.C y).zeroSheetPush u_exit
  have hPath := interior_to_retained (sep := sep) y hStage z hr hoff
  let Main := ⋃ k, Set.range (sep.M_A1 k).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k)
  let Other := ⋃ w : {w : I // w ≠ x}, Set.range (G.C w.1).disc.core
  let Ret := (G.C x).disc.core '' {w : ClosedD2 | d ≤ ‖w.1-u.1.1‖}
  let ForS1 := ⋃ k : {k : Qv.Q.S.κ // k ≠ y.1}, (S1.T k.1).stage.toThickened.thickening
  let Ffix := ((Kobs ∪ Set.range (s2bParBdry x).map) ∪ (Main ∪ Other)) ∪ (ForS1 ∪ Ret)
  have hOtherCl : IsClosed Other := ((G.lf.subset fun w => (G.C w).disc.range_core_subset).comp_injective
    Subtype.val_injective).isClosed_iUnion fun w => (isCompact_range (G.C w.1).disc.core.continuous).isClosed
  let _ : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0:Euc2) 1).isClosed.preimage
      (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:Euc2) 1)
  have hRetCl : IsClosed Ret :=
    ((isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).isCompact.image
      (G.C x).disc.core.continuous).isClosed
  have hForCl : IsClosed ForS1 :=
    ((extra05E_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion
      fun k => (S1.T k.1).stage.toThickened.isCompact_thickening.isClosed
  have hFcl : IsClosed Ffix := ((Qv.Q.S.isClosed_obstacleW.union
    (isCompact_range (s2bParBdry x).isEmbedding.continuous).isClosed).union
      ((s2b_isClosed_iUnion_MA1_exactDualCore sep).union hOtherCl)).union (hForCl.union hRetCl)
  have hStageMain (k : Qv.Q.S.κ) :
      Disjoint ((S1.T y.1).stage.toThickened.thickening)
        (Set.range (sep.M_A1 k).disc.core ∪ Set.range (sep.M_B1 k).disc.core) := by
    rw [S1.stage1_thickening_eq]
    exact (sep.hM1_clear_retBase k y.1).union_left
      (disjoint_iUnion_left.mpr fun j => (sep.hM1_clear_stage1Tor k y.1 j).mono_right
        (fun _ h => h.imp_right Or.inr))
  have hPathF : JoinedIn (Ffixᶜ ∩ N) a e := hPath.mono fun m hm => by
    have hStage' := safeStage_sub (S1 := S1) y.1 hm.1
    refine ⟨?_,hNStage hStage'⟩
    rintro (((hK|hB)|h)|(hFor|hRet))
    · exact disjoint_left.mp (S1.T y.1).stage.toThickened.disjoint_K hStage' hK
    · exact disjoint_left.mp (safeStage_bdy (sep := sep) y.1 x) hm.1 hB
    · rcases h with h|h
      · obtain ⟨k,hA|hExact⟩ := mem_iUnion.mp h
        · exact disjoint_left.mp (hStageMain k) hStage' (Or.inl hA)
        · rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k (sep.M_B1 k)
            (sep.validMB1.hCollar k)] at hExact
          rcases hExact with hN|⟨v,_,he⟩
          · exact hm.2 (mem_iUnion.mpr ⟨k,hN⟩)
          · exact disjoint_left.mp (hStageMain k) hStage' (Or.inr ⟨v,he⟩)
      · obtain ⟨w,hw⟩ := mem_iUnion.mp h
        exact disjoint_left.mp (safeStage_core (G := G) y.1 w.1) hm.1 hw
    · obtain ⟨k,hk⟩ := mem_iUnion.mp hFor
      exact disjoint_left.mp (S1.stage1_pw k.2.symm) hStage' hk
    · exact disjoint_left.mp (safeStage_core (G := G) y.1 x) hm.1
        (image_subset_range _ _ hRet)
  by_cases hae : a = e
  · exact ⟨C',hNsmall.mono hNFram,hMarked.trans hae,hOut,hForeign,hRetStage C' hOut,hBdy,hTarget,hOther,hMain⟩
  obtain ⟨γ,hγ⟩ := hPathF
  obtain ⟨φ,W,hWo,hWsub,hφout,hMove⟩ :=
    exists_guidingArcPushDiffeo (U := Ffixᶜ ∩ N) (Z := ∅) (K := Ffix)
      (hFcl.isOpen_compl.inter hNopen) isClosed_empty isSmooth2DTrace_empty
      (disjoint_compl_left.mono_left (sdiff_subset.trans inter_subset_left)) hae (notMem_empty _) (notMem_empty _) γ hγ
  have hφfix (m : M) (hm : m ∈ Ffix) : φ m = m :=
    hφout m (fun hW => (hWsub hW).1.1 hm)
  have hφN : MapsTo φ N N := by
    intro m hm
    by_contra hnot
    have hfix := hφout (φ m) (fun hW => hnot (hWsub hW).1.2)
    exact hnot ((φ.injective hfix).symm ▸ hm)
  have hφK : Disjoint (φ '' Set.range C'.disc.framing) Kobs := by
    rw [Set.disjoint_left]
    rintro _ ⟨m,hm,rfl⟩ hK
    have hFix := hφfix (φ m) (Or.inl (Or.inl (Or.inl hK)))
    have he := φ.injective hFix
    exact disjoint_left.mp C'.disc.disjoint_K hm (he ▸ hK)
  have hφBdy (p : attachingRegion) : φ ((s2bParBdry x).map p) = (s2bParBdry x).map p :=
    hφfix _ (Or.inl (Or.inl (Or.inr ⟨p,rfl⟩)))
  let C'' := C'.mapDiffeoRel φ hφK hφBdy
  have hCore : Set.range C''.disc.core = φ '' Set.range C'.disc.core :=
    (C'.mapDiffeoRel_image_eq φ hφK hφBdy).2
  have hInt (w : I) (hw : w ≠ x) :
      Set.range C''.disc.core ∩ Set.range (G.C w).disc.core =
        Set.range C'.disc.core ∩ Set.range (G.C w).disc.core := by
    have hfix (m : M) (hm : m ∈ Set.range (G.C w).disc.core) : φ m = m :=
      hφfix m (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨w,hw⟩,hm⟩))))
    rw [hCore]
    ext m; constructor
    · rintro ⟨⟨q,hq,he⟩,hm⟩
      exact ⟨(φ.injective (he.trans (hfix m hm).symm)) ▸ hq,hm⟩
    · rintro ⟨hm,hw'⟩
      exact ⟨⟨m,hm,hfix m hw'⟩,hw'⟩
  have hFram : Set.range C''.disc.framing ⊆ N := by
    rw [(C'.mapDiffeoRel_image_eq φ hφK hφBdy).1]
    exact image_subset_iff.mpr fun m hm => hφN (hNFram hm)
  have hOut' (w : ClosedD2) (hw : d ≤ ‖w.1-u.1.1‖) :
      C''.disc.core w = (G.C x).disc.core w := by
    change φ (C'.disc.core w) = _
    rw [hOut w hw,hφfix _ (Or.inr (Or.inr ⟨w,hw,rfl⟩))]
  have hForeign' (k : Qv.Q.S.κ) (hk : k ≠ y.1) :
      Disjoint (C''.disc.core '' {w : ClosedD2 | (w : Euc2) ∈ OpenD2})
        (S1.T k).stage.toThickened.thickening := by
    rw [Set.disjoint_left]
    rintro m ⟨w,hw,he⟩ hm
    have hfix : φ m = m := hφfix m (Or.inr (Or.inl (mem_iUnion.mpr ⟨⟨k,hk⟩,hm⟩)))
    change φ (C'.disc.core w) = m at he
    exact disjoint_left.mp (hForeign k hk) ⟨w,hw,φ.injective (he.trans hfix.symm)⟩ hm
  refine ⟨C'',hNsmall.mono hFram,?_,hOut',hForeign',hRetStage C'' hOut',
    fun p => (C''.disc.agrees_boundary p).trans ((G.C x).disc.agrees_boundary p).symm,
    (hInt y (Ne.symm hxy)).trans hTarget,
    fun w hw hwy => (hInt w hw).trans (hOther w hw hwy),?_⟩
  · change φ (C'.disc.core u.1) = e
    rw [hMarked]
    exact hMove
  · intro k
    rw [hCore,Set.disjoint_left]
    rintro m ⟨q,hq,he⟩ hm
    have hFix := hφfix m (Or.inl (Or.inr (Or.inl (mem_iUnion.mpr ⟨k,hm⟩))))
    exact disjoint_left.mp (hMain k) ((φ.injective (he.trans hFix.symm)) ▸ hq) hm


end Actual
#print axioms cdxUltra25B_controlled_localized_distinct_hit_to_retained_point
end Poincare4DModern.Core
