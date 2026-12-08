import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_33_DoubleNormalFace4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ControlledDistinctPush4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_75_DonorPoleExactTransfer4D

/-! Carry the moved framed cap all the way to a retained donor pole in the
same Whitney-scale open set, fixing the nonreceiving stages. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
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
  {outCaps : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

open private interior_to_retained safeStage_sub safeStage_bdy safeStage_core from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_75_DonorPoleExactTransfer4D

local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
local notation "Kobs" => stage3WhitneyObstacle P Qv.Q.S.F'

/-- Framing, stage avoidance and exact cap contacts of one marked cap at a prescribed pole. -/
def CdxAstra25ControlledPoleCap
    (Sel : Extra05EPunctureSelection G) (x : I) (u : Sel.P x)
    (z : ClosedD2) : Prop :=
    let y := (Sel.partner x u).1
    let e := (Qv.Q.S.whitney y.1).core z
    ∃ C' : SmoothCap4D (s2bParBdry x),
      HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range C'.disc.framing ∪
        (S1.T y.1).stage.toThickened.thickening) ∧
      (∀ k, k ≠ y.1 → Disjoint (C'.disc.core '' {t : ClosedD2 | t.1 ∈ OpenD2})
        (S1.T k).stage.toThickened.thickening) ∧
      C'.disc.doublePoints = (G.C x).disc.doublePoints ∧
      C'.disc.core u.1 = e ∧
      (∀ p : attachingRegion, C'.disc.framing p.1 = (G.C x).disc.framing p.1) ∧
      Set.range C'.disc.core ∩ Set.range (G.C y).disc.core =
        (Set.range (G.C x).disc.core ∩ Set.range (G.C y).disc.core) \
          {(G.C x).disc.core u.1} ∧
      (∀ w : I, w ≠ x → w ≠ y →
        Set.range C'.disc.core ∩ Set.range (G.C w).disc.core =
          Set.range (G.C x).disc.core ∩ Set.range (G.C w).disc.core) ∧
      ∀ k, Disjoint (Set.range C'.disc.core)
        (Set.range (sep.M_A1 k).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))

/-- The second slide uses the same open room as the first, protecting the
whole moving boundary, every foreign cap core, and every nonreceiving stage. -/
theorem cdxAstra25_controlled_cap_at_retained_point
    (Sel : Extra05EPunctureSelection G) (x : I) (u : Sel.P x)
    (hxy : x ≠ (Sel.partner x u).1) (hpush : CdxAstra25ControlledDistinctPush Sel x u)
    (z : ClosedD2)
    (hr : ∀ i, (S1.δ (Sel.partner x u).1.1).1 i ≤ ‖z.1 - (S1.C (Sel.partner x u).1.1).u i‖)
    (hoff : (Qv.Q.S.whitney (Sel.partner x u).1.1).core z ≠ Qv.Q.q (Sel.partner x u).1.1) :
    CdxAstra25ControlledPoleCap Sel x u z := by
  unfold CdxAstra25ControlledPoleCap
  intro y e
  obtain ⟨C',Φ,u_exit,⟨N,hNo,hN,hSet,hC,_⟩,hforeign,_,hStage,_,_,hMarked,hDP,hBdy,hTarget,hOther,hMain⟩ := hpush
  have hStageN : (S1.T y.1).stage.toThickened.thickening ⊆ N := subset_union_right.trans hSet
  let Foreign := ⋃ k : {k : Qv.Q.S.κ // k ≠ y.1}, (S1.T k.1).stage.toThickened.thickening
  have hForeignCl : IsClosed Foreign := ((s2b_stage1_thickening_lf S1).comp_injective
    Subtype.val_injective).isClosed_iUnion fun k => (S1.T k.1).stage.toThickened.isCompact_thickening.isClosed
  have hStageForeign : Disjoint (S1.T y.1).stage.toThickened.thickening Foreign :=
    disjoint_iUnion_right.mpr fun k => S1.stage1_pw k.2.symm
  let a := (G.C y).zeroSheetPush u_exit
  have hPath := interior_to_retained (sep := sep) y hStage z hr hoff
  let Main := ⋃ k, Set.range (sep.M_A1 k).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k)
  let Other := ⋃ w : {w : I // w ≠ x}, Set.range (G.C w.1).disc.core
  let Ffix := (Kobs ∪ Set.range (s2bParBdry x).map) ∪ (Main ∪ Other)
  have hOtherCl : IsClosed Other := ((G.lf.subset fun w => (G.C w).disc.range_core_subset).comp_injective
    Subtype.val_injective).isClosed_iUnion fun w => (isCompact_range (G.C w.1).disc.core.continuous).isClosed
  let _ : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0:Euc2) 1).isClosed.preimage
      (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
  have hFcl : IsClosed Ffix := (Qv.Q.S.isClosed_obstacleW.union
    (isCompact_range (s2bParBdry x).isEmbedding.continuous).isClosed).union
      ((s2b_isClosed_iUnion_MA1_exactDualCore sep).union hOtherCl)
  have hStageMain (k : Qv.Q.S.κ) :
      Disjoint ((S1.T y.1).stage.toThickened.thickening)
        (Set.range (sep.M_A1 k).disc.core ∪ Set.range (sep.M_B1 k).disc.core) := by
    rw [S1.stage1_thickening_eq]
    exact (sep.hM1_clear_retBase k y.1).union_left
      (disjoint_iUnion_left.mpr fun j => (sep.hM1_clear_stage1Tor k y.1 j).mono_right
        (fun _ h => h.imp_right Or.inr))
  let U := Ffixᶜ ∩ (N ∩ Foreignᶜ)
  have hU : IsOpen U := hFcl.isOpen_compl.inter (hNo.inter hForeignCl.isOpen_compl)
  have hPathF : JoinedIn U a e := hPath.mono fun m hm => by
    have hStage' := safeStage_sub (S1 := S1) y.1 hm.1
    refine ⟨?_,hStageN hStage',fun h => disjoint_left.mp hStageForeign hStage' h⟩
    rintro ((hK|hB)|h)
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
  by_cases hae : a = e
  · exact ⟨C',hN.mono (union_subset hC hStageN),hforeign,hDP,hMarked.trans hae,hBdy,hTarget,hOther,hMain⟩
  obtain ⟨γ,hγ⟩ := hPathF
  obtain ⟨φ,W,hWo,hWsub,hφout,hMove⟩ :=
    exists_guidingArcPushDiffeo (U := U) (Z := ∅) (K := Ffix)
      hU isClosed_empty isSmooth2DTrace_empty
      (disjoint_compl_left.mono_left (sdiff_subset.trans inter_subset_left)) hae (notMem_empty _) (notMem_empty _) γ hγ
  have hφfix (m : M) (hm : m ∈ Ffix) : φ m = m :=
    hφout m (fun hW => (hWsub hW).1.1 hm)
  have hφK : Disjoint (φ '' Set.range C'.disc.framing) Kobs := by
    rw [Set.disjoint_left]
    rintro _ ⟨m,hm,rfl⟩ hK
    have hFix := hφfix (φ m) (Or.inl (Or.inl hK))
    have he := φ.injective hFix
    exact disjoint_left.mp C'.disc.disjoint_K hm (he ▸ hK)
  have hφBdy (p : attachingRegion) : φ ((s2bParBdry x).map p) = (s2bParBdry x).map p :=
    hφfix _ (Or.inl (Or.inr ⟨p,rfl⟩))
  let C'' := C'.mapDiffeoRel φ hφK hφBdy
  have hCore : Set.range C''.disc.core = φ '' Set.range C'.disc.core :=
    (C'.mapDiffeoRel_image_eq φ hφK hφBdy).2
  have hInt (w : I) (hw : w ≠ x) :
      Set.range C''.disc.core ∩ Set.range (G.C w).disc.core =
        Set.range C'.disc.core ∩ Set.range (G.C w).disc.core := by
    have hfix (m : M) (hm : m ∈ Set.range (G.C w).disc.core) : φ m = m :=
      hφfix m (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨w,hw⟩,hm⟩)))
    rw [hCore]
    ext m; constructor
    · rintro ⟨⟨q,hq,he⟩,hm⟩
      exact ⟨(φ.injective (he.trans (hfix m hm).symm)) ▸ hq,hm⟩
    · rintro ⟨hm,hw'⟩
      exact ⟨⟨m,hm,hfix m hw'⟩,hw'⟩
  have hCN : Set.range C''.disc.framing ⊆ N := by
    rw [(C'.mapDiffeoRel_image_eq φ hφK hφBdy).1]
    rintro _ ⟨m,hm,rfl⟩
    by_contra hout
    have eq := φ.injective (hφout (φ m) (fun h => hout (hWsub h).1.2.1))
    exact hout (eq.symm ▸ hC hm)
  have hAvoid (k : Qv.Q.S.κ) (hk : k ≠ y.1) :
      Disjoint (C''.disc.core '' {t : ClosedD2 | t.1 ∈ OpenD2}) (S1.T k).stage.toThickened.thickening := by
    rw [disjoint_left]
    rintro _ ⟨t,ht,rfl⟩ hh
    change φ (C'.disc.core t) ∈ (S1.T k).stage.toThickened.thickening at hh
    have hF : φ (C'.disc.core t) ∈ Foreign := mem_iUnion.mpr ⟨⟨k,hk⟩,hh⟩
    have eq := φ.injective (hφout (φ (C'.disc.core t)) (fun h => (hWsub h).1.2.2 hF))
    exact disjoint_left.mp (hforeign k hk) ⟨t,ht,rfl⟩ (eq ▸ hh)
  refine ⟨C'',hN.mono (union_subset hCN hStageN),hAvoid,
    (C'.mapDiffeoRel_doublePoints_eq_v5 φ hφK hφBdy).trans hDP,?_,fun p => (C''.disc.agrees_boundary p).trans ((G.C x).disc.agrees_boundary p).symm,
    (hInt y (Ne.symm hxy)).trans hTarget,
    fun w hw hwy => (hInt w hw).trans (hOther w hw hwy),?_⟩
  · change φ (C'.disc.core u.1) = e
    rw [hMarked]
    exact hMove
  · intro k
    rw [hCore,Set.disjoint_left]
    rintro m ⟨q,hq,he⟩ hm
    have hFix := hφfix m (Or.inr (Or.inl (mem_iUnion.mpr ⟨k,hm⟩)))
    exact disjoint_left.mp (hMain k) ((φ.injective (he.trans hFix.symm)) ▸ hq) hm


/-- An entire parameter neighborhood of any disk through the retained pole
has positive distance from every map whose open disk clears the receiving
stage. The lower bound depends only on the physical pole. -/
def CdxAstra25PoleCorrectionGap (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) (u : ClosedD2) (e : M) : Prop :=
  ∃ d > (0:ℝ), ball e (2*d) ⊆ (S1.T k).stage.toThickened.thickening ∧
    ∀ f : C(ClosedD2,M), f u = e → ∃ b > (0:ℝ),
      ∀ v ∈ ball u b, v.1 ∈ OpenD2 ∧
        ∀ H : ClosedD2 → M,
          Disjoint (H '' {w : ClosedD2 | w.1 ∈ OpenD2}) (S1.T k).stage.toThickened.thickening →
            d ≤ dist (H v) (f v)

theorem cdxAstra25_retained_pole_correction_gap
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) (u z : ClosedD2) (hu : ‖u.1‖ < 1) (hz : ‖z.1‖ < 1)
    (hr : ∀ i, (S1.δ k).1 i < ‖z.1 - (S1.C k).u i‖) :
    CdxAstra25PoleCorrectionGap S1 k u ((Qv.Q.S.whitney k).core z) := by
  let e := (Qv.Q.S.whitney k).core z
  let q : StandardHandle := (z,⟨0,mem_closedBall_self zero_le_one⟩)
  have h := cdx24_strictRetained_mem_interior S1 k q hz
    (mem_ball_zero_iff.mpr (by norm_num : ‖(0:Euc 2)‖ < 1)) hr
  change (S1.B.base k).F (S1.ρ k) (handleToEuc4 (z,⟨0,mem_closedBall_self zero_le_one⟩)) ∈ _ at h
  rw [S1.B.swarmF_core_eq S1.ρ k z] at h
  obtain ⟨v,hv,hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds h)
  have hS : ball e v ⊆ (S1.T k).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq]
    exact (hball.trans interior_subset).trans subset_union_left
  let d := v/2
  have hd : 0 < d := half_pos hv
  have heq : 2*d = v := by dsimp [d]; ring
  refine ⟨d,hd,heq.symm ▸ hS,?_⟩
  intro f hf
  let U := (fun t : ClosedD2 => t.1) ⁻¹' OpenD2 ∩ f ⁻¹' ball e d
  have hU : IsOpen U := (isOpen_ball.preimage continuous_subtype_val).inter (isOpen_ball.preimage f.continuous)
  have huU : u ∈ U := by
    refine ⟨mem_ball_zero_iff.mpr hu, ?_⟩
    change f u ∈ ball e d
    rw [hf]
    exact mem_ball_self hd
  obtain ⟨b,hb,hbU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds huU)
  refine ⟨b,hb,?_⟩
  intro w hw
  obtain ⟨hi,hfball⟩ := hbU hw
  refine ⟨hi,?_⟩
  intro H hH
  by_contra! hnear
  have hdist : dist (H w) e < v := by
    have hh := dist_triangle (H w) (f w) e
    have hfe := Metric.mem_ball.mp hfball
    linarith
  exact disjoint_left.mp hH ⟨w,hi,rfl⟩ (hS (Metric.mem_ball.mpr hdist))

/-- Choose the Step F separator and all reserved tori. A distinct-label
crossing admits a smooth moved cap at its assigned transverse pole and
obeys the exact Whitney budget jointly with its receiving stage. -/
theorem cdxAstra25_choose_caps_at_transverse_poles
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {Z : Set M} (hCar : outCaps.toF3S2.clean.carrierUnion ⊆ Z)
    (hClear : P1AStage4Stage1Clear ε Z S1)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0)
    {K_par : Set M} (hKpar_cl : IsClosed K_par)
    (D : S24CInnerHitsFinWhitneyFamily η_fill Qv hLift outCaps S1 Z_slab C0 B K_par)
    (E2 : Sub24StepE2Param η_fill Qv hLift outCaps S1 Z_slab C0 B D)
    (hMB_clear : ∀ k l (sgn : Bool) {α ρ : ℝ}
      (hα0 : 0 < α) (hα : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ : ρ ≤ α / 8),
      Disjoint (Set.range (E2.M_1 (k, true)).disc.core)
        ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
          (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)).torusMap ''
          swarmFullThickTorus4D))
    (cutoff : Qv.Q.S.κ → ℝ) (hcut : ∀ k, 0 < cutoff k) :
    ∃ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
      (∀ k, sep.M_A1 k = E2.M_1 (k,false) ∧ sep.M_B1 k = E2.M_1 (k,true)) ∧
      sep.Z_fill_sep = E2.Z_fill_sep ∧
      ∃ (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
          (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)) (Sel : Extra05EPunctureSelection G)
        (α ρ : S2BPuncIdx Sel → ℝ) (ha : ∀ p, |α p| ≤ 1/16)
        (hw : ∀ p, 0 < ρ p) (hw' : ∀ p, ρ p ≤ 1/32)
        (T : ∀ p, SwarmV5.SwarmLiftedParallelTorus Qv (cdxAstra25_partnerBase Sel p)
          false (α p) (ρ p) (ha p) (hw p) (hw' p)),
        (∀ p, 0 < α p ∧ α p ≤ cutoff (cdxAstra25_partnerBase Sel p) ∧ α p ≤ 1/200 ∧ ρ p ≤ α p/8) ∧
        Pairwise (Disjoint on fun p => (T p).torusMap '' swarmFullThickTorus4D) ∧
        LocallyFinite (fun p => (T p).torusMap '' swarmFullThickTorus4D) ∧
        ∀ p, ∃ z : ClosedD2,
          (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel p)).core z = (T p).torusMap (torusChordMap 0) ∧
          (∀ i, (S1.δ (cdxAstra25_partnerBase Sel p)).1 i <
            ‖z.1 - (S1.C (cdxAstra25_partnerBase Sel p)).u i‖) ∧
          IsManifoldTransverseAt 4 (fun q : Euc 2 => (T p).torusMap (torusChordMap (euc2ProdToEuc4 (q,0))))
            (discCoreMap4D (Qv.Q.S.whitney (cdxAstra25_partnerBase Sel p))) 0 z.1 ∧
          CdxAstra25PoleCorrectionGap S1 (Sel.partner p.1 p.2).1.1 p.2.1 ((T p).torusMap (torusChordMap 0)) ∧
          (p.1 ≠ (Sel.partner p.1 p.2).1 → CdxAstra25ControlledPoleCap Sel p.1 p.2 z) := by
  obtain ⟨sep,hbase,hfill,hsize,G,⟨Sel⟩,_⟩ :=
    cdxAstra25_choose_stepF_separator_with_control Qv hLift hFull outCaps S1
      (extra05E_stage1Clear_mono_Z hCar hClear) C0 B hKpar_cl D E2 hMB_clear
  obtain ⟨α,ρ,ha,hw,hw',T,hnum,hpw,hlf,hHits,_,hDual,_⟩ :=
    cdxAstra25_transfer_copies_at_partner_bases Sel hFull hClear cutoff hcut
  refine ⟨sep,hbase,hfill,G,Sel,α,ρ,ha,hw,hw',T,hnum,hpw,hlf,?_⟩
  intro p
  obtain ⟨z,hzBand,hz,hr,_,htr⟩ := hHits p
  refine ⟨z,hz,hr,htr,?_,?_⟩
  · rw [← hz]
    exact cdxAstra25_retained_pole_correction_gap S1 (Sel.partner p.1 p.2).1.1 p.2.1 z
      ((Sel.P_lt_rcol p.1 p.2.1 p.2.2).trans (G.hr_col _).2)
      (hzBand.trans ((Qv.Q.bandStart_lt_half _).trans (by norm_num))) hr
  intro hxy
  let y := (Sel.partner p.1 p.2).1
  have hpush := cdxAstra25_controlled_distinct_push Sel p.1 p.2 hxy ((hsize _).mono (G.sub _))
    ((hsize _).mono ((G.C _).disc.range_core_subset.trans (G.sub _)))
  apply cdxAstra25_controlled_cap_at_retained_point Sel p.1 p.2 hxy hpush z (fun i => (hr i).le)
  intro heq
  have hmem : torusChordMap 0 ∈ swarmFullThickTorus4D := by
    rw [← (show euc2ProdToEuc4 ((0:Euc 2),0) = 0 from euc2ProdToEuc4CLM.map_zero)]
    exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (by simp) (by simp)
  apply disjoint_left.mp (hDual p y.1) ⟨_,hmem,rfl⟩
  rw [← hz,heq]
  exact extra05_neckSlab_sub_exactDualCore Qv y.1 (sep.M_B1 y.1) (sep.validMB1.hCollar y.1)
    (cdxAstra25_private_point_mem_exact Qv y.1)

#print axioms cdxAstra25_controlled_cap_at_retained_point
#print axioms cdxAstra25_retained_pole_correction_gap
#print axioms cdxAstra25_choose_caps_at_transverse_poles
end Poincare4DModern.Core
