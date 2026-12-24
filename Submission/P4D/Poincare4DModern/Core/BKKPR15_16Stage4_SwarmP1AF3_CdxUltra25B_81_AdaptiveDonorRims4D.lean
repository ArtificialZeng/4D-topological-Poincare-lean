import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_77_CountablePrestageDonors4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_67A_ActualDonorRegularAnnulus4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Reserve an angular shell rather than a fixed collection of offset bands.
After the actual Stage-1 handoff and separator have been chosen, the donors
may be chosen below *any* positive per-label cutoff. This leaves room for
constraints depending on the actual separated caps. The unthinned
punctured donor clears the entire Stage-1 body; its half-normal version
also clears the original attaching walls. The receiving annulus is obtained
on the same donor, not on an independently chosen replacement. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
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
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

private theorem puncturedImage_subset_angularReserve
    {l : Qv.Q.S.κ} {sgn : Bool} {a w : ℝ}
    {ha : |a| ≤ 1/16} {hw : 0 < w} {hw' : w ≤ 1/32}
    (T : SwarmV5.SwarmLiftedParallelTorus Qv l sgn a w ha hw hw')
    (ha0 : 0 < a) (ha' : a ≤ 1/200) (hww : w ≤ a/8) :
    T.torusMap '' modelPuncturedTorus4D ⊆ cdxUltra25B_angularReserveUnion Qv := by
  rintro _ ⟨z,hz,rfl⟩
  rw [T.torusMap_eq]
  exact mem_iUnion.mpr ⟨l,_,cdxUltra25B_parTorus_punctured_sub_angularReserveShell
    sgn ha0 ha' hw hww ⟨z,hz,rfl⟩,rfl⟩

/-- All chosen literal punctured donor bodies, including their full normal
widths, clear the actual Stage-1 body. Only a shell is reserved at the
Stage-1 selection: the offsets themselves may be made arbitrarily small
after the finite demands and the separator are known. -/
theorem cdxUltra25B_adaptive_donor_copies_actual
    (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    (cutoff : Qv.Q.S.κ → ℝ) (hcut : ∀ k, 0 < cutoff k) :
    ∃ (α ρ : S2BPuncIdx Sel → ℝ)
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
      (∀ p, let l := cdxAstra25_partnerBase Sel p
        ∃ z : ClosedD2, ‖z.1‖ < Qv.Q.bandStart l ∧
          (Qv.Q.S.whitney l).core z = (T p).torusMap (torusChordMap 0) ∧
          (∀ j, (S1.δ l).1 j < ‖z.1 - (S1.C l).u j‖) ∧
          (T p).torusMap (torusChordMap 0) ∈ S1.B.swarmRetainedBase S1.ρ l ∧
          IsManifoldTransverseAt 4
            (fun q : Euc2 => (T p).torusMap (torusChordMap (euc2ProdToEuc4 (q,0))))
            (discCoreMap4D (Qv.Q.S.whitney l)) 0 z.1) ∧
      ∀ p, let H := F p ∘ torusChordMap
        ∃ (c : ℝ) (A : Cdx25B2RegularAnnulus M),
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
            (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))) := by
  obtain ⟨α,ρ,ha,hw,hw',T,hnum,hpw,hlf,hHits,_,hDual,hPar⟩ :=
    cdxAstra25_transfer_copies_at_partner_bases Sel hFull hClear.1.1 cutoff hcut
  let F (p : S2BPuncIdx Sel) := (T p).torusMap ∘ torusNormalScale (1/2)
  let D (p : S2BPuncIdx Sel) := F p '' modelPuncturedTorus4D
  have hDR (p : S2BPuncIdx Sel) :=
    puncturedImage_subset_angularReserve (T p) (hnum p).1 (hnum p).2.2.1 (hnum p).2.2.2
  have hStage (p : S2BPuncIdx Sel) (k : Qv.Q.S.κ) :
      Disjoint ((T p).torusMap '' modelPuncturedTorus4D) (S1.T k).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq]
    refine ((hClear.1.1.2.2.2.2.1 k).mono_right
      ((hDR p).trans subset_union_right)).symm.union_right (disjoint_iUnion_right.mpr ?_)
    intro j
    have hk := hClear.1.1.2.2.2.1 k j
    cases hkind : S1.kind k j with
    | localFill V fill ht hlr hlot hloc hfor hsm =>
      rw [hkind] at hk
      exact (hk.2.mono_right
        ((hDR p).trans (subset_union_right.trans (subset_union_left.trans subset_union_left)))).symm
    | parallelTorus m s a v hab hv hv' hA hB =>
      rw [hkind] at hk
      obtain ⟨N,_,hSub,hN⟩ := hk
      have hN' := (hN.mono_right
        ((hDR p).trans (subset_union_right.trans (subset_union_left.trans subset_union_left)))).symm
      have hiss : S1.isParTorus k j := by
        unfold SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus
        rw [hkind]
        trivial
      obtain ⟨hlab,hs,hα,hρ⟩ := S1.parTorus_eq_of_kind k j hkind hiss
      have hpar' : Disjoint ((T p).torusMap '' swarmFullThickTorus4D)
          ((SwarmV5.swarmLiftParTorus Qv hLift m s hab hv hv').torusMap '' swarmFullThickTorus4D) := by
        subst m; subst s; subst a; subst v
        exact hPar p ⟨k,⟨j,hiss⟩⟩
      exact (hN'.union_right (hpar'.mono_left
        (image_mono modelPuncturedTorus4D_subset_swarmFullThickTorus4D))).mono_right hSub
  have hDsub (p : S2BPuncIdx Sel) : D p ⊆ (T p).torusMap '' modelPuncturedTorus4D := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,torusNormalScale_mem_torus (by norm_num : (0:ℝ) < 1/2) (by norm_num) hz,rfl⟩
  have hReg (p : S2BPuncIdx Sel) := cdxUltra25_transfer_thinLiteral_regular_clear hFull
    (hnum p).1 (hnum p).2.2.1 (hnum p).2.2.2 (T p)
    (by norm_num : (0:ℝ) < 1/2) le_rfl
  refine ⟨α,ρ,ha,hw,hw',T,hnum,hpw,hlf,hStage,hDual,?_,hHits,?_⟩
  · intro p
    obtain ⟨U,hU,hDom,hCD,hBij,hInj,_,hWall,_,hSmall⟩ := hReg p
    exact ⟨hWall,hSmall,U,hU,hDom,hCD,hBij,hInj⟩
  · intro p H
    obtain ⟨U,hU,hDom,hCD,hBij,hInj,_,hWall,_,hSmall⟩ := hReg p
    obtain ⟨c,A,hc,hc',hInner,hOuter,hRim,hOpen,hSt,hW,hS,hSub⟩ :=
      cdxUltra25_actual_donor_regular_annulus (T p)
        (fun k => (hStage p k).mono_left (hDsub p)) hWall
    exact ⟨c,A,hc,hc',hInner,hOuter,hRim,hOpen,hSt,hW,hS,
      fun q hq => (hpw (Ne.symm hq)).mono_left hSub,
      fun k => (hDual p k).mono_left hSub⟩

#print axioms cdxUltra25B_adaptive_donor_copies_actual
end Poincare4DModern.Core
