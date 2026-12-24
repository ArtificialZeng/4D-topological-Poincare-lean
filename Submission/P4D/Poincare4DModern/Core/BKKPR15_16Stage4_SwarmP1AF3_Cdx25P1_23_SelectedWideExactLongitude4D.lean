import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_SelectedBodyLimit4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_20_SelectedBodyLongitudeWitness4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellGluedLongitude4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The actual selected wide-body package carries the original framed
longitude and admits the literal OutCor certificate on that very Body.
This adapter does not choose another carrier-equal body. The equality
at the entire attaching region makes the old longitude taper formula
applicable after proving its clearance against the actual wide body. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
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
  {Sel : Extra05EPunctureSelection G}

/-- Produce the literal V11 certificate on the actual selected body
already built by the master lane, with no additional choice of Body. -/
theorem cdx25p1_selectedWide_OutCor_cert
    (D : CdxUltra25SelectedWideBodyData Sel) :
    Nonempty (Sub25SealOutCorBodyCert D.Body) := by
  classical
  have hSmall (l : Qv.Q.S.κ) :
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (S1.T l).stage.toThickened.thickening :=
    fun a ha b hb => (S1.stage1_small_capSep l a ha b hb).trans_le
      ((stage4CapSepRadius_le_target_A3 _ _).trans (stage4TargetRadius_lt_etaFill_A3 _ _).le)
  have hU (l : Qv.Q.S.κ) :=
    s2b_exists_open_nhd_controlDiam P.continuous_r
      (S1.T l).stage.toThickened.isCompact_thickening (hSmall l)
  choose U hUo hUsub hUsmall using hU
  let t (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (D.Body.branch x).genus) :=
    s2bParBranchTorusIdx ((D.Body.branch x).target j)
  refine ⟨{
    hBody_union_cl := cdxUltra25_selectedWideBody_union_closed D
    hBA_sub_Mopp := ?_
    V_inj := D.V.V_inj
    hVinj_open := D.V.hVinj_open
    hMod_Vinj := D.V.hMod_Vinj
    hVinj_dom := D.V.hVinj_dom
    hVinj_inj := D.V.hVinj_inj
    U_mer := fun x j => U (t x j).1
    hUmer_open := fun x j => hUo (t x j).1
    hUmer_small := fun x j => hUsmall (t x j).1
    hUmer_stage1 := fun x j => hUsub (t x j).1
  }⟩
  intro x j
  dsimp only
  rw [r2bChildAMOppCap_range_eq,(D.hSelected x j).2.2.2.1]
  exact (D.hSelected x j).2.2.2.2

/-- Exact old longitude, with the actual tight plan and sign retained,
on every puncture index of the selected literal Body. This is exactly
the boundary equality required by R2B's shell specification. -/
theorem cdx25p1_selectedWide_old_longitude_eq
    (D : CdxUltra25SelectedWideBodyData Sel)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (D.Body.branch x).genus)
    (q : attachingRegion) :
    let p : S2BPuncIdx Sel := ⟨x,(D.B.branch x).puncEquiv (D.f x j)⟩
    let y := (D.Body.branch x).target j
    let t := s2bParBranchTorusIdx y
    ((D.Body.branch x).bA j).map q =
      (S1.t t.1).torusMap t.2.1
        (s2bShellPinched y.2.1.isRight (D.W.old.τ_star p) (D.W.old.φ_star p)
          (D.W.old.s_star p) (D.W.old.ε_s p) (D.W.old.ε_t0 p) (D.W.old.ε_t1 p)
          (D.GN.glued p).sgnV1 (torusBasisAMap q)) := by
  dsimp only
  let p : S2BPuncIdx Sel := ⟨x,(D.B.branch x).puncEquiv (D.f x j)⟩
  obtain ⟨hbA,_,ht,hA,_⟩ := D.hSelected x j
  have hCaseA : (Sel.partner p.1 p.2).1.2.1.isRight = false := by
    rw [ht] at hA
    exact hA
  rw [hbA,ht,(D.B.branch x).hbA_eq (D.f x j) q]
  exact cdxUltra25_wideGlued_basisA_old_eq D.W D.GN p hCaseA
    (D.B.branch x).hρx0 ((D.B.branch x).hρx_le (D.f x j)) q

/-- The actual plan transition at the opposite branch is precisely the
transition needed by the Piece-1 interface at the target branch. -/
theorem cdx25p1_selectedWide_opp_transition
    (D : CdxUltra25SelectedWideBodyData Sel)
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    Nonempty (S2BCollarTransition
      ((S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1)
      (D.V.V_inj (s2bParBranchTorusIdx y)) (G.C (s2bOppBranch y)) (!y.2.1.isRight)) := by
  have tr := D.W.old.tr (s2bOppBranch y)
  rcases y with ⟨k,⟨j | j,h⟩⟩ <;> exact ⟨tr⟩

/-- Guarded selected Case-A inhabitation now returns the literal OutCor
certificate on the SAME metadata-rich selected wide body. Not a
universal body factory: the selected-limit guard is explicit. -/
theorem cdx25p1_exists_selectedWide_OutCor_cert
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (Sel : Extra05EPunctureSelection G)
    (hGuard : cdxUltra25_selectedLimitClear Sel)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    ∃ D : CdxUltra25SelectedWideBodyData Sel, Nonempty (Sub25SealOutCorBodyCert D.Body) := by
  obtain ⟨D⟩ := cdxUltra25_exists_selectedWideBodyData_limitClear hFull hCr hClear hExt Sel hGuard hCaseA
  exact ⟨D,cdx25p1_selectedWide_OutCor_cert D⟩

#print axioms cdx25p1_selectedWide_OutCor_cert
#print axioms cdx25p1_selectedWide_old_longitude_eq
#print axioms cdx25p1_selectedWide_opp_transition
#print axioms cdx25p1_exists_selectedWide_OutCor_cert
end Poincare4DModern.Core
