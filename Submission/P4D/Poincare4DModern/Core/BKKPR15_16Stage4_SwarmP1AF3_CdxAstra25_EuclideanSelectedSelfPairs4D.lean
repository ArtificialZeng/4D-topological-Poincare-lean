import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProtectedPositiveUpstream4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SelectedSelfHit4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_77_CountablePrestageDonors4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_03B_CloseHP1A_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Two actual selected self-pairs on the A and B cap of the same
positive-genus Euclidean handle, with a literal separator. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- A protected separator at an actual parallel handle, with two distinguished
self-pairs witnessed simultaneously on the same obstacle-compatible family. -/
def CdxAstra25LegalSelectedPairsAt (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι) : Prop :=
    ∃ (Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) (hL : SwarmCliffordModelLiftEq_v5 Q)
      (oc : Sub24OutwardCaps Q hL) (probe : Sub24ForeignBaseProbe Q hL)
      (ε : SwarmV5.SwarmV4CapLabel Q → ℝ) (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q hL)
      (sep : Extra05Round1SeparatedCapsV2 η_fill Q hL oc S1)
      (k : Q.Q.S.κ) (j : Fin (S1.C k).g) (u v : ClosedD2)
      (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (H : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
          (s2bInitCap sep) P.orient (s2bZopen Q S1) (s2bZcore sep))
      (a b c d : ClosedD2),
      Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Q hL ∧ u ≠ v ∧ (Q.Q.S.whitney k).core u = (Q.Q.S.whitney k).core v ∧
      (∀ n, 0 < ε n ∧ ε n ≤ 1/4) ∧ (∀ l, ε ⟨l,extra05_capAIdx Q l⟩ ≤ oc.toF3S2.deltaInjA l/2) ∧
      V0Stage1ClearV3_ClosedLoc ε
        (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Q) S1 ∧
      V0Stage1ClearV3_ClosedLoc ε
        ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Q) ∪
          cdxUltra25B_angularReserveUnion Q) S1 ∧
      2 ≤ (S1.T k).stage.toThickened.genus ∧ S1.isParTorus k j ∧ x.1 = k ∧ y.1 = k ∧
      (Sum.elim id id x.2.1).val = j.val ∧ (Sum.elim id id y.2.1).val = j.val ∧
      x.2.1.isRight = false ∧ y.2.1.isRight = true ∧
      (s2bZcore sep x).Nonempty ∧ (s2bZcore sep y).Nonempty ∧
      a ≠ b ∧ c ≠ d ∧ (H.C x).disc.core a = (H.C x).disc.core b ∧
      (H.C y).disc.core c = (H.C y).disc.core d ∧
      (∃ (Sel : Extra05EPunctureSelection H) (pa pb : S2BPuncIdx Sel),
        pa.1 = x ∧ pb.1 = y ∧ (Sel.partner pa.1 pa.2).1 = x ∧ (Sel.partner pb.1 pb.2).1 = y) ∧
      ∀ Sel : Extra05EPunctureSelection H,
        CdxAstra25SelectedSelfPair Sel x a b ∧ CdxAstra25SelectedSelfPair Sel y c d

private theorem selectedPairsAt_of_hit {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hL : SwarmCliffordModelLiftEq_v5 Q} {k : Q.Q.S.κ} {u v : ClosedD2}
    (hprot : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Q hL) (hne : u ≠ v)
    (hh : (Q.Q.S.whitney k).core u = (Q.Q.S.whitney k).core v) :
    CdxAstra25LegalSelectedPairsAt η_fill P := by
  obtain ⟨hcl,hwh,hcol⟩ := cdxUltra25B_angularReserveUnion_admissible Q hL hprot.toFull
  obtain ⟨oc,probe,ε,hε,hA,S1,hreserve,_,⟨sep⟩⟩ := sub24Prot_exists_monotone_S1_and_sep_avoiding
    η_fill Q hL hprot (cdxUltra25B_angularReserveUnion Q) hcl hwh hcol
  have hclear := v0Stage1ClearV3_closedLoc_mono_Z Set.subset_union_left hreserve
  obtain ⟨i,j,hi,hj,hp⟩ := cdxUltra25_positiveJoint_stage1_collision_forces_parallel S1
    (k := k) (l := k) (fun he => hne (congrArg Prod.snd he)) hh
  have hneij : i ≠ j := fun he => hne (Subtype.ext (hi.symm.trans ((congrArg (S1.C k).u he).trans hj)))
  have hgen : 2 ≤ (S1.T k).stage.toThickened.genus := by
    rw [(S1.stage1_basis_props k).1]
    have hv : i.val ≠ j.val := fun he => hneij (Fin.ext he)
    have hi' := i.isLt
    have hj' := j.isLt
    omega
  obtain ⟨q,hq⟩ : ∃ q, S1.isParTorus k q := hp.elim (fun h => ⟨i,h⟩) (fun h => ⟨j,h⟩)
  obtain ⟨x,y,H,a,b,c,d,hx,hy,ix,iy,sx,sy,zx,zy,ha,hc,tx,ty,hS⟩ :=
    cdxAstra25_parallel_handle_selected_self_pairs (sep := sep) hprot.toFull hq
  obtain ⟨Sel⟩ := extra05E_select_punctures_of_generic H
  have mark (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (s t : ClosedD2)
      (h : CdxAstra25SelectedSelfPair Sel z s t) :
      ∃ p : S2BPuncIdx Sel, p.1 = z ∧ (Sel.partner p.1 p.2).1 = z := by
    rcases h with ⟨hs,he,_⟩ | ⟨hs,he,_⟩ <;> exact ⟨⟨z,⟨_,hs⟩⟩,rfl,congrArg Prod.fst he⟩
  obtain ⟨pa,hpa,hpa'⟩ := mark x a b (hS Sel).1
  obtain ⟨pb,hpb,hpb'⟩ := mark y c d (hS Sel).2
  exact ⟨Q,hL,oc,probe,ε,S1,sep,k,q,u,v,x,y,H,a,b,c,d,hprot,hne,hh,hε,hA,hclear,hreserve,hgen,
    hq,hx,hy,ix,iy,sx,sy,zx,zy,ha,hc,tx,ty,⟨Sel,pa,pb,hpa,hpb,hpa',hpb'⟩,hS⟩

/-- The Euclidean two-disc input realizes the full positive statement at
every requested input radius, including one specified selected A and B puncture. -/
theorem cdxAstra25_euclidean_legal_selected_self_pairs (η_fill : ControlRadius) :
    CdxAstra25LegalSelectedPairsAt η_fill
      (a4WitnessDETInput (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill))) := by
  obtain ⟨Q,hL,k,u,v,hprot,_,_,_,hne,hh,_,_⟩ :=
    cdxAstra25_protected_positive_prepared (stage4TwoRoundEta_v4 η_fill)
  exact selectedPairsAt_of_hit (η_fill := η_fill) (Q := Q) (hL := hL) (k := k) hprot hne hh

#print axioms cdxAstra25_euclidean_legal_selected_self_pairs
end Poincare4DModern.Core
