import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedCrossingDonors4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EuclideanSelectedSelfPairs4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Real A and B self-crossings on one enriched Euclidean separator.
All source branches and selected marks refer to the same finite family. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private partnerBase_finite from
  Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
private theorem marked {I : Type} {Z : Set M} {b : I → FramedDiskBoundary M Z}
    {C : ∀ i, SmoothCap4D (b i)} {o : SmoothOrientation4D M} {U : Set M} {V : I → Set M}
    {G : Extra05EGenericCapFamily b C o U V} {Sel : Extra05EPunctureSelection G}
    {x : I} {u v : ClosedD2} (h : CdxAstra25SelectedSelfPair Sel x u v) :
    ∃ p : S2BPuncIdx Sel, p.1 = x ∧ (Sel.partner p.1 p.2).1 = x := by
  rcases h with ⟨hu,he,_⟩ | ⟨hu,he,_⟩ <;> exact ⟨⟨x,⟨_,hu⟩⟩,rfl,congrArg Prod.fst he⟩

/-- The same parallel handle, with a selected self-pair on each side. -/
def CdxAstra25MarkedHandle {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η)) K ι}
    {Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P} {hL : SwarmCliffordModelLiftEq_v5 Q}
    {oc : Sub24OutwardCaps Q hL} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q hL}
    {sep : Extra05Round1SeparatedCapsV2 η Q hL oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Q S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G) : Prop :=
    ∃ (k : Q.Q.S.κ) (j : Fin (S1.C k).g) (a b : S2BPuncIdx Sel),
      2 ≤ (S1.T k).stage.toThickened.genus ∧ S1.isParTorus k j ∧
      a.1.1 = k ∧ b.1.1 = k ∧ (Sum.elim id id a.1.2.1).val = j.val ∧
      (Sum.elim id id b.1.2.1).val = j.val ∧
      a.1.2.1.isRight = false ∧ b.1.2.1.isRight = true ∧
      a.1 = (Sel.partner a.1 a.2).1 ∧ b.1 = (Sel.partner b.1 b.2).1 ∧
      (s2bZcore sep a.1).Nonempty ∧ (s2bZcore sep b.1).Nonempty

/-- A protected separator where both marked sides occur, with the same
halfway necks and meridian clearance used for exterior tubing and capping. -/
theorem cdxAstra25_euclidean_finite_enriched_crossings (η : ControlRadius) :
    let P := a4WitnessDETInput (p1aPieceInputRadius (stage4TwoRoundEta_v4 η))
    ∃ (Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P) (hL : SwarmCliffordModelLiftEq_v5 Q)
      (oc : Sub24OutwardCaps Q hL) (probe : Sub24ForeignBaseProbe Q hL)
      (ε : SwarmV5.SwarmV4CapLabel Q → ℝ) (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q hL)
      (sep : Extra05Round1SeparatedCapsV2 η Q hL oc S1)
      (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Q S1) (s2bZcore sep))
      (Sel : Extra05EPunctureSelection G),
      Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η) P Q hL ∧
      (∀ i, 0 < ε i ∧ ε i ≤ 1/4) ∧ (∀ l, ε ⟨l,extra05_capAIdx Q l⟩ ≤ oc.toF3S2.deltaInjA l/2) ∧
      V0Stage1ClearV3_ClosedLoc ε
        ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Q) ∪
          cdxUltra25B_angularReserveUnion Q) S1 ∧ Sub24ProtStage1HalfwayNeck Q hL S1 ∧
      SwM1DonorSepExtra sep ∧ Finite (S2BPuncIdx Sel) ∧ CdxAstra25MarkedHandle Sel := by
  classical
  intro P
  obtain ⟨Q,hL,k,u,v,hEx,_,_,hκ,huv,_,_,forced⟩ :=
    cdxAstra25_protected_positive_prepared (stage4TwoRoundEta_v4 η)
  obtain ⟨oc,probe,ε,hε,hεA,S1,sep,hClear,halfway,extra⟩ :=
    swM1Donor_monotoneAngularSupply_with_extra_uncond η Q hL hEx
  obtain ⟨i,j,hi,hj,hp⟩ := forced S1
  have hne : i ≠ j := fun he => huv (Subtype.ext (hi.symm.trans ((congrArg (S1.C k).u he).trans hj)))
  have hg : 2 ≤ (S1.T k).stage.toThickened.genus := by
    rw [(S1.stage1_basis_props k).1]
    have h := fun e => hne (Fin.ext e)
    have hi' := i.isLt
    have hj' := j.isLt
    omega
  obtain ⟨j₀,hpar⟩ : ∃ t, S1.isParTorus k t := hp.elim (fun h => ⟨i,h⟩) (fun h => ⟨j,h⟩)
  obtain ⟨x,y,G,a,b,c,d,hx,hy,ix,iy,sx,sy,zx,zy,_,_,_,_,pairs⟩ :=
    cdxAstra25_parallel_handle_selected_self_pairs (sep := sep) hEx.toFull hpar
  obtain ⟨Sel⟩ := extra05E_select_punctures_of_generic G
  obtain ⟨pa,ea,fa⟩ := marked (pairs Sel).1
  obtain ⟨pb,eb,fb⟩ := marked (pairs Sel).2
  have fin : Finite (S2BPuncIdx Sel) := Set.finite_univ_iff.mp ((partnerBase_finite Sel k).subset
    (fun t _ => hκ.allEq (cdxAstra25_partnerBase Sel t) k))
  refine ⟨Q,hL,oc,probe,ε,S1,sep,G,Sel,hEx,hε,hεA,hClear,halfway,extra,fin,
    k,j₀,pa,pb,hg,hpar,?_,?_,?_,?_,?_,?_,ea.trans fa.symm,eb.trans fb.symm,?_,?_⟩
  · rw [ea]; exact hx
  · rw [eb]; exact hy
  · exact (congrArg (fun z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq =>
      (Sum.elim id id z.2.1).val) ea).trans ix
  · exact (congrArg (fun z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq =>
      (Sum.elim id id z.2.1).val) eb).trans iy
  · exact (congrArg (fun z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq =>
      z.2.1.isRight) ea).trans sx
  · exact (congrArg (fun z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq =>
      z.2.1.isRight) eb).trans sy
  · rw [ea]; exact zx
  · rw [eb]; exact zy

#print axioms cdxAstra25_euclidean_finite_enriched_crossings
end Poincare4DModern.Core
