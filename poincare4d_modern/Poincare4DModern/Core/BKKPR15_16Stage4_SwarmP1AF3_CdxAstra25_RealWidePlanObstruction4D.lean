import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EuclideanSelectedSelfPairs4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_07A_WidePlanCaseACollapse4D

/-! On one actual generic cap family with a self-hit on each side of
a parallel handle, every selection forces a B partner. The wide-shell
plan would require that same partner to be A. -/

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

/-- Fix the legal separator and generic family before choosing
punctures. Each selection has distinct A and B punctures on the same
parallel handle, and admits no wide global plan for any radii or Voronoi
data. Other generic families on this separator remain available. -/
def CdxAstra25FixedFamilyWidePlanObstruction (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι) : Prop :=
    ∃ (Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) (hL : SwarmCliffordModelLiftEq_v5 Q)
      (oc : Sub24OutwardCaps Q hL) (probe : Sub24ForeignBaseProbe Q hL)
      (ε : SwarmV5.SwarmV4CapLabel Q → ℝ) (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q hL)
      (sep : Extra05Round1SeparatedCapsV2 η_fill Q hL oc S1)
      (k : Q.Q.S.κ) (j : Fin (S1.C k).g)
      (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (H : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Q S1) (s2bZcore sep))
      (a b c d : ClosedD2),
      Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Q hL ∧ (∀ n, 0 < ε n ∧ ε n ≤ 1/4) ∧
      (∀ l, ε ⟨l,extra05_capAIdx Q l⟩ ≤ oc.toF3S2.deltaInjA l/2) ∧
      V0Stage1ClearV3_ClosedLoc ε
        (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Q) S1 ∧
      V0Stage1ClearV3_ClosedLoc ε
        ((oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Q) ∪
          cdxUltra25B_angularReserveUnion Q) S1 ∧
      2 ≤ (S1.T k).stage.toThickened.genus ∧ S1.isParTorus k j ∧
      x.1 = k ∧ y.1 = k ∧ (Sum.elim id id x.2.1).val = j.val ∧
      (Sum.elim id id y.2.1).val = j.val ∧ x.2.1.isRight = false ∧ y.2.1.isRight = true ∧
      (s2bZcore sep x).Nonempty ∧ (s2bZcore sep y).Nonempty ∧
      a ≠ b ∧ c ≠ d ∧ (H.C x).disc.core a = (H.C x).disc.core b ∧
      (H.C y).disc.core c = (H.C y).disc.core d ∧
      Nonempty (S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Q hL S1) ∧ Nonempty (Extra05EPunctureSelection H) ∧
      ∀ Sel : Extra05EPunctureSelection H,
        ∃ pa pb : S2BPuncIdx Sel, pa ≠ pb ∧ pa.1 = x ∧ pb.1 = y ∧
          (Sel.partner pa.1 pa.2).1 = x ∧ (Sel.partner pb.1 pb.2).1 = y ∧
          ∀ (η_tor η_branch : ControlRadius) (V : S2BParTorusVoronoiData η_tor Q hL S1)
            (ρ : Q.Q.S.κ → ℝ), IsEmpty (CdxUltra25WideGlobalPlanGen η_branch Sel V ρ)

private theorem obstructionOfSelectedPairs {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (h : CdxAstra25LegalSelectedPairsAt η_fill P) : CdxAstra25FixedFamilyWidePlanObstruction η_fill P := by
  obtain ⟨Q,hL,oc,probe,ε,S1,sep,k,j,_,_,x,y,H,a,b,c,d,hprot,_,_,hε,hεA,hclear,hreserve,hgen,
    hpar,hx,hy,ix,iy,sx,sy,zx,zy,hab,hcd,ha,hb,⟨S,_,_,_⟩,hpair⟩ := h
  refine ⟨Q,hL,oc,probe,ε,S1,sep,k,j,x,y,H,a,b,c,d,hprot,hε,hεA,hclear,hreserve,hgen,hpar,hx,hy,ix,iy,
    sx,sy,zx,zy,hab,hcd,ha,hb,s2b_exists_parTorusVoronoiData Q hL S1,⟨S⟩,?_⟩
  intro Sel
  let I := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  have mark (z : I) (u v : ClosedD2) (h : CdxAstra25SelectedSelfPair Sel z u v) :
      ∃ p : S2BPuncIdx Sel, p.1 = z ∧ (Sel.partner p.1 p.2).1 = z := by
    rcases h with ⟨hu,he,_⟩ | ⟨hu,he,_⟩ <;> exact ⟨⟨z,⟨_,hu⟩⟩,rfl,congrArg Prod.fst he⟩
  obtain ⟨pa,hpa,hpa'⟩ := mark x a b (hpair Sel).1
  obtain ⟨pb,hpb,hpb'⟩ := mark y c d (hpair Sel).2
  have hne : pa ≠ pb := by
    intro he
    have hxy := hpa.symm.trans ((congrArg Sigma.fst he).trans hpb)
    have hs := congrArg (fun z : I => z.2.1.isRight) hxy
    exact Bool.noConfusion (sx.symm.trans (hs.trans sy))
  refine ⟨pa,pb,hne,hpa,hpb,hpa',hpb',?_⟩
  intro η_tor η_branch V ρ
  refine ⟨fun W => ?_⟩
  have hA := caseASep_wideGlobalPlan_forces_all_caseA W pb
  have hB := (congrArg (fun z : I => z.2.1.isRight) hpb').trans sy
  exact Bool.noConfusion (hB.symm.trans hA)

/-- Every input radius admits a single separated Euclidean generic family
for which all choices of punctures obstruct the prescribed wide shell. -/
theorem cdxAstra25_real_fixed_family_wide_plan_obstruction (η_fill : ControlRadius) :
    CdxAstra25FixedFamilyWidePlanObstruction η_fill
      (a4WitnessDETInput (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill))) :=
  obstructionOfSelectedPairs (cdxAstra25_euclidean_legal_selected_self_pairs η_fill)

#print axioms cdxAstra25_real_fixed_family_wide_plan_obstruction
end Poincare4DModern.Core
