import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_NormalizedPrepared4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProtectedBandTransport4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_PositiveJointStage1Collision4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_78_ActualSelectedPass01Witness4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A protected prepared Euclidean two-disc example with a genuine
Whitney self-intersection. Its protected selected Stage-1 handoff has
a parallel puncture at one of the two preimages and retains the native
transverse sphere and compact guard data. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- The literal protected data, original two prescribed sheets and
single Whitney label coexist with a genuine double point off all closed
torus carriers, at every prepared scale. -/
theorem cdxAstra25_protected_positive_prepared (η : ControlRadius) :
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ (Q : P1APreparedStage3Output_v5 η P) (hL : SwarmCliffordModelLiftEq_v5 Q)
      (k : Q.Q.S.κ) (u v : ClosedD2),
      Sub24ProtStage3Extra η P Q hL ∧
      (∀ i, (Q.Q.S.F' i).core = (witnessDisc i).core) ∧
      (∀ i, (Q.Q.S.G' i).core = (a4WitnessDual i).core) ∧ Subsingleton Q.Q.S.κ ∧
      u ≠ v ∧ (Q.Q.S.whitney k).core u = (Q.Q.S.whitney k).core v ∧
      (Q.Q.S.whitney k).core u ∉ (⋃ l, Q.swarmClosedTorusCarrier l) ∧
      ∀ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q hL,
        ∃ i j : Fin (S1.C k).g, (S1.C k).u i = u.1 ∧ (S1.C k).u j = v.1 ∧
          (S1.isParTorus k i ∨ S1.isParTorus k j) := by
  intro P
  let A := a4WitnessCassonData (p1aPieceInputRadius η)
    (p1aPreparedCassonRadius (stage4PieceRadius_A3 η))
  obtain ⟨Q₀,hF,hG,hL₀,old⟩ := sub24Prot_exists_v5_and_extraBodyDisc η P A
  change Sub24ProtStage3Extra η P Q₀ hL₀ at old
  obtain ⟨⟨k⟩,hκ,_⟩ := cdxAstra25_two_disc_unique_Whitney_base Q₀ hF
  obtain ⟨R,u,v,hne,hHit⟩ := cdxUltra25_exists_actual_whitney_kink_replacement Q₀ old.toFull k
  let Q₁ := R.prepared
  have high (l : Q₀.Q.S.κ) : (7:ℝ)/16 ≤ R.band l := (old.bandStart_eq l) ▸ (R.band_ge l)
  let b (l : Q₀.Q.S.κ) := cdxAstra25_bandParam (high l) (R.band_lt l)
  let a (l : Q₀.Q.S.κ) := (b l).toSwarmInteriorPunctureParam
  let Q := cdxAstra25_normPrepared Q₁ a (fun l => (b l).zero) (fun l => (b l).lt_band_iff)
  let L₁ := R.lift hL₀
  have hL : SwarmCliffordModelLiftEq_v5 Q :=
    ⟨L₁.body_thickening_eq,L₁.puncture_framing_eq,L₁.basisA_map_eq,L₁.basisB_map_eq⟩
  have ef := R.full old.toFull
  have hf : SwarmP1AStage3ExtraFull η P Q hL :=
    ⟨ef.capA_matches_model_collar,ef.cap_inner_disj_own_body,ef.cornerChart_imgBall_pairwise_disjoint,
      ef.cornerChart_lf,ef.cap_outer_meridian_disj⟩
  have ch := cdxAstra25_replacement_protected_whitney_charts R old
  have prot : Sub24ProtStage3Extra η P Q hL := by
    refine ⟨hf,fun _ => rfl,fun l => cdxAstra25_band_body_disc_core ch l (b l) (high l),
      fun l => cdxAstra25_band_body_own_inj ch l (b l),?_⟩
    intro l
    obtain ⟨D,hD,h0,hcov,hq⟩ := cdxAstra25_band_body_quarter_chart ch l (b l) (high l)
    refine ⟨D,hD,h0,hcov,?_⟩
    intro t ht
    exact (congrFun (cdxAstra25_paramWhitney_coreMap (Q₁.Q.S.whitney l) (a l)) (D.φ t)).trans (hq t ht)
  let x := (a k).discEquiv.symm u
  let y := (a k).discEquiv.symm v
  have hxy : x ≠ y := fun he => hne ((a k).discEquiv.symm.injective he)
  have hit : (Q.Q.S.whitney k).core x = (Q.Q.S.whitney k).core y := by
    change (R.W k).core ((a k).discEquiv ((a k).discEquiv.symm u)) =
      (R.W k).core ((a k).discEquiv ((a k).discEquiv.symm v))
    simpa only [Equiv.apply_symm_apply] using hHit
  refine ⟨Q,hL,k,x,y,prot,hF,hG,hκ,hxy,hit,?_,?_⟩
  · intro hm
    obtain ⟨l,hl⟩ := mem_iUnion.mp hm
    obtain rfl := hκ.allEq l k
    exact hxy (prot.body_own_core_inj _ x y hl hit)
  · intro S1
    exact cdxUltra25_positiveJoint_stage1_collision_forces_parallel S1
      (fun he => hxy (congrArg Prod.snd he)) hit

/-- A selected handoff with both puncture centers at an actual protected
Whitney collision. On this same handoff the native contraction spheres
have fiber clearance, and the first two passes give relative lens fills
outside the body, neck, slab and local-fill obstacles. -/
theorem cdxAstra25_concrete_protected_parallel_S1 (η_fill : ControlRadius) :
    let η := stage4TwoRoundEta_v4 η_fill
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ (Q : P1APreparedStage3Output_v5 η P) (hL : SwarmCliffordModelLiftEq_v5 Q)
      (oc : Sub24OutwardCaps Q hL) (probe : Sub24ForeignBaseProbe Q hL)
      (ε : SwarmV5.SwarmV4CapLabel Q → ℝ) (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q hL)
      (k : Q.Q.S.κ) (x y : ClosedD2) (i j : Fin (S1.C k).g)
      (sph : ∀ l, S24CRound1SphereOne Q hL S1 l ∅),
      Sub24ProtStage3Extra η P Q hL ∧ (∀ n, (Q.Q.S.F' n).core = (witnessDisc n).core) ∧
      (∀ n, (Q.Q.S.G' n).core = (a4WitnessDual n).core) ∧
      Subsingleton Q.Q.S.κ ∧ x ≠ y ∧ (Q.Q.S.whitney k).core x = (Q.Q.S.whitney k).core y ∧
      (Q.Q.S.whitney k).core x ∉ (⋃ l, Q.swarmClosedTorusCarrier l) ∧
      i ≠ j ∧ 2 ≤ (S1.C k).g ∧ 2 ≤ (S1.T k).stage.toThickened.genus ∧
      (S1.C k).u i = x.1 ∧ (S1.C k).u j = y.1 ∧ (S1.isParTorus k i ∨ S1.isParTorus k j) ∧
      (∀ n, 0 < ε n ∧ ε n ≤ 1/4) ∧ (∀ l, ε ⟨l,extra05_capAIdx Q l⟩ ≤ oc.toF3S2.deltaInjA l/2) ∧
      V0Stage1ClearV3_ClosedLoc ε
        (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Q) S1 ∧
      Cdx24P2SphereFibreClear S1 (fun _ => ⋃ l, Set.range (sph l).sphere.core) ∧
      (∃ δ : ℝ, 0 < δ ∧ Disjoint (closedBall ((Q.Q.S.whitney k).core x) δ)
        (⋃ l, Q.swarmClosedTorusCarrier l ∪ range (sph l).sphere.core)) ∧
      ∃ Z : Set Euc4, IsClosed Z ∧ Disjoint Z (extra05_bodyAndNeckSlabObs Q) ∧
        ∃ (C₀ : Sub24Stage0CleanFamily η_fill Q hL oc S1 Z)
          (B : S24CStepBRawCollars η_fill Q hL oc S1 Z C₀)
          (f : B.Idx → Euc 2 → Euc4),
          (∀ n, ContinuousOn (f n) parabLens2D) ∧
          (∀ n p, p ∈ parabLensBdry2D → f n p = B.Φ_col n (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0])) ∧
          (∀ n, Disjoint (f n '' parabLens2D)
            (extra05_bodyAndNeckSlabObs Q ∪ s24cLocalFillUnion S1)) ∧
          (∀ n p, p ∈ parabLens2D →
            let t := shellControlAt a4ShellRadius ((sub24_baseCap0 oc (B.baseIdx n)).disc.core (B.vPos n))
            dist t (shellControlAt a4ShellRadius (f n p)) <
              (3/10 : ℝ) * extra05_r1SlabClearRadius η_fill t) := by
  intro η P
  obtain ⟨Q,hL,k,x,y,hprot,hF,hG,hκ,hne,hhit,hoff,hpar⟩ := cdxAstra25_protected_positive_prepared η
  obtain ⟨oc⟩ := sub24_outwardCaps_uncond Q hL hprot.toFull
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Q hL hprot.toFull
  obtain ⟨ε,hε,hA,S1,hclear,_,_,_,_,sph,_,hsph,_,_,_,_,Z,hZ,hZd,C₀,B,f,hf,hbd,hfree,hdiam,_⟩ :=
    cdx24P2_exists_actual_selectedPass01 hprot oc probe
  obtain ⟨i,j,hi,hj,hp⟩ := hpar S1
  have hdistinct : i ≠ j := fun he => hne (Subtype.ext (hi.symm.trans ((congrArg (S1.C k).u he).trans hj)))
  have hcount : 2 ≤ (S1.C k).g := by
    have hn : i.val ≠ j.val := fun he => hdistinct (Fin.ext he)
    have hi' := i.isLt
    have hj' := j.isLt
    omega
  have hgenus : 2 ≤ (S1.T k).stage.toThickened.genus := by
    rw [(S1.stage1_basis_props k).1]
    exact hcount
  let _ : Subsingleton Q.Q.S.κ := hκ
  have offPole (w : ClosedD2) (m : Fin (S1.C k).g) (hm : (S1.C k).u m = w.1) :
      w ≠ (sph k).x_hit := by
    rintro rfl
    have ht := (sph k).x_hit_ret m
    rw [hm,sub_self,norm_zero] at ht
    exact (not_lt_of_ge ((S1.C k).size_pos (S1.δ k) m).le) ht
  let Zs := ⋃ l, Q.swarmClosedTorusCarrier l ∪ range (sph l).sphere.core
  have zc : IsClosed Zs := isClosed_iUnion_of_finite (fun l =>
    (Q.swarm_closed_torus_carrier_compact l).isClosed.union (isCompact_range (sph l).sphere.core.continuous).isClosed)
  have hz : (Q.Q.S.whitney k).core x ∉ Zs := by
    intro h
    obtain ⟨l,hl⟩ := mem_iUnion.mp h
    rcases hl with htor | ⟨t,ht⟩
    · exact hoff (mem_iUnion.mpr ⟨l,htor⟩)
    have heq : l = k := hκ.allEq l k
    subst l
    have hpole := (sph k).hit_unique t ⟨x,ht.symm⟩
    have hthird := Q.crossGeneric_v4.2 k k k x y (sph k).x_hit
      (fun he => hne (congrArg Prod.snd he)) (fun he => offPole x i hi (congrArg Prod.snd he))
      (fun he => offPole y j hj (congrArg Prod.snd he)) hhit
    rw [hpole] at ht
    exact hthird (ht.symm.trans (sph k).hit_eq)
  obtain ⟨δ,hδ,hroom⟩ := Metric.mem_nhds_iff.mp (zc.isOpen_compl.mem_nhds hz)
  have hball : Disjoint (closedBall ((Q.Q.S.whitney k).core x) (δ/2)) Zs :=
    disjoint_left.mpr (fun _ hw => hroom ((closedBall_subset_ball (half_lt_self hδ)) hw))
  exact ⟨Q,hL,oc,probe,ε,S1,k,x,y,i,j,sph,hprot,hF,hG,hκ,hne,hhit,hoff,hdistinct,hcount,hgenus,hi,hj,hp,hε,hA,
    hclear,hsph,⟨δ/2,half_pos hδ,hball⟩,Z,hZ,hZd,C₀,B,f,hf,hbd,fun n => (hfree n).mono_right subset_union_left,hdiam⟩

#print axioms cdxAstra25_protected_positive_prepared
#print axioms cdxAstra25_concrete_protected_parallel_S1
end Poincare4DModern.Core
