import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildALead_04_UpstreamPositiveGenusAudit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02A_TightSelectedCarrier4D

/-! The raw parallel and base caps form a literal separated family as soon
as the base cores are collectively embedded and the two families are disjoint.
The output retains the full raw framings, including the prescribed collar. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private childALead04_capA0_core_disj_parTorus childALead04_preSlab2_le_r1Whit
  childALead04_capBdy_subset_bodyPunc childALead04_hasControlDiameter_mono_rad from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildALead_04_UpstreamPositiveGenusAudit4D
open private sub24_p_torusBasisCore_mem_punctured from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_05D2_StepFParam4D

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  (outCaps : Sub24OutwardCaps Qv hLift)
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
  (hClear_car : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
  (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
  (hB_A : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
    ((S1.T k).stage.toThickened.basisA (j.cast (hG_eq k).symm)).map p =
      (S1.t k).torusMap j (torusBasisAMap p))
  (hB_B : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
    ((S1.T k).stage.toThickened.basisB (j.cast (hG_eq k).symm)).map p =
      (S1.t k).torusMap j (torusBasisBMap p))
  (baseInj : Injective (fun z : Sub24BaseCapIdx Qv × ClosedD2 => (sub24_baseCap0 outCaps z.1).disc.core z.2))
  (separate : ∀ (c : Sub24ParCapIdx S1) (a : Sub24BaseCapIdx Qv),
    Disjoint (range (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B c).disc.core)
      (range (sub24_baseCap0 outCaps a).disc.core))

include hClear_car baseInj separate in
def cdxAstra25_literalSeparator : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1 := by
  let M_A1 := outCaps.toF3S2.clean.capA
  let M_B1 := outCaps.toF3S2.clean.capB
  have hM0_clear_stage1Tor : ∀ (α : Sub24BaseCapIdx Qv) (l : Qv.Q.S.κ) (j : Fin (S1.C l).g),
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (Set.range (sub24_baseCap0 outCaps α).disc.core) := by
    intro α l j
    have hCoreSub : Set.range (sub24_baseCap0 outCaps α).disc.core ⊆ outCaps.toF3S2.clean.carrierUnion :=
      (sub24_baseCap0 outCaps α).disc.range_core_subset.trans (s24c_baseCap0_sub_carrier outCaps α)
    have hEx := hClear_car.2.2.2.1 l j
    cases hk : S1.kind l j with
    | localFill =>
      rw [hk] at hEx
      exact hEx.2.mono_right (hCoreSub.trans (Set.subset_union_left.trans Set.subset_union_left))
    | parallelTorus m sgn α' ρ' hα' hρ0' hρ' _ _ =>
      rw [hk] at hEx
      rcases hEx with ⟨K_n, -, hsub, hKn_disj⟩
      have hpar : S1.isParTorus l j := by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]
      have hpb := hClear_car.1 ⟨l, j, hpar⟩
      obtain ⟨-, -, hα_eq, hρ_eq⟩ := S1.parTorus_eq_of_kind l j hk hpar
      have hα0 : 0 < α' := by rw [← hα_eq]; exact hpb.1
      have hα200 : α' ≤ 1 / 200 := by rw [← hα_eq]; exact hpb.2.1
      have hρ8 : ρ' ≤ α' / 8 := by rw [← hρ_eq, ← hα_eq]; exact hpb.2.2.1
      refine Disjoint.mono_left hsub (Disjoint.union_left
        (hKn_disj.mono_right (hCoreSub.trans (Set.subset_union_left.trans Set.subset_union_left))) ?_)
      rcases α with ⟨k, b⟩
      cases b
      · exact (childALead04_capA0_core_disj_parTorus outCaps k m sgn hα0 hα200 hρ0' hρ8).symm
      · exact (outCaps.toF3S2.validB.hCoreDisjPar k m sgn hα0 hα200 hρ0' hρ8).symm
  have hValidMB1 : V0ValidCapBV2 Qv hLift (extra05_r1WhitRadius η_fill) M_B1 := {
    hCollar := outCaps.toF3S2.validB.hCollar
    hSmall := fun k =>
      childALead04_hasControlDiameter_mono_rad (childALead04_preSlab2_le_r1Whit η_fill)
        (outCaps.capB_small_preSlab2 k)
    hOuterCollarCore := outCaps.toF3S2.validB.hOuterCollarCore
    hWhitneyCore := outCaps.toF3S2.validB.hWhitneyCore
    hInner_clear_neckSlab := outCaps.toF3S2.validB.hInner_clear_neckSlab
    hCoreDisjPar := outCaps.toF3S2.validB.hCoreDisjPar
  }

  let par := sub24_parCap0 outCaps S1 hG_eq hB_A hB_B
  have clear := sub24_parCap0_clearances outCaps S1 hClear_car hG_eq hB_A hB_B
  have coreOpen (c : Sub24ParCapIdx S1) :
      (par c).disc.core '' {u : ClosedD2 | u.1 ∈ OpenD2} ⊆
        (par c).disc.framing '' {p : StandardHandle | p.1.1 ∈ OpenD2} := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨(u,⟨0,mem_closedBall_self zero_le_one⟩),hu,rfl⟩
  have parDual (m : Qv.Q.S.κ) (c : Sub24ParCapIdx S1) :
      Disjoint (range (par c).disc.core)
        (range (M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (M_B1 m)) := by
    rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (M_B1 m) (outCaps.toF3S2.validB.hCollar m)]
    refine (separate c (m,false)).union_right (Disjoint.union_right ?_
      ((separate c (m,true)).mono_right (image_subset_range _ _)))
    rw [Set.disjoint_left]
    rintro _ ⟨u,rfl⟩ hit
    by_cases hu : u.1 ∈ OpenD2
    · exact disjoint_left.mp (clear c).2.2.2.1 (coreOpen c ⟨u,hu,rfl⟩)
        (Or.inr (mem_iUnion.mpr ⟨m,hit⟩))
    have hu1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
      (le_of_not_gt (fun h => hu (mem_ball_zero_iff.mpr h)))
    let pa : attachingRegion := ⟨(u,⟨0,mem_closedBall_self zero_le_one⟩),mem_sphere_zero_iff_norm.mpr hu1⟩
    have hb : (par c).disc.core u = (sub24_parCapBdry S1 hG_eq c).map pa := (par c).disc.agrees_boundary pa
    rw [hb] at hit
    apply disjoint_left.mp (hClear_car.2.1 m c.1.1 c.1.2.1) _ hit
    cases h : c.2
    · simp only [sub24_parCapBdry,h,Bool.false_eq_true,↓reduceIte]
      rw [hB_A]
      exact ⟨torusBasisAMap pa,(sub24_p_torusBasisCore_mem_punctured u hu1).1,rfl⟩
    · simp only [sub24_parCapBdry,h,↓reduceIte]
      rw [hB_B]
      exact ⟨torusBasisBMap pa,(sub24_p_torusBasisCore_mem_punctured u hu1).2,rfl⟩
  have onlyBase (k m : Qv.Q.S.κ) (b : Bool) (u v : ClosedD2)
      (e : (if b then (M_B1 k).disc.core else (M_A1 k).disc.core) u = (M_B1 m).disc.core v) :
      ((k,b),u) = ((m,true),v) := by
    apply baseInj
    cases b <;> exact e
  exact {
    hG_eq := hG_eq
    M_A1 := M_A1
    M_B1 := M_B1
    validMB1 := hValidMB1
    hMA1_collar := fun _ _ _ => rfl
    hMA1_small := fun k =>
      childALead04_hasControlDiameter_mono_rad (childALead04_preSlab2_le_r1Whit η_fill)
        (outCaps.capA_small_preSlab2 k)
    hMA1_outerCollar := fun k l =>
      (outCaps.toF3S2.clean.capA_disj_collar k l).mono_left (M_A1 k).disc.range_core_subset
    hMA1_whitney := fun k l =>
      (outCaps.toF3S2.clean.capA_disj_whitney k l).mono_left (M_A1 k).disc.range_core_subset
    hMA1_inner_clear_neckSlab := fun k m =>
      (outCaps.capA_core_disj_exactNeckAndSlab k m).mono_left (Set.image_subset_range _ _)
    hMA1_inner_clear_capBdy := fun k m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ h
      exact Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps (k, false) m)
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
          mem_ball_zero_iff.mpr (hu.trans (by norm_num : (1 / 2 : ℝ) < 1)), rfl⟩
        (childALead04_capBdy_subset_bodyPunc Qv m h)
    hMA1_finDP := outCaps.capA_finDP
    hMB1_inner_clear_crescent := fun k m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ h
      exact Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps (k, true) m)
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
          mem_ball_zero_iff.mpr (hu.trans (by norm_num : (1 / 2 : ℝ) < 1)), rfl⟩
        (extra05E_crescent_sub_body_union_punc Qv hLift m h)
    hMB1_inner_clear_capBdy := fun k m => by
      rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ h
      exact Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps (k, true) m)
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
          mem_ball_zero_iff.mpr (hu.trans (by norm_num : (1 / 2 : ℝ) < 1)), rfl⟩
        (childALead04_capBdy_subset_bodyPunc Qv m h)
    hM1_clear_stage1Tor := fun k l j => by
      rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k (M_B1 k) (outCaps.toF3S2.validB.hCollar k)]
      refine Disjoint.union_right (hM0_clear_stage1Tor (k, false) l j)
        (Disjoint.union_right (hClear_car.2.1 k l j)
          ((hM0_clear_stage1Tor (k, true) l j).mono_right (Set.image_subset_range _ _)))
    hM1_clear_retBase := fun k l =>
      Disjoint.union_right
        ((hClear_car.2.2.2.2.1 l).mono_right
          ((M_A1 k).disc.range_core_subset.trans (s24c_baseCap0_sub_carrier outCaps (k, false))))
        ((hClear_car.2.2.2.2.1 l).mono_right
          ((M_B1 k).disc.range_core_subset.trans (s24c_baseCap0_sub_carrier outCaps (k, true))))
    hM1_clear_localFill_closed := fun k l j hnot => by
      have hEx := hClear_car.2.2.2.1 l j
      cases hk : S1.kind l j with
      | parallelTorus =>
        exact False.elim (hnot (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk]))
      | localFill =>
        rw [hk] at hEx
        rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k (M_B1 k) (outCaps.toF3S2.validB.hCollar k)]
        refine Disjoint.union_right ?_ (Disjoint.union_right ?_ ?_)
        · exact hEx.1.mono_right
            (((M_A1 k).disc.range_core_subset.trans (s24c_baseCap0_sub_carrier outCaps (k, false))).trans
              (Set.subset_union_left.trans Set.subset_union_left))
        · exact hEx.1.mono_right
            ((Set.subset_iUnion (fun m => SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) k).trans
              (Set.subset_union_right.trans Set.subset_union_left))
        · exact hEx.1.mono_right
            (((Set.image_subset_range _ _).trans
              ((M_B1 k).disc.range_core_subset.trans (s24c_baseCap0_sub_carrier outCaps (k, true)))).trans
              (Set.subset_union_left.trans Set.subset_union_left))
    hM1_hit_inner := fun k m b u v h e => (h (onlyBase k m b u v e)).elim
    hM1_hit_transv := fun k m b u v h e => (h (onlyBase k m b u v e)).elim
    C_parA := fun k j h => par (⟨k,j.cast (hG_eq k),h⟩,false)
    C_parB := fun k j h => par (⟨k,j.cast (hG_eq k),h⟩,true)
    hCpar_collar := fun k j h p _ =>
      ⟨congrArg (fun f => f p) (sub24_parCap0_framing_eq outCaps S1 hG_eq hB_A hB_B (⟨k,j.cast (hG_eq k),h⟩,false)),
       congrArg (fun f => f p) (sub24_parCap0_framing_eq outCaps S1 hG_eq hB_A hB_B (⟨k,j.cast (hG_eq k),h⟩,true))⟩
    hCpar_small := fun k j h =>
      ⟨childALead04_hasControlDiameter_mono_rad (childALead04_preSlab2_le_r1Whit η_fill) (clear (⟨k,j.cast (hG_eq k),h⟩,false)).1,
       childALead04_hasControlDiameter_mono_rad (childALead04_preSlab2_le_r1Whit η_fill) (clear (⟨k,j.cast (hG_eq k),h⟩,true)).1⟩
    hCpar_disj_M1 := fun m k j h =>
      ⟨parDual m (⟨k,j.cast (hG_eq k),h⟩,false),parDual m (⟨k,j.cast (hG_eq k),h⟩,true)⟩
    hCpar_open_disj_ownStage1 := fun k j h => by
      exact ⟨((clear (⟨k,j.cast (hG_eq k),h⟩,false)).2.1 k).mono_left (coreOpen _),
        ((clear (⟨k,j.cast (hG_eq k),h⟩,true)).2.1 k).mono_left (coreOpen _)⟩
    hCpar_clear_ext := fun k j h => by
      exact ⟨(clear (⟨k,j.cast (hG_eq k),h⟩,false)).2.2.1.mono_left (par _).disc.range_core_subset,
        (clear (⟨k,j.cast (hG_eq k),h⟩,true)).2.2.1.mono_left (par _).disc.range_core_subset⟩
    hCpar_open_clear_v0Stage4Obs := fun k j h => by
      exact ⟨(clear (⟨k,j.cast (hG_eq k),h⟩,false)).2.2.2.2.1.mono_left (coreOpen _),
        (clear (⟨k,j.cast (hG_eq k),h⟩,true)).2.2.2.2.1.mono_left (coreOpen _)⟩
    hCpar_open_clear_crescent := fun m k j h => by
      exact ⟨((clear (⟨k,j.cast (hG_eq k),h⟩,false)).2.2.2.2.2 m).mono_left (coreOpen _),
        ((clear (⟨k,j.cast (hG_eq k),h⟩,true)).2.2.2.2.2 m).mono_left (coreOpen _)⟩
    Z_fill_sep := ∅
    hZfill_closed := isClosed_empty
    hZfill_disj := by simp
    hM1_pair := fun k m b => by
      let S := {p : ClosedD2 × ClosedD2 | ((k,b),p.1) ≠ ((m,true),p.2) ∧
        (if b then (M_B1 k).disc.core else (M_A1 k).disc.core) p.1 = (M_B1 m).disc.core p.2}
      have no (p : S) : False := p.2.1 (onlyBase k m b _ _ p.2.2)
      refine ⟨{
        finite := (Set.finite_empty).subset (fun p h => (no ⟨p,h⟩).elim)
        inv := fun p => (no p).elim
        involutive := fun p => (no p).elim
        no_fixed := fun p => (no p).elim
        sign_abs := fun p => (no p).elim
        opposite := fun p => (no p).elim
        hit := fun p => p.2.2
        fill := fun p => (no p).elim
      },fun p => (no p).elim⟩
  }

private def labelPar (x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq) : Sub24ParCapIdx S1 :=
  (⟨x.1, (Sum.elim id id x.2.1).cast (hG_eq x.1), x.2.2⟩,x.2.1.isRight)

private def parLabel (c : Sub24ParCapIdx S1) : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq :=
  match c with
  | (⟨k,⟨j,h⟩⟩,false) => ⟨k,⟨Sum.inl (j.cast (hG_eq k).symm),h⟩⟩
  | (⟨k,⟨j,h⟩⟩,true) => ⟨k,⟨Sum.inr (j.cast (hG_eq k).symm),h⟩⟩

include hClear_car in
/-- Use a collectively embedded raw cap family on the selected Stage-1
handoff as the separated family. Each parallel cap keeps its entire core. -/
theorem cdxAstra25_literal_joint_sep
    (joint : Injective (fun p : SwarmV5.SwarmCombinedCapIdx S1 × ClosedD2 =>
      Sum.elim (fun c => (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B c).disc.core)
        (fun a => (sub24_baseCap0 outCaps a).disc.core) p.1 p.2)) :
    ∃ sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
      CdxUltra25BInitialBCores sep ∧
      (Injective (fun p : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq × ClosedD2 =>
        (s2bInitCap sep p.1).disc.core p.2)) ∧
      sep.M_A1 = outCaps.toF3S2.clean.capA ∧ sep.M_B1 = outCaps.toF3S2.clean.capB := by
  have hbase : Injective (fun p : Sub24BaseCapIdx Qv × ClosedD2 => (sub24_baseCap0 outCaps p.1).disc.core p.2) := by
    rintro ⟨a,u⟩ ⟨b,v⟩ hit
    have h : (Sum.inr a,u) = (Sum.inr b,v) := joint hit
    exact Prod.ext (Sum.inr.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have hdis (c : Sub24ParCapIdx S1) (a : Sub24BaseCapIdx Qv) :
      Disjoint (range (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B c).disc.core)
        (range (sub24_baseCap0 outCaps a).disc.core) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u,rfl⟩ ⟨v,h⟩
    have e : (Sum.inr a,v) = (Sum.inl c,u) := joint h
    have hbad := (Prod.mk.inj e).1
    cases hbad
  let sep := cdxAstra25_literalSeparator outCaps S1 hClear_car hG_eq hB_A hB_B hbase hdis
  have left : LeftInverse (parLabel S1 hG_eq) (labelPar S1 hG_eq) := by
    rintro ⟨k,⟨j|j,h⟩⟩ <;> rfl
  have eval (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u : ClosedD2) :
      (s2bInitCap sep x).disc.core u =
        (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (labelPar S1 hG_eq x)).disc.core u := by
    rcases x with ⟨k,⟨j|j,h⟩⟩ <;> rfl
  have inj : Injective (fun p : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq × ClosedD2 =>
      (s2bInitCap sep p.1).disc.core p.2) := by
    rintro ⟨x,u⟩ ⟨y,v⟩ hit
    have e : (Sum.inl (labelPar S1 hG_eq x),u) = (Sum.inl (labelPar S1 hG_eq y),v) :=
      joint ((eval x u).symm.trans (hit.trans (eval y v)))
    exact Prod.ext (left.injective (Sum.inl.inj (Prod.mk.inj e).1)) (Prod.mk.inj e).2
  refine ⟨sep,?_,inj,rfl,rfl⟩
  intro x y u v _ _ hit
  apply inj
  rcases x with ⟨k,⟨j|j,h⟩⟩ <;> rcases y with ⟨l,⟨n|n,t⟩⟩ <;> exact hit

#print axioms cdxAstra25_literalSeparator
#print axioms cdxAstra25_literal_joint_sep
end Poincare4DModern.Core
