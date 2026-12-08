import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PreparedStage1Choice4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_LiteralSeparator4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EuclideanCleanPrepared4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SingleActiveHandle4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_03C_InnerCandidateFactory4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_05_RawCarrierExit4D

/-! On the Euclidean two-disc input the original parallel caps give a frozen
round-one witness. On the very same selected separator, inserting a kink into
one parallel A cap yields a positive-genus Case-A body with full ChildA data
and framed meridian ends. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private theorem candidate_of_embedded
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η)) K ι}
    {Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P} {L : SwarmCliffordModelLiftEq_v5 Q}
    {oc : Sub24OutwardCaps Q L} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q L}
    (sep : Extra05Round1SeparatedCapsV2 η Q L oc S1)
    (clean : Injective (fun z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq × ClosedD2 =>
      (s2bInitCap sep z.1).disc.core z.2)) : CdxUltra25BInnerCandidateGeom sep := by
  obtain ⟨G,eqC⟩ := cdxUltra25_initial_generic_of_joint_inj (sep := sep) clean
  refine ⟨extra05E_sub25_initCap sep,fun _ _ _ _ => rfl,?_,?_,?_,?_,?_⟩
  · rintro ⟨k,⟨j|j,h⟩⟩ hB
    · cases hB
    · exact (sep.hCpar_small k j h).2
  · intro x u _ hu
    rw [← eqC]
    exact G.open_disj x u (mem_ball_zero_iff.mpr (by linarith))
  · intro x u _ _
    rw [← eqC]
    exact disjoint_left.mp (G.core_disj x) ⟨u,rfl⟩
  · exact fun x y u v _ _ _ _ hit => clean (a₁ := (x,u)) (a₂ := (y,v)) hit
  · intro x y u v _ _ hu hv hit
    have e := congrArg Prod.snd (clean (a₁ := (x,u)) (a₂ := (y,v)) hit)
    exact (not_lt_of_ge hv) (e ▸ hu)

/-- An actual positive-genus Case-A family at any requested control scale.
The protected input contains a transverse Whitney self-hit; that hit forces
the presence of a parallel handle on the selected Stage-1 handoff. -/
theorem cdxAstra25_euclidean_positive_caseA_same_separator (η : ControlRadius) :
    let P := a4WitnessDETInput (p1aPieceInputRadius (stage4TwoRoundEta_v4 η))
    ∃ (Q : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η) P) (L : SwarmCliffordModelLiftEq_v5 Q)
      (oc : Sub24OutwardCaps Q L) (probe : Sub24ForeignBaseProbe Q L)
      (ε : SwarmV5.SwarmV4CapLabel Q → ℝ) (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Q L)
      (sep : Extra05Round1SeparatedCapsV2 η Q L oc S1) (k : Q.Q.S.κ)
      (j : Fin (S1.C k).g) (hp : S1.isParTorus k j),
      Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η) P Q L ∧
      (∀ i, (Q.Q.S.F' i).core = (witnessDisc i).core) ∧
      (∀ i, (Q.Q.S.G' i).core = (a4WitnessDual i).core) ∧ Subsingleton Q.Q.S.κ ∧
      (∃ u v : ClosedD2, u ≠ v ∧ (Q.Q.S.whitney k).core u = (Q.Q.S.whitney k).core v ∧
        (Q.Q.S.whitney k).core u ∉ ⋃ l, Q.swarmClosedTorusCarrier l) ∧
      (∀ i, 0 < ε i ∧ ε i ≤ 1/4) ∧
      (∀ l, ε ⟨l,extra05_capAIdx Q l⟩ ≤ oc.toF3S2.deltaInjA l / 2) ∧
      V0Stage1ClearV3_ClosedLoc ε
        (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Q) S1 ∧
      sep.M_A1 = oc.toF3S2.clean.capA ∧ sep.M_B1 = oc.toF3S2.clean.capB ∧
      (Injective (fun z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq × ClosedD2 =>
        (s2bInitCap sep z.1).disc.core z.2)) ∧ CdxUltra25BInnerCandidateGeom sep ∧
      (let t := j.cast (sep.hG_eq k).symm
       ∃ u : ClosedD2, ‖u.1‖ < 1/2 ∧
         (sep.C_parB k t (by simpa [t] using hp)).disc.core u ∉
           range (cdxUltra25B_rawModel (Qv := Q) (S1.parTorusLabel k j hp))) ∧
      Nonempty (CdxAstra25SingleActiveHandle sep hp) ∧
      ∃ S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η),
        Nonempty (V0Round1WitnessV3 η Q L S1 S2) := by
  intro P
  obtain ⟨Q,L,k,u,v,prot,embedded,first,dual,single,ne,hit,off,force⟩ :=
    cdxAstra25_euclidean_embedded_caps_forced_parallel (stage4TwoRoundEta_v4 η)
  let _ := single
  obtain ⟨oc⟩ := sub24_outwardCaps_uncond Q L prot.toFull
  obtain ⟨probe⟩ := sub24_exists_foreignBaseProbe Q L prot.toFull
  obtain ⟨ε,S1,bounds,smallA,clear,joint⟩ :=
    cdxAstra25_select_embedded_parallel_stage1 prot.toFull embedded oc probe
  choose hg hT ha hb using S1.stage1_basis_props
  have clearCar : P1AStage4Stage1Clear ε oc.toF3S2.clean.carrierUnion S1 :=
    extra05E_stage1Clear_mono_Z (Set.subset_union_left.trans Set.subset_union_left) clear.1.1
  obtain ⟨sep,_,initial,baseA,baseB⟩ := cdxAstra25_literal_joint_sep oc S1 clearCar hg ha hb (joint hg ha hb)
  obtain ⟨i₀,i₁,_,_,onePar⟩ := force S1
  obtain ⟨j,hp⟩ : ∃ j : Fin (S1.C k).g, S1.isParTorus k j := by
    rcases onePar with h | h
    · exact ⟨i₀,h⟩
    · exact ⟨i₁,h⟩
  let t := j.cast (sep.hG_eq k).symm
  have ht : S1.isParTorus k (t.cast (sep.hG_eq k)) := by simpa [t] using hp
  have escape := cdxUltra25B_parallelB_inner_exits_rawCarrier (sep := sep) k t ht
  exact ⟨Q,L,oc,probe,ε,S1,sep,k,j,hp,prot,first,dual,single,⟨u,v,ne,hit,off⟩,bounds,smallA,
    clear,baseA,baseB,initial,candidate_of_embedded sep initial,(by simpa [t] using escape),
    cdxAstra25_single_active_handle_of_embedded prot.toFull initial hp probe bounds smallA clear,
    cdxUltra25_round1_of_initial_joint_inj (sep := sep) prot.toFull probe clear.1 initial⟩

#print axioms cdxAstra25_euclidean_positive_caseA_same_separator
end Poincare4DModern.Core
