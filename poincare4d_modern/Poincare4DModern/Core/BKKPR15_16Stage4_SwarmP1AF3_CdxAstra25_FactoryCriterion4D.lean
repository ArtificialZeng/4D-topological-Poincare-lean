import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_03C_InnerCandidateFactory4D

/-! A fixed separator admits the six inner tests exactly when a separator
with the same base caps and filling set has disjoint embedded initial B
cores. All separators at one input already share the full outer B framing.
This also identifies the quantifier needed for a factory counterexample. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r
    (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  (sep R : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)

private theorem outer_frame_eq (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hx : x.2.1.isRight = true) (p : StandardHandle) (hp : (1/2 : ℝ) ≤ ‖(p.1 : Euc 2)‖) :
    (extra05E_sub25_initCap R x).disc.framing p =
      (extra05E_sub25_initCap sep x).disc.framing p := by
  rcases x with ⟨k,⟨j|j,h⟩⟩
  · simp at hx
  · exact ((R.hCpar_collar k j h p hp).2).trans (sep.hCpar_collar k j h p hp).2.symm

/-- Transfer initial cores across legal separators. Inclusion of the actual
forbidden sets suffices, even when the two base-cap framings differ. -/
theorem cdxAstra25_innerCandidate_of_obstacle_inclusion
    (hZ : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      x.2.1.isRight = true → extra05E_sub25_Zcore sep x ⊆ extra05E_sub25_Zcore R x)
    (hinj : CdxUltra25BInitialBCores R) : CdxUltra25BInnerCandidateGeom sep := by
  refine ⟨extra05E_sub25_initCap R, fun x p hx hp => outer_frame_eq sep R x hx p hp,
    ?_, ?_, ?_, fun x y u v hx hy _ _ he => hinj x y u v hx hy he, ?_⟩
  · rintro ⟨k,⟨j|j,h⟩⟩ hx
    · simp at hx
    · exact (R.hCpar_small k j h).2
  · rintro ⟨k,⟨j|j,h⟩⟩ u hx hu
    · simp at hx
    · have hopen : (u : Euc 2) ∈ OpenD2 := mem_ball_zero_iff.mpr (by linarith)
      rintro ((hT | hObs) | hCresc)
      · obtain ⟨l,hl⟩ := mem_iUnion.mp hT
        by_cases hlk : l = k
        · subst l
          exact Set.disjoint_left.mp (R.hCpar_open_disj_ownStage1 k j h).2 ⟨u,hopen,rfl⟩ hl
        · exact Set.disjoint_left.mp (R.hCpar_clear_ext k j h).2 ⟨u,rfl⟩
            (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l,hlk⟩,hl⟩)))
      · exact Set.disjoint_left.mp (R.hCpar_open_clear_v0Stage4Obs k j h).2 ⟨u,hopen,rfl⟩ hObs
      · obtain ⟨m,hm⟩ := mem_iUnion.mp hCresc
        exact Set.disjoint_left.mp (R.hCpar_open_clear_crescent m k j h).2 ⟨u,hopen,rfl⟩ hm
  · intro x u hx _ hbad
    have hmem := hZ x hx hbad
    rcases x with ⟨k,⟨j|j,h⟩⟩
    · simp at hx
    · rcases hmem with hext | hM
      · exact Set.disjoint_left.mp (R.hCpar_clear_ext k j h).2 ⟨u,rfl⟩ hext
      · obtain ⟨m,hm⟩ := mem_iUnion.mp hM
        exact Set.disjoint_left.mp (R.hCpar_disj_M1 m k j h).2 ⟨u,rfl⟩ hm
  · intro x y u v hx hy hu hv he
    have he' : (extra05E_sub25_initCap R y).disc.core v =
        (extra05E_sub25_initCap sep y).disc.core v :=
      outer_frame_eq sep R y hy (v, ⟨0,mem_closedBall_self zero_le_one⟩) hv
    have huv : u = v := congrArg Prod.snd (hinj x y u v hx hy (he.trans he'.symm))
    exact (not_lt_of_ge hv) (huv ▸ hu)

theorem cdxAstra25_innerCandidate_iff_base_preserving_separator
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift) :
    CdxUltra25BInnerCandidateGeom sep ↔
      ∃ R : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1,
        R.M_A1 = sep.M_A1 ∧ R.M_B1 = sep.M_B1 ∧ R.Z_fill_sep = sep.Z_fill_sep ∧
        CdxUltra25BInitialBCores R := by
  constructor
  · rintro ⟨C,hCol,hSmall,hOpen,hCore,hII,hIO⟩
    let R := cdxUltra25B_relative_replaceB sep C hCol hSmall hOpen hCore
    have hr (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hx : x.2.1.isRight = true) :
        extra05E_sub25_initCap R x = C x := by
      rcases x with ⟨k,⟨j|j,h⟩⟩
      · simp at hx
      · rfl
    refine ⟨R,rfl,rfl,rfl,(caseASep_initB_core_inj_iff_inner (sep := R)
      hFull.cornerChart_imgBall_pairwise_disjoint).mpr ⟨?_,?_⟩⟩
    · intro x y u v hx hy hu hv he
      rw [hr x hx,hr y hy] at he
      exact hII x y u v hx hy hu hv he
    · intro x y u v hx hy hu hv he
      have he' : (extra05E_sub25_initCap R y).disc.core v =
          (extra05E_sub25_initCap sep y).disc.core v :=
        outer_frame_eq sep R y hy (v, ⟨0,mem_closedBall_self zero_le_one⟩) hv
      rw [hr x hx] at he
      exact hIO x y u v hx hy hu hv (he.trans he')
  · rintro ⟨R,hA,hB,_,hi⟩
    apply cdxAstra25_innerCandidate_of_obstacle_inclusion sep R _ hi
    intro x _
    simp only [extra05E_sub25_Zcore,hA,hB,Subset.rfl]

end

/-- For the existential factory one may select the final injective separator directly. -/
theorem cdxAstra25_factory_iff_injective_separator_choice :
    CdxUltra25BInnerCandidateFactory ↔
      CdxUltra25BPostSeparationChoice CdxUltra25BInitialBCoresPred := by
  constructor
  · intro h η_fill M _ _ _ _ r K ι P Qv hLift hFull oc S1 hSep
    obtain ⟨sep,hC⟩ := h η_fill Qv hLift hFull oc S1 hSep
    obtain ⟨R,_,_,_,hi⟩ := (cdxAstra25_innerCandidate_iff_base_preserving_separator sep hFull).mp hC
    exact ⟨R,hi⟩
  · intro h η_fill M _ _ _ _ r K ι P Qv hLift hFull oc S1 hSep
    obtain ⟨R,hi⟩ := h η_fill Qv hLift hFull oc S1 hSep
    exact ⟨R,cdxAstra25_innerCandidate_of_obstacle_inclusion R R (fun _ _ => Subset.rfl) hi⟩

#print axioms cdxAstra25_innerCandidate_of_obstacle_inclusion
#print axioms cdxAstra25_innerCandidate_iff_base_preserving_separator
#print axioms cdxAstra25_factory_iff_injective_separator_choice
end Poincare4DModern.Core
