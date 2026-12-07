import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_12_PuncturedBranchStabilization4D

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section CollarBlock
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
  {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}

/-- A closed obstacle missing the whole attaching region leaves a
full-normal puncture block in the outer collar of any punctured base. -/
theorem cdx25p1_punctured_outer_block
    (Q : Extra05ESub25PuncturedBody G x) (Z : Set M)
    (hZ : IsClosed Z) (hDisj : Disjoint (Set.range (extra05E_sub25_parBdry x).map) Z) :
    ∃ (u : Euc 2) (δ : ℝ), 0 < δ ∧ ‖u‖ + δ < 1 ∧
      (∀ j, δ + Q.δ j < ‖u - Q.u j‖) ∧
      Disjoint (Q.C.disc.framing '' {p : StandardHandle | ‖(p.1 : Euc 2) - u‖ ≤ δ}) Z := by
  let S := Q.C.disc.framing ⁻¹' Z
  have hS : IsCompact S := (hZ.preimage Q.C.disc.framing.continuous).isCompact
  have hSlt : ∀ p ∈ S, ‖(p.1 : Euc 2)‖ < 1 := by
    intro p hp
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) ?_
    intro heq
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr heq⟩
    exact Set.disjoint_left.mp hDisj ⟨q, (Q.C.disc.agrees_boundary q).symm⟩ hp
  let B : Set ℝ := insert 0 ((fun p : StandardHandle => ‖(p.1 : Euc 2)‖) '' S ∪
    Set.range fun j : Fin Q.g => ‖Q.u j‖ + Q.δ j)
  have hB : IsCompact B := ( (hS.image (continuous_subtype_val.comp continuous_fst).norm).union
    (Set.finite_range _).isCompact).insert 0
  have hBlt : ∀ t ∈ B, t < 1 := by
    rintro t (ht | (⟨p, hp, rfl⟩ | ⟨j, rfl⟩))
    · simpa using ht ▸ (zero_lt_one : (0:ℝ) < 1)
    · exact hSlt p hp
    · exact Q.hu_in j
  obtain ⟨b, hb, hmax⟩ := hB.exists_isMaxOn ⟨0, Set.mem_insert _ _⟩ continuous_id.continuousOn
  have hb0 : 0 ≤ b := hmax (Set.mem_insert _ _)
  have hb1 := hBlt b hb
  let t : ℝ := (b + 1) / 2
  let δ : ℝ := (1-t) / 2
  have ht0 : 0 < t := by dsimp [t]; linarith
  have ht1 : t < 1 := by dsimp [t]; linarith
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hbt : b < t - δ := by dsimp [t, δ]; linarith
  have htδ : t + δ < 1 := by dsimp [δ]; linarith
  let u : Euc 2 := t • torusBaseE0
  have hun : ‖u‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht0.le, norm_torusBaseE0, mul_one]
  refine ⟨u, δ, hδ0, by rwa [hun], ?_, ?_⟩
  · intro j
    have hj : ‖Q.u j‖ + Q.δ j ≤ b := hmax (Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩))
    have htri := norm_add_le (u - Q.u j) (Q.u j)
    rw [sub_add_cancel, hun] at htri
    linarith
  · rw [Set.disjoint_left]
    rintro y ⟨p, hp, rfl⟩ hy
    have hpb : ‖(p.1 : Euc 2)‖ ≤ b := hmax (Set.mem_insert_of_mem _ (Or.inl ⟨p, hy, rfl⟩))
    have htri := norm_add_le (u - (p.1 : Euc 2)) (p.1 : Euc 2)
    rw [sub_add_cancel, hun, norm_sub_rev u (p.1 : Euc 2)] at htri
    change ‖(p.1 : Euc 2) - u‖ ≤ δ at hp
    linarith

private lemma cdx25p1_target_of_punctured
    {B : Extra05ESub25BodyBranch G x} {Q : Extra05ESub25PuncturedBody G x}
    (h : B = .punctured Q) (hG : B.genus = Q.g) (j : Fin Q.g) :
    B.target (j.cast hG.symm) = Q.target j := by
  subst h
  rfl

private lemma cdx25p1_bA_of_punctured
    {B : Extra05ESub25BodyBranch G x} {Q : Extra05ESub25PuncturedBody G x}
    (h : B = .punctured Q) (hG : B.genus = Q.g) (j : Fin Q.g) :
    B.bA (j.cast hG.symm) = Q.bA j := by
  subst h
  rfl

end CollarBlock

section FinalTest
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
  (hLift : SwarmCliffordModelLiftEq_v5 Qv)
  (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
  (outCaps : Sub24OutwardCaps Qv hLift)
  (probe : Sub24ForeignBaseProbe Qv hLift)
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
  (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
  (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
  (hClear : P1AStage4Stage1Clear ε
    (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
  (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
  (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
  (Sel : Extra05EPunctureSelection G)
  (Body : Extra05ESub25BodyData G)

include hFull probe hε hεA hClear



/-- A punctured A-side branch of any admissible Body already refutes
the unrestricted ChildA factory. Add one more legal puncture near the
fixed attaching collar after thinning the opposite B cap. -/
theorem cdx25p1_childAFactory_no_puncturedA
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hx : x.2.1.isRight = false)
    (Q : Extra05ESub25PuncturedBody G x) (hQ : Body.branch x = .punctured Q) :
    ¬ Extra05ESub25_ChildACapFactory := by
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  let l := r2bChildATargetLabel sep x
  let Z := Set.range (extra05E_sub25_parBdry x).map
  have hZ : IsClosed Z := (isCompact_range (extra05E_sub25_parBdry x).isEmbedding.continuous).isClosed
  obtain ⟨ρ, a, hρ0, hρ1, ha0, ha1, hAvoid⟩ :=
    cdx25p1_exists_half_thin_params (sep.M_B1 l) Z hZ
      (cdx25p1_parallelA_disj_B_halfCollar x hx).symm
      (cdx25p1_parallelA_disj_B_core x).symm
  let D : Cdx25p1BReframe sep := {
    C := fun k => if k = l then (sep.M_B1 k).thinHalfCollar_v5 hρ0 hρ1 ha0 ha1 else sep.M_B1 k
    sub := fun k => by split <;> rename_i h
                       · exact (sep.M_B1 k).thinHalfCollar_range_subset_v5 hρ0 hρ1 ha0 ha1
                       · exact Subset.rfl
    col := fun k p hp => by split
                            · exact (sep.M_B1 k).thinHalfCollar_eq_of_half_v5 hρ0 hρ1 ha0 ha1 p hp
                            · rfl
    core := fun k => by
      by_cases hk : k = l
      · simp only [ite_eq_left hk]
        exact ContinuousMap.ext fun u => (sep.M_B1 k).thinHalfCollar_core_eq_v5 hρ0 hρ1 ha0 ha1 u
      · simp only [ite_eq_right hk]
    coreMap := fun k => by
      by_cases hk : k = l
      · simp only [ite_eq_left hk]
        exact cdx25p1_thinHalfCollar_coreMap (sep.M_B1 k) hρ0 hρ1 ha0 ha1
      · simp only [ite_eq_right hk] }
  let sep' := cdx25p1_reframeSep D
  let G' := cdx25p1_reframeGeneric (G := G) D
  let Body' := cdx25p1_reframeBody D Body
  let Q' := cdx25p1_reframePunctured D Q
  obtain ⟨Sel'⟩ := extra05E_select_punctures_of_generic G'
  have hx' : Body'.branch x = .punctured Q' := by
    change cdx25p1_reframeBranch D (Body.branch x) = _
    rw [hQ]; rfl
  have hD : D.C l = (sep.M_B1 l).thinHalfCollar_v5 hρ0 hρ1 ha0 ha1 := by simp [D]
  let Z' := Set.range (D.C l).disc.framing
  have hZ' : IsClosed Z' := (isCompact_range (D.C l).disc.framing.continuous).isClosed
  have hDisj' : Disjoint (Set.range (extra05E_sub25_parBdry x).map) Z' := by
    change Disjoint Z (Set.range (D.C l).disc.framing)
    rw [hD]; exact hAvoid.symm
  obtain ⟨u, δ, hδ, hu, hsep, hblock⟩ := cdx25p1_punctured_outer_block Q' Z' hZ' hDisj'
  obtain ⟨R, hSub, j₀, hTarget, hBA⟩ := cdx25p1_addPuncture Q' u δ hδ hu hsep
  let B := Extra05ESub25BodyBranch.punctured R
  have hBsub : B.bodyEnv ⊆ (Body'.branch x).bodyEnv := by rw [hx']; exact hSub
  let Body'' := cdx25p1_replaceBranch Body' B hBsub
  have hBx : Body''.branch x = B := Function.update_self x B Body'.branch
  intro hP2
  obtain ⟨A⟩ := hP2 η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep' G' Sel' Body''
  have hgen : (Body''.branch x).genus = R.g := by rw [hBx]; rfl
  let j := j₀.cast hgen.symm
  have htgt : (Body''.branch x).target j = x :=
    (cdx25p1_target_of_punctured hBx hgen j₀).trans hTarget
  have hbA : (Body''.branch x).bA j = R.bA j₀ :=
    cdx25p1_bA_of_punctured hBx hgen j₀
  let p := cdx25p1_zeroAtt ⟨torusBaseE0, mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
  have hmem : ((Body''.branch x).bA j).map p ∈
      (if ((Body''.branch x).target j).2.1.isRight then
        Set.range (sep'.M_A1 (r2bChildATargetLabel sep' ((Body''.branch x).target j))).disc.framing
      else Set.range (sep'.M_B1 (r2bChildATargetLabel sep' ((Body''.branch x).target j))).disc.framing) :=
    A.hSub_Mcap x j ⟨p.1, (A.CA x j).disc.agrees_boundary p⟩
  rw [htgt, hx, hbA] at hmem
  change (R.bA j₀).map p ∈ Z' at hmem
  exact Set.disjoint_left.mp hblock (hBA ⟨p, rfl⟩) hmem

include Body

/-- The exact ChildA factory is incompatible with ANY admissible Body
having an A-side parallel branch, independently of its genus. -/
theorem cdx25p1_childAFactory_no_A_branch
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hx : x.2.1.isRight = false) :
    ¬ Extra05ESub25_ChildACapFactory := by
  cases h : Body.branch x with
  | embedded E => exact cdx25p1_childAFactory_no_embeddedA Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Body x hx E h
  | punctured Q => exact cdx25p1_childAFactory_no_puncturedA Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Body x hx Q h

/-- Every parallel torus has an A-side branch. Thus P2 forces the
entire parallel-branch index to be empty at every admitted Body input. -/
theorem cdx25p1_childAFactory_forces_noPar
    (hP2 : Extra05ESub25_ChildACapFactory) :
    IsEmpty (SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) := by
  refine ⟨fun y => ?_⟩
  let x := s2bBranchOfTor sep.hG_eq (s2bParBranchTorusIdx y) false
  have hx : x.2.1.isRight = false := s2bBranchOfTor_isRight _ _ _
  exact (cdx25p1_childAFactory_no_A_branch Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Body x hx) hP2

end FinalTest
#print axioms cdx25p1_punctured_outer_block
#print axioms cdx25p1_childAFactory_no_puncturedA
#print axioms cdx25p1_childAFactory_no_A_branch
#print axioms cdx25p1_childAFactory_forces_noPar
end Poincare4DModern.Core
