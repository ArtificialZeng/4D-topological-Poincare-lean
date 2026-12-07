import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_09_OppositeCapReframe4D

/-!
# The universal ChildA factory is incompatible with an embedded A-side branch

Reframe its opposite B cap, keeping the prescribed core and half collar
exactly fixed, and reuse the existing global Body. The new admitted input
violates the full-carrier consequence of universal ChildA.
-/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ReframeBody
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



def cdx25p1_reframeGeneric (D : Cdx25p1BReframe sep) :
    Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := (cdx25p1_reframeSep D).hG_eq))
      (extra05E_sub25_initCap (cdx25p1_reframeSep D)) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore (cdx25p1_reframeSep D)) where
  C := G.C
  r_col := G.r_col
  hr_col := G.hr_col
  sub := by
    rintro ⟨k, ⟨j | j, hj⟩⟩
    · exact G.sub ⟨k, ⟨Sum.inl j, hj⟩⟩
    · exact G.sub ⟨k, ⟨Sum.inr j, hj⟩⟩
  collar := by
    rintro ⟨k, ⟨j | j, hj⟩⟩ p hp
    · exact G.collar ⟨k, ⟨Sum.inl j, hj⟩⟩ p hp
    · exact G.collar ⟨k, ⟨Sum.inr j, hj⟩⟩ p hp
  open_disj := G.open_disj
  self_tr := G.self_tr
  pair_tr := G.pair_tr
  no_triple := G.no_triple
  self_fin := G.self_fin
  pair_fin := G.pair_fin
  hit_lt_rcol_self := G.hit_lt_rcol_self
  hit_lt_rcol_pair := G.hit_lt_rcol_pair
  lf := G.lf
  enum := G.enum
  enum_inj := G.enum_inj
  core_disj := fun x => by
    unfold extra05E_sub25_Zcore
    change Disjoint (Set.range (G.C x).disc.core) (SwarmV5Close.v5cStage1ExtObstacle S1 x.1 ∪
      ⋃ m, Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (D.C m))
    simp_rw [cdx25p1_reframe_exactCore D]
    exact G.core_disj x

/-- Transport an embedded branch through the exact B-cap reframe. -/
def cdx25p1_reframeEmbedded (D : Cdx25p1BReframe sep) (E : Extra05ESub25EmbeddedBody G x) :
    Extra05ESub25EmbeddedBody (cdx25p1_reframeGeneric (G := G) D) x where
  C := E.C
  hInj := E.hInj
  hSub_G := E.hSub_G
  hOpen_lower := E.hOpen_lower
  hOpen_obs := E.hOpen_obs
  hRange_clear_MA1 := E.hRange_clear_MA1
  hRange_clear_crescent := E.hRange_clear_crescent
  hRange_clear_ext := E.hRange_clear_ext
  hRange_clear_exact := fun m => by
    change Disjoint (Set.range E.C.disc.framing) (SwarmV5.swarmRound2ExactDualCore Qv m (D.C m))
    rw [cdx25p1_reframe_exactCore D]
    exact E.hRange_clear_exact m

/-- Transport a punctured branch without changing its geometry or selection. -/
def cdx25p1_reframePunctured (D : Cdx25p1BReframe sep) (Q : Extra05ESub25PuncturedBody G x) :
    Extra05ESub25PuncturedBody (cdx25p1_reframeGeneric (G := G) D) x where
  C := Q.C
  hSub_G := Q.hSub_G
  g := Q.g
  hg := Q.hg
  u := Q.u
  δ := Q.δ
  hδ0 := Q.hδ0
  hu_in := Q.hu_in
  hu_disj := Q.hu_disj
  hC_inj := Q.hC_inj
  torusMap := Q.torusMap
  torusOpenDom := Q.torusOpenDom
  htor_open := Q.htor_open
  htor_cd := Q.htor_cd
  htor_bij := Q.htor_bij
  htor_dom := Q.htor_dom
  htor_inj := Q.htor_inj
  htor_pw := Q.htor_pw
  htor_K := Q.htor_K
  seamParam := Q.seamParam
  hseam_glue := Q.hseam_glue
  hbase_inter_torus := Q.hbase_inter_torus
  hseam_open := Q.hseam_open
  bA := Q.bA
  bB := Q.bB
  hbA_eq := Q.hbA_eq
  hbB_eq := Q.hbB_eq
  hC_punc_lower := Q.hC_punc_lower
  htor_lower := Q.htor_lower
  target := Q.target
  T_arm := Q.T_arm
  S_shell := Q.S_shell
  hT_sub := Q.hT_sub
  hS_small := Q.hS_small
  hCT := Q.hCT
  hTS := Q.hTS
  htor_sub_armShell := Q.htor_sub_armShell
  hBody_clear_MA1 := Q.hBody_clear_MA1
  hBody_clear_crescent := Q.hBody_clear_crescent
  hBody_clear_ext := Q.hBody_clear_ext
  hOpenBody_clear_bB := Q.hOpenBody_clear_bB
  hBody_clear_exact := fun m => by
    change Disjoint _ (SwarmV5.swarmRound2ExactDualCore Qv m (D.C m))
    rw [cdx25p1_reframe_exactCore D]
    exact Q.hBody_clear_exact m

def cdx25p1_reframeBranch (D : Cdx25p1BReframe sep) (B : Extra05ESub25BodyBranch G x) :
    Extra05ESub25BodyBranch (cdx25p1_reframeGeneric (G := G) D) x :=
  match B with
  | .embedded E => .embedded (cdx25p1_reframeEmbedded D E)
  | .punctured Q => .punctured (cdx25p1_reframePunctured D Q)

@[simp] theorem cdx25p1_reframeBranch_env (D : Cdx25p1BReframe sep) (B : Extra05ESub25BodyBranch G x) :
    (cdx25p1_reframeBranch D B).bodyEnv = B.bodyEnv := by cases B <;> rfl

/-- The full global Body is still legal after this operation. -/
def cdx25p1_reframeBody (D : Cdx25p1BReframe sep) (Body : Extra05ESub25BodyData G) :
    Extra05ESub25BodyData (cdx25p1_reframeGeneric (G := G) D) where
  branch := fun x => cdx25p1_reframeBranch D (Body.branch x)
  bodies_pw := fun x y hne => by
    simp only [cdx25p1_reframeBranch_env]
    exact Body.bodies_pw hne

end ReframeBody

section GeometricDisjoint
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



/-- On an A-side parallel branch, the actual full attaching region is
disjoint from the B-cap half collar at its own Clifford label. -/
theorem cdx25p1_parallelA_disj_B_halfCollar
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hx : x.2.1.isRight = false) :
    Disjoint (Set.range (extra05E_sub25_parBdry x).map)
      ((sep.M_B1 (r2bChildATargetLabel sep x)).disc.framing ''
        {p : StandardHandle | (1/2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
  rcases x with ⟨k, ⟨j | j, hj⟩⟩
  · let j' := j.cast (sep.hG_eq k)
    cases hKind : S1.kind k j' with
    | localFill =>
      change S1.isParTorus k j' at hj
      simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hKind] at hj
    | parallelTorus l sgn α ρ hα hρ0 hρ hbA hbB =>
      have hPar := S1.parTorus_eq_of_kind k j' hKind hj
      have hl : r2bChildATargetLabel sep ⟨k, ⟨Sum.inl j, hj⟩⟩ = l := hPar.1
      rw [hl]
      rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨q, hq, heq⟩
      rw [sep.validMB1.hCollar l q hq] at heq
      change (Qv.Q.cornerChart l).chart.scaledEmbed (swarmModelMeridianB.framing q) =
        (S1.t k).torusMap j' (torusBasisAMap p) at heq
      rw [hbA p, ← (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).basisA_eq p] at heq
      change (Qv.Q.cornerChart l).chart.scaledEmbed (swarmModelMeridianB.framing q) =
        (Qv.Q.cornerChart l).chart.scaledEmbed (swarmParTorusMap sgn α ρ (torusBasisAMap p)) at heq
      rw [swarmParTorusMap_basisA sgn hα hρ0 hρ p, ← swarmModelMeridianA.agrees_boundary] at heq
      let pA := swarmParAttachingCoord sgn (extra05E_abs_eight_le_half hα) hρ0 hρ p
      have hA := swarmModelMeridianA_framing_subset_ball2 (Set.mem_range_self pA.1)
      have hB := swarmModelMeridianB_framing_subset_ball2 (Set.mem_range_self q)
      have h := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2:ℝ) ≤ 4) hB))
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2:ℝ) ≤ 4) hA)) heq
      exact Set.disjoint_left.mp swarmModelMeridians_disjoint ⟨_, rfl⟩ ⟨q, h⟩
  · cases hx

/-- The literal exact dual-core clearance includes the B core at every
label, hence at the parallel branch's own label. -/
theorem cdx25p1_parallelA_disj_B_core
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    Disjoint (Set.range (extra05E_sub25_parBdry x).map)
      (Set.range (sep.M_B1 (r2bChildATargetLabel sep x)).disc.core) := by
  have ht : Set.range (extra05E_sub25_parBdry x).map ⊆
      (S1.t x.1).torusMap (s2bParBranchTorusIdx x).2.1 '' modelPuncturedTorus4D := by
    rintro _ ⟨q, rfl⟩
    rcases x with ⟨kx, ⟨jx | jx, hx⟩⟩
    · exact ⟨torusBasisAMap q, (torusBasis_mem_and_not_bdry.1 q).1, rfl⟩
    · exact ⟨torusBasisBMap q, (torusBasis_mem_and_not_bdry.2 q).1, rfl⟩
  exact (sep.hM1_clear_stage1Tor (r2bChildATargetLabel sep x) x.1 (s2bParBranchTorusIdx x).2.1).mono ht
    (subset_union_right.trans subset_union_right)

end GeometricDisjoint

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



/-- On any genuine admissible input, the existence of a single embedded
A-side branch refutes the unmodified universal ChildA factory. There is no
extra premise about a point already outside the opposite carrier. -/
theorem cdx25p1_childAFactory_no_embeddedA
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hx : x.2.1.isRight = false)
    (E : Extra05ESub25EmbeddedBody G x) (hE : Body.branch x = .embedded E) :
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
  let E' := cdx25p1_reframeEmbedded D E
  obtain ⟨Sel'⟩ := extra05E_select_punctures_of_generic G'
  have hx' : Body'.branch x = .embedded E' := by
    change cdx25p1_reframeBranch D (Body.branch x) = _
    rw [hE]; rfl
  let p := cdx25p1_zeroAtt ⟨torusBaseE0, mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
  have hNot : (extra05E_sub25_parBdry x).map p ∉ Set.range
      (r2bChildAMOppCap sep' (r2bChildATargetLabel sep' x) x.2.1.isRight).disc.framing := by
    rw [r2bChildAMOppCap_range_eq, hx]
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (extra05E_sub25_parBdry x).map p ∉ Set.range (D.C l).disc.framing
    have hD : D.C l = (sep.M_B1 l).thinHalfCollar_v5 hρ0 hρ1 ha0 ha1 := by simp [D]
    rw [hD]
    exact fun h => Set.disjoint_left.mp hAvoid h ⟨p, rfl⟩
  exact cdx25p1_childAFactory_obstruction_of_embedded_boundary Qv hLift hFull outCaps probe hε hεA
    S1 hClear sep' G' Sel' Body' x E' hx' p hNot

end FinalTest
#print axioms cdx25p1_reframeGeneric
#print axioms cdx25p1_reframeEmbedded
#print axioms cdx25p1_reframePunctured
#print axioms cdx25p1_reframeBranch
#print axioms cdx25p1_reframeBranch_env
#print axioms cdx25p1_reframeBody
#print axioms cdx25p1_parallelA_disj_B_halfCollar
#print axioms cdx25p1_parallelA_disj_B_core
#print axioms cdx25p1_childAFactory_no_embeddedA
end Poincare4DModern.Core
