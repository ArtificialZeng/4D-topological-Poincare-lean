import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_03A_Round1BudgetAndObstacles4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_03B1_SingleCollarAndRawFill4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.4` Step B.2 — Global Round-1 Collars, Clean Strips & Raw `(1/4)`-Shell Fills
(`BKKPR15_16Stage4_SwarmP1AF3_S24C_03B2_Round1StepBFamily4D`)

Bridges compiled Stage 0 (`Sub24_03A2.Sub24Stage0CleanFamily`) directly to Step C (`S24C_04B`) and
Step D (`03D2D2.v6attack_single_step_finWhitney_4d`) over `R_W := extra05_r1SlabClearRadius η_fill`:

1. Reusable inner-cap clearance lemmas (`s24c_baseCap0_inner_clear_obs`,
   `s24c_parCap_inner_clear_obs`, `s24c_parCap_disj_whitney`, `s24c_shell920_lf`).
2. `S24CStepBRawCollars`: countable pairing index `Idx` covering all `(C0.C_par c, M_0 α)` hits
   with exact opposite signs, globally routed pairwise-disjoint smooth strip homeos `(φ_F, φ_G)`
   avoiding all self-DPs and cross-intersections of both `M_0` and `C0.C_par`, pairwise-disjoint
   smooth 4D collar charts `(ρ_c < ρ_hi < 1/4, Φ_col)` disjoint from
   `s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) ∪ ⋃ l, range (whitney l).core` inside
   the `(1/4) * R_W` shell, locally finite `(9/20) * R_W` open shells, and raw continuous filled
   Whitney discs `f_raw i` matching `Φ_col i` on `parabLensBdry2D`, disjoint from
   `extra05_bodyAndNeckSlabObs Qv`, inside `(1/4) * R_W`.
3. `s24c_stageB_collar_and_raw_fill`: unconditional builder from `Sub24Stage0CleanFamily`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff InnerProductSpace unitInterval

section Round1StepBHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

lemma s24c_baseCap0_small
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCaps Qv hLift) (α : Sub24BaseCapIdx Qv) :
    HasControlDiameter r (sub24_r1PreSlab2 η_fill)
      (Set.range (sub24_baseCap0 outCaps α).disc.framing) := by
  rcases α with ⟨k, b⟩
  cases b
  · exact outCaps.capA_small_preSlab2 k
  · exact outCaps.capB_small_preSlab2 k

lemma s24c_baseCap0_sub_carrier
    {η η_cap η_pre2 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift) (α : Sub24BaseCapIdx Qv) :
    Set.range (sub24_baseCap0 outCaps α).disc.framing ⊆ outCaps.toF3S2.clean.carrierUnion := by
  rintro _ hx
  rcases α with ⟨k, b⟩
  refine Set.mem_iUnion.mpr ⟨k, ?_⟩
  cases b
  · exact Or.inl hx
  · exact Or.inr hx

lemma s24c_baseCap0_disj_whitney
    {η η_cap η_pre2 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (α : Sub24BaseCapIdx Qv) (l : Qv.Q.S.κ) :
    Disjoint (Set.range (sub24_baseCap0 outCaps α).disc.framing)
      (Set.range (Qv.Q.S.whitney l).core) := by
  rcases α with ⟨k, b⟩
  cases b
  · exact outCaps.toF3S2.clean.capA_disj_whitney k l
  · exact outCaps.toF3S2.clean.capB_disj_whitney k l

lemma s24c_baseCap0_disj_collar
    {η η_cap η_pre2 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (α : Sub24BaseCapIdx Qv) (l : Qv.Q.S.κ) :
    Disjoint (Set.range (sub24_baseCap0 outCaps α).disc.framing)
      (Set.range (Qv.Q.S.outerCollar l).collarMap) := by
  rcases α with ⟨k, b⟩
  cases b
  · exact outCaps.toF3S2.clean.capA_disj_collar k l
  · exact outCaps.toF3S2.clean.capB_disj_collar k l

lemma s24c_baseCap0_open_disj_bodyPunc
    {η η_cap η_pre2 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (α : Sub24BaseCapIdx Qv) (m : Qv.Q.S.κ) :
    Disjoint
      ((sub24_baseCap0 outCaps α).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2})
      ((Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing) := by
  rcases α with ⟨l, b⟩
  refine Disjoint.union_right ?_ ?_
  · by_cases hlm : l = m
    · subst hlm
      cases b
      · exact outCaps.toF3S2.clean.capA_open_disj_own_body l
      · exact outCaps.toF3S2.clean.capB_open_disj_own_body l
    · cases b
      · exact (outCaps.toF3S2.clean.capA_disj_foreign_body l m hlm).mono_left
          (Set.image_subset_range _ _)
      · exact (outCaps.toF3S2.clean.capB_disj_foreign_body l m hlm).mono_left
          (Set.image_subset_range _ _)
  · cases b
    · exact (outCaps.toF3S2.clean.capA_disj_punc l m).mono_left (Set.image_subset_range _ _)
    · exact (outCaps.toF3S2.clean.capB_disj_punc l m).mono_left (Set.image_subset_range _ _)

lemma s24c_baseCap0_inner_clear_obs
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (hClear : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    (α : Sub24BaseCapIdx Qv) (v : ClosedD2) (hv : ‖(v : Euc 2)‖ < 1 / 2) :
    (sub24_baseCap0 outCaps α).disc.core v ∉
      extra05_bodyAndNeckSlabObs Qv ∪
      (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
      s24cLocalFillUnion S1 := by
  have hv_open : (sub24_baseCap0 outCaps α).disc.core v ∈
      (sub24_baseCap0 outCaps α).disc.framing '' {q : StandardHandle | (q.1 : Euc 2) ∈ OpenD2} :=
    ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩),
      mem_ball_zero_iff.mpr (hv.trans (by norm_num : (1 / 2 : ℝ) < 1)), rfl⟩
  have hv_car : (sub24_baseCap0 outCaps α).disc.core v ∈ outCaps.toF3S2.clean.carrierUnion :=
    s24c_baseCap0_sub_carrier outCaps α ((sub24_baseCap0 outCaps α).disc.range_core_subset ⟨v, rfl⟩)
  rintro (((((hW | hCol) | hBP) | hNS) | hT) | hLoc)
  · exact Set.disjoint_left.mp (sub24_baseCap0 outCaps α).disc.disjoint_K
      ((sub24_baseCap0 outCaps α).disc.range_core_subset ⟨v, rfl⟩) hW
  · rcases Set.mem_iUnion.mp hCol with ⟨m, hm⟩
    exact Set.disjoint_left.mp (s24c_baseCap0_disj_collar outCaps α m)
      ((sub24_baseCap0 outCaps α).disc.range_core_subset ⟨v, rfl⟩)
      (Set.image_subset_range _ _ hm)
  · rcases Set.mem_iUnion.mp hBP with ⟨m, hm⟩
    exact Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps α m) hv_open hm
  · rcases Set.mem_iUnion.mp hNS with ⟨m, hm⟩
    rcases α with ⟨k, b⟩
    cases b
    · exact Set.disjoint_left.mp (outCaps.capA_core_disj_exactNeckAndSlab k m) ⟨v, rfl⟩ hm
    · exact Set.disjoint_left.mp (outCaps.toF3S2.validB.hInner_clear_neckSlab k m)
        ⟨v, hv, rfl⟩ hm
  · rcases Set.mem_iUnion.mp hT with ⟨m, hm⟩
    rw [S1.stage1_thickening_eq m] at hm
    rcases hm with hRet | hTor
    · exact Set.disjoint_left.mp (hClear.2.2.2.2.1 m) hRet hv_car
    · rcases Set.mem_iUnion.mp hTor with ⟨j, hj⟩
      have hkj := hClear.2.2.2.1 m j
      cases hk : S1.kind m j with
      | localFill =>
        rw [hk] at hkj
        exact Set.disjoint_left.mp hkj.2 hj (Or.inl (Or.inl hv_car))
      | parallelTorus l' sgn' α' ρ' hα' hρ0' hρ' _ _ =>
        rw [hk] at hkj
        rcases hkj with ⟨K_n, _, hsub, hdisjKn⟩
        rcases hsub hj with hKn | hPar
        · exact Set.disjoint_left.mp hdisjKn hKn (Or.inl (Or.inl hv_car))
        · exact Set.disjoint_left.mp (s24c_baseCap0_open_disj_bodyPunc outCaps α l') hv_open
            ((SwarmV5.swarmLiftParTorus Qv hLift l' sgn' hα' hρ0' hρ').subset_body_union_puncture hPar)
  · rcases Set.mem_iUnion.mp hLoc with ⟨m, hm⟩
    rcases Set.mem_iUnion.mp hm with ⟨j, hj⟩
    have hkj := hClear.2.2.2.1 m j
    cases hk : S1.kind m j with
    | localFill =>
      simp only [hk] at hj hkj
      exact Set.disjoint_left.mp hkj.1 hj (Or.inl (Or.inl hv_car))
    | parallelTorus => simp [hk] at hj

lemma s24c_parCap_disj_whitney
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (c : Sub24ParCapIdx S1) (m : Qv.Q.S.κ) :
    Disjoint (Set.range (C0.C_par c).disc.framing) (Set.range (Qv.Q.S.whitney m).core) := by
  let l := S1.parTorusLabel c.1.1 c.1.2.1 c.1.2.2
  let α := S1.parTorusAlpha c.1.1 c.1.2.1 c.1.2.2
  have hho : |(if c.2 then -(8 * α) else 8 * α)| ≤ 1 / 2 := by
    cases c.2
    · exact extra05E_abs_eight_le_half (S1.parTorus_bounds c.1.1 c.1.2.1 c.1.2.2).1
    · exact extra05E_abs_neg_eight_le_half (S1.parTorus_bounds c.1.1 c.1.2.1 c.1.2.2).1
  obtain ⟨e, _, hfr, _, _, _⟩ :=
    (sub24_baseCap0 outCaps (l, c.2)).swarmParSubCap_handle_control_v5
      (S1.parTorusSgn c.1.1 c.1.2.1 c.1.2.2) hho
      (S1.parTorus_bounds c.1.1 c.1.2.1 c.1.2.2).2.1
      (S1.parTorus_bounds c.1.1 c.1.2.1 c.1.2.2).2.2
  refine (s24c_baseCap0_disj_whitney outCaps (l, c.2) m).mono_left
    ((C0.hCpar_sub_orig c).trans ?_)
  rintro _ ⟨p, rfl⟩
  rw [sub24_parCap0_framing_eq]
  exact ⟨e p, (hfr p).symm⟩

lemma s24c_parCap_inner_clear_obs
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab)
    (c : Sub24ParCapIdx S1) (u : ClosedD2) (hu : ‖(u : Euc 2)‖ < 1 / 2) :
    (C0.C_par c).disc.core u ∉
      extra05_bodyAndNeckSlabObs Qv ∪
      (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
      s24cLocalFillUnion S1 := by
  have hu_open : (C0.C_par c).disc.core u ∈
      (C0.C_par c).disc.core '' {w : ClosedD2 | (w : Euc 2) ∈ OpenD2} :=
    ⟨u, mem_ball_zero_iff.mpr (hu.trans (by norm_num : (1 / 2 : ℝ) < 1)), rfl⟩
  rintro ((hBN | hT) | hLoc)
  · exact Set.disjoint_left.mp (C0.hCpar_open_clear_bodyNeckSlab c) hu_open hBN
  · rcases Set.mem_iUnion.mp hT with ⟨m, hm⟩
    exact Set.disjoint_left.mp (C0.hCpar_open_disj_stage1 c m) hu_open hm
  · exact Set.disjoint_left.mp (C0.hCpar_clear_ext c) ⟨u, rfl⟩ (Or.inl (Or.inr hLoc))

/-- Local finiteness of the `(9/20) * extra05_r1SlabClearRadius` open shells anchored at `p₀ i`. -/
lemma s24c_shell920_lf
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    (hM0_lf : LocallyFinite fun α : Sub24BaseCapIdx Qv =>
      Set.range (sub24_baseCap0 outCaps α).disc.framing)
    {Idx : Type*} (baseIdx : Idx → Sub24BaseCapIdx Qv) (p₀ : Idx → M)
    (hp₀_mem : ∀ i, p₀ i ∈ Set.range (sub24_baseCap0 outCaps (baseIdx i)).disc.framing)
    (hFib_fin : ∀ α, {i : Idx | baseIdx i = α}.Finite) :
    LocallyFinite fun i : Idx =>
      {y : M | dist (r (p₀ i)) (r y) <
        (9 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r (p₀ i))} := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hr_proper : IsProperMap r :=
    isProperMap_iff_tendsto_cocompact.mpr ⟨P.continuous_r, P.proper_r⟩
  let η_W := extra05_r1SlabClearRadius η_fill
  have hlip : ∀ x y : HalfLine, |η_W x - η_W y| ≤ (1 / 12 : ℝ) * dist x y :=
    s24c_r1SlabClear_lipschitz η_fill
  have hBall_cpt : ∀ (t : HalfLine) (R : ℝ), IsCompact (Metric.closedBall t R) := fun t R => by
    have hsub : ((↑) : HalfLine → ℝ) '' Metric.closedBall t R =
        Set.Ici (0 : ℝ) ∩ Metric.closedBall (t : ℝ) R := by
      ext z; constructor
      · rintro ⟨s, hs, rfl⟩; exact ⟨s.2, hs⟩
      · rintro ⟨hz0, hzB⟩; exact ⟨⟨z, hz0⟩, hzB, rfl⟩
    exact Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
      (hsub ▸ (isCompact_closedBall (t : ℝ) R).inter_left isClosed_Ici)
  intro x
  let U : Set M := r ⁻¹' Metric.ball (r x) 1
  have hU_open : IsOpen U := Metric.isOpen_ball.preimage P.continuous_r
  have hxU : x ∈ U := by simp [U]
  obtain ⟨M₀, hM₀⟩ :=
    ((hBall_cpt (r x) 1).image η_W.continuous_toFun).isBounded.subset_closedBall (0 : ℝ)
  let M₁ : ℝ := max M₀ 1
  have hη_le : ∀ t ∈ Metric.closedBall (r x) 1, η_W t ≤ M₁ := fun t ht => by
    have hm := hM₀ ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (η_W.pos t).le] at hm
    exact hm.trans (le_max_left _ _)
  let K_big : Set M := r ⁻¹' Metric.closedBall (r x) (1 + M₁)
  have hKbig_cpt : IsCompact K_big := hr_proper.isCompact_preimage (hBall_cpt (r x) (1 + M₁))
  have hSα_fin : {α : Sub24BaseCapIdx Qv |
      (Set.range (sub24_baseCap0 outCaps α).disc.framing ∩ K_big).Nonempty}.Finite :=
    hM0_lf.finite_nonempty_inter_compact hKbig_cpt
  refine ⟨U, hU_open.mem_nhds hxU, (hSα_fin.biUnion fun α _ => hFib_fin α).subset ?_⟩
  rintro i ⟨y, hyS, hyU⟩
  have hry_ball : r y ∈ Metric.closedBall (r x) 1 := Metric.ball_subset_closedBall hyU
  have hηy : η_W (r y) ≤ M₁ := hη_le (r y) hry_ball
  have hlip_i := (abs_le.mp (hlip (r (p₀ i)) (r y))).2
  have hdy : dist (r (p₀ i)) (r y) < (9 / 20 : ℝ) * η_W (r (p₀ i)) := hyS
  have hdist_le : dist (r (p₀ i)) (r y) ≤ M₁ := by
    have h1 : η_W (r (p₀ i)) ≤ η_W (r y) + (1 / 12 : ℝ) * dist (r (p₀ i)) (r y) := by linarith
    have h2 : dist (r (p₀ i)) (r y) ≤
        (9 / 20 : ℝ) * M₁ + (9 / 240 : ℝ) * dist (r (p₀ i)) (r y) := by nlinarith
    have hM1_pos : (0 : ℝ) < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    nlinarith
  refine Set.mem_iUnion₂.mpr ⟨baseIdx i, ⟨p₀ i, hp₀_mem i, ?_⟩, rfl⟩
  change dist (r (p₀ i)) (r x) ≤ 1 + M₁
  have htri := dist_triangle (r (p₀ i)) (r y) (r x)
  have hyx : dist (r y) (r x) ≤ 1 := Metric.mem_closedBall.mp hry_ball
  linarith

end Round1StepBHelpers

/-! ## Section 2: Step B Output Bundle (`S24CStepBRawCollars`) -/

section Round1StepBStructure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Complete Step B output bundle for Frontier #3 `Sub2.4`, bridging `Sub24Stage0CleanFamily`
directly into Step C (`S24C_04B`), Step D (`03D2D2`), and paired Fig. 15.9 (`S24C_05`). -/
structure S24CStepBRawCollarsGen
    {η : ControlRadius} (η_cap η_pre2 η_slab η_r1W : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (Z_slab : Set M)
    (C0 : Sub24Stage0CleanFamilyGen η_cap η_pre2 η_slab Qv hLift outCaps S1 Z_slab) : Type 1 where
  Idx : Type
  hIdx_countable : Countable Idx
  parIdx : Idx → Sub24ParCapIdx S1
  baseIdx : Idx → Sub24BaseCapIdx Qv
  uPos : Idx → ClosedD2
  uNeg : Idx → ClosedD2
  vPos : Idx → ClosedD2
  vNeg : Idx → ClosedD2
  hHitPos : ∀ i,
    (C0.C_par (parIdx i)).disc.core (uPos i) = (sub24_baseCap0 outCaps (baseIdx i)).disc.core (vPos i)
  hHitNeg : ∀ i,
    (C0.C_par (parIdx i)).disc.core (uNeg i) = (sub24_baseCap0 outCaps (baseIdx i)).disc.core (vNeg i)
  hPos_half : ∀ i, ‖(uPos i : Euc 2)‖ < 1 / 2 ∧ ‖(vPos i : Euc 2)‖ < 1 / 2
  hNeg_half : ∀ i, ‖(uNeg i : Euc 2)‖ < 1 / 2 ∧ ‖(vNeg i : Euc 2)‖ < 1 / 2
  hSignPos : ∀ i,
    manifoldTransverseSign4D P.orient
      (discCoreMap4D (sub24_baseCap0 outCaps (baseIdx i)).disc)
      (discCoreMap4D (C0.C_par (parIdx i)).disc) (vPos i).1 (uPos i).1 = 1
  hSignNeg : ∀ i,
    manifoldTransverseSign4D P.orient
      (discCoreMap4D (sub24_baseCap0 outCaps (baseIdx i)).disc)
      (discCoreMap4D (C0.C_par (parIdx i)).disc) (vNeg i).1 (uNeg i).1 = -1
  hOppSign : ∀ i,
    manifoldTransverseSign4D P.orient
      (discCoreMap4D (C0.C_par (parIdx i)).disc)
      (discCoreMap4D (sub24_baseCap0 outCaps (baseIdx i)).disc) (uPos i).1 (vPos i).1 =
    - manifoldTransverseSign4D P.orient
      (discCoreMap4D (C0.C_par (parIdx i)).disc)
      (discCoreMap4D (sub24_baseCap0 outCaps (baseIdx i)).disc) (uNeg i).1 (vNeg i).1
  hCoverHits : ∀ (α : Sub24BaseCapIdx Qv) (c : Sub24ParCapIdx S1) (u v : ClosedD2),
    (C0.C_par c).disc.core u = (sub24_baseCap0 outCaps α).disc.core v →
      ∃ i : Idx, parIdx i = c ∧ baseIdx i = α ∧
        ((u = uPos i ∧ v = vPos i) ∨ (u = uNeg i ∧ v = vNeg i))
  hIB_fin : ∀ α : Sub24BaseCapIdx Qv, {i : Idx | baseIdx i = α}.Finite
  hIA_fin : ∀ c : Sub24ParCapIdx S1, {i : Idx | parIdx i = c}.Finite
  ρ_c : Idx → ℝ
  ρ_hi : Idx → ℝ
  hρc0 : ∀ i, 0 < ρ_c i
  hρc_lt_hi : ∀ i, ρ_c i < ρ_hi i
  hρhi_lt : ∀ i, ρ_hi i < 1 / 4
  Φ_col : Idx → Euc4 → M
  hΦ_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_col i)
    (Metric.thickening (ρ_hi i) parabLensBdry4D)
  hΦ_inj : ∀ i, Set.InjOn (Φ_col i) (Metric.thickening (ρ_hi i) parabLensBdry4D)
  hΦ_bij : ∀ i, ∀ z ∈ Metric.thickening (ρ_hi i) parabLensBdry4D,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col i z) ∘ Φ_col i) z)
  φ_F : Idx → (Euc 2 ≃ₜ Euc 2)
  φ_G : Idx → (Euc 2 ≃ₜ Euc 2)
  hφF_cd : ∀ i, ContDiff ℝ ∞ (φ_F i)
  hφF_inv : ∀ i, ContDiff ℝ ∞ (φ_F i).symm
  hφG_cd : ∀ i, ContDiff ℝ ∞ (φ_G i)
  hφG_inv : ∀ i, ContDiff ℝ ∞ (φ_G i).symm
  δ_strip : Idx → ℝ
  hδs0 : ∀ i, 0 < δ_strip i
  hδs_lt : ∀ i, δ_strip i < ρ_c i / 4
  hφF_pts : ∀ i,
    φ_F i (WithLp.toLp 2 ![(1 : ℝ), 0]) = (vPos i).1 ∧
    φ_F i (WithLp.toLp 2 ![(-1 : ℝ), 0]) = (vNeg i).1
  hφG_pts : ∀ i,
    φ_G i (WithLp.toLp 2 ![(0 : ℝ), 1]) = (uPos i).1 ∧
    φ_G i (WithLp.toLp 2 ![(0 : ℝ), -1]) = (uNeg i).1
  hφF_ball : ∀ i,
    φ_F i '' {p : Euc 2 | |p 0| ≤ 1 + δ_strip i ∧ |p 1| ≤ δ_strip i} ⊆ Metric.ball (0 : Euc 2) (1 / 2)
  hφG_ball : ∀ i,
    φ_G i '' {p : Euc 2 | |p 0| ≤ δ_strip i ∧ |p 1| ≤ 1 + δ_strip i} ⊆ Metric.ball (0 : Euc 2) (1 / 2)
  hΦ_sheetF_hi : ∀ i, ∀ s t : ℝ, |s| ≤ 1 + ρ_hi i / 4 → |t| < ρ_hi i / 4 →
    Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t])) =
      discCoreMap4D (sub24_baseCap0 outCaps (baseIdx i)).disc (φ_F i (WithLp.toLp 2 ![s, t]))
  hΦ_sheetG_hi : ∀ i, ∀ t s : ℝ, |s| ≤ 1 + ρ_hi i / 4 → |t| < ρ_hi i / 4 →
    Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) =
      discCoreMap4D (C0.C_par (parIdx i)).disc (φ_G i (WithLp.toLp 2 ![t, s]))
  hΦ_sheetF : ∀ i, ∀ s t : ℝ, |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
    Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t])) =
      discCoreMap4D (sub24_baseCap0 outCaps (baseIdx i)).disc (φ_F i (WithLp.toLp 2 ![s, t]))
  hΦ_sheetG : ∀ i, ∀ t s : ℝ, |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
    Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) =
      discCoreMap4D (C0.C_par (parIdx i)).disc (φ_G i (WithLp.toLp 2 ![t, s]))
  hF_strip_clean : ∀ i α (v : ClosedD2), ∀ s t : ℝ, |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
    (sub24_baseCap0 outCaps α).disc.core v = Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t])) →
      α = baseIdx i ∧ v.1 = φ_F i (WithLp.toLp 2 ![s, t])
  hG_strip_clean_global : ∀ i c (u : ClosedD2), ∀ t' s : ℝ, |s| ≤ 1 + δ_strip i → |t'| ≤ δ_strip i →
    (C0.C_par c).disc.core u = Φ_col i (parabSheetG (WithLp.toLp 2 ![t', s])) →
      c = parIdx i ∧ u.1 = φ_G i (WithLp.toLp 2 ![t', s])
  hF_strip_pw : ∀ i j : Idx, i ≠ j → baseIdx i = baseIdx j →
    Disjoint
      (φ_F i '' {p : Euc 2 | |p 0| ≤ 1 + δ_strip i ∧ |p 1| ≤ δ_strip i})
      (φ_F j '' {p : Euc 2 | |p 0| ≤ 1 + δ_strip j ∧ |p 1| ≤ δ_strip j})
  hG_strip_pw : ∀ i j : Idx, i ≠ j → parIdx i = parIdx j →
    Disjoint
      (φ_G i '' {p : Euc 2 | |p 0| ≤ δ_strip i ∧ |p 1| ≤ 1 + δ_strip i})
      (φ_G j '' {p : Euc 2 | |p 0| ≤ δ_strip j ∧ |p 1| ≤ 1 + δ_strip j})
  hG_arc_off_B : ∀ i α (v : ClosedD2), ∀ s : ℝ, |s| < 1 →
    (sub24_baseCap0 outCaps α).disc.core v ≠ Φ_col i (parabSheetG (WithLp.toLp 2 ![0, s]))
  hF_arc_off_T : ∀ i c (u : ClosedD2), ∀ s : ℝ, |s| < 1 →
    (C0.C_par c).disc.core u ≠ Φ_col i (parabSheetF (WithLp.toLp 2 ![s, 0]))
  hCol_bdry_pw : Pairwise fun i j : Idx =>
    Disjoint (Φ_col i '' Metric.thickening (ρ_hi i) parabLensBdry4D)
      (Φ_col j '' Metric.thickening (ρ_hi j) parabLensBdry4D)
  hCol_disj_stage1Obs : ∀ i,
    Disjoint (Φ_col i '' Metric.thickening (ρ_hi i) parabLensBdry4D)
      (s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv))
  hCol_disj_whitney : ∀ i l,
    Disjoint (Φ_col i '' Metric.thickening (ρ_hi i) parabLensBdry4D)
      (Set.range (Qv.Q.S.whitney l).core)
  hCol_shell : ∀ i, ∀ y ∈ Φ_col i '' Metric.thickening (ρ_hi i) parabLensBdry4D,
    dist (r ((sub24_baseCap0 outCaps (baseIdx i)).disc.core (vPos i))) (r y) <
      (1 / 4 : ℝ) * η_r1W
        (r ((sub24_baseCap0 outCaps (baseIdx i)).disc.core (vPos i)))
  hShell920_lf : LocallyFinite fun i : Idx =>
    {y : M | dist (r ((sub24_baseCap0 outCaps (baseIdx i)).disc.core (vPos i))) (r y) <
      (9 / 20 : ℝ) * η_r1W
        (r ((sub24_baseCap0 outCaps (baseIdx i)).disc.core (vPos i)))}
  f_raw : Idx → Euc 2 → M
  hf_raw_cont : ∀ i, ContinuousOn (f_raw i) parabLens2D
  hf_raw_bdry : ∀ i, ∀ p ∈ parabLensBdry2D,
    f_raw i p = Φ_col i (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])
  hf_raw_disj_bodyNeckSlab : ∀ i,
    Disjoint (f_raw i '' parabLens2D) (extra05_bodyAndNeckSlabObs Qv)
  hf_raw_shell : ∀ i, ∀ p ∈ parabLens2D,
    dist (r ((sub24_baseCap0 outCaps (baseIdx i)).disc.core (vPos i))) (r (f_raw i p)) <
      (1 / 4 : ℝ) * η_r1W
        (r ((sub24_baseCap0 outCaps (baseIdx i)).disc.core (vPos i)))

/-- Canonical-radius specialization of `S24CStepBRawCollarsGen`. -/
abbrev S24CStepBRawCollars
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (Z_slab : Set M)
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab) : Type 1 :=
  S24CStepBRawCollarsGen (extra05_r1CapRadius η_fill) (sub24_r1PreSlab2 η_fill)
    (sub24_r1SlabQuarter η_fill) (extra05_r1SlabClearRadius η_fill)
    Qv hLift outCaps S1 Z_slab C0

end Round1StepBStructure

/-! ## Section 3: Unconditional Global Step B Builder (`s24c_stageB_collar_and_raw_fill`) -/

section Round1StepBGlobal

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1200000 in
/-- **UNCONDITIONAL ROUND-1 STEP B BUILDER (`s24c_stageB_collar_and_raw_fill`)**:
Constructs `S24CStepBRawCollars` directly from any `C0 : Sub24Stage0CleanFamily`. -/
theorem s24c_stageB_collar_and_raw_fill
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    {Z_slab : Set M}
    (C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps S1 Z_slab) :
    Nonempty (S24CStepBRawCollars η_fill Qv hLift outCaps S1 Z_slab C0) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let M0 := sub24_baseCap0 outCaps
  let HitSet (α : Sub24BaseCapIdx Qv) (c : Sub24ParCapIdx S1) : Set (ClosedD2 × ClosedD2) :=
    {p : ClosedD2 × ClosedD2 | (C0.C_par c).disc.core p.1 = (M0 α).disc.core p.2}
  let sgnOf (α : Sub24BaseCapIdx Qv) (c : Sub24ParCapIdx S1) (p : ClosedD2 × ClosedD2) : ℤ :=
    manifoldTransverseSign4D P.orient
      (discCoreMap4D (C0.C_par c).disc) (discCoreMap4D (M0 α).disc) p.1.1 p.2.1
  let Idx : Type := Σ (α : Sub24BaseCapIdx Qv) (c : Sub24ParCapIdx S1),
    {p : HitSet α c // sgnOf α c p.1 = 1}
  let baseIdx : Idx → Sub24BaseCapIdx Qv := fun i => i.1
  let parIdx : Idx → Sub24ParCapIdx S1 := fun i => i.2.1
  let uPos : Idx → ClosedD2 := fun i => i.2.2.1.1.1
  let vPos : Idx → ClosedD2 := fun i => i.2.2.1.1.2
  let negPt (i : Idx) : HitSet (baseIdx i) (parIdx i) :=
    (C0.hPair_par_base (parIdx i) (baseIdx i)).inv i.2.2.1
  let uNeg : Idx → ClosedD2 := fun i => (negPt i).1.1
  let vNeg : Idx → ClosedD2 := fun i => (negPt i).1.2
  have hHitPos : ∀ i : Idx, (C0.C_par (parIdx i)).disc.core (uPos i) = (M0 (baseIdx i)).disc.core (vPos i) :=
    fun i => i.2.2.1.2
  have hHitNeg : ∀ i : Idx, (C0.C_par (parIdx i)).disc.core (uNeg i) = (M0 (baseIdx i)).disc.core (vNeg i) :=
    fun i => (negPt i).2
  have hPos_half : ∀ i : Idx, ‖(uPos i : Euc 2)‖ < 1 / 2 ∧ ‖(vPos i : Euc 2)‖ < 1 / 2 :=
    fun i => C0.hHit_inner (parIdx i) (baseIdx i) (uPos i) (vPos i) (hHitPos i)
  have hNeg_half : ∀ i : Idx, ‖(uNeg i : Euc 2)‖ < 1 / 2 ∧ ‖(vNeg i : Euc 2)‖ < 1 / 2 :=
    fun i => C0.hHit_inner (parIdx i) (baseIdx i) (uNeg i) (vNeg i) (hHitNeg i)
  have hSgnPos_CA : ∀ i : Idx, sgnOf (baseIdx i) (parIdx i) (uPos i, vPos i) = 1 :=
    fun i => i.2.2.2
  have hSgnNeg_CA : ∀ i : Idx, sgnOf (baseIdx i) (parIdx i) (uNeg i, vNeg i) = -1 := fun i => by
    have hopp := (C0.hPair_par_base (parIdx i) (baseIdx i)).opposite i.2.2.1
    change sgnOf (baseIdx i) (parIdx i) (uNeg i, vNeg i) =
      - sgnOf (baseIdx i) (parIdx i) (uPos i, vPos i) at hopp
    rw [hopp, hSgnPos_CA i]
  have hOppSign : ∀ i : Idx,
      manifoldTransverseSign4D P.orient
        (discCoreMap4D (C0.C_par (parIdx i)).disc) (discCoreMap4D (M0 (baseIdx i)).disc)
        (uPos i).1 (vPos i).1 =
      - manifoldTransverseSign4D P.orient
        (discCoreMap4D (C0.C_par (parIdx i)).disc) (discCoreMap4D (M0 (baseIdx i)).disc)
        (uNeg i).1 (vNeg i).1 := fun i => by
    change sgnOf (baseIdx i) (parIdx i) (uPos i, vPos i) =
      - sgnOf (baseIdx i) (parIdx i) (uNeg i, vNeg i)
    rw [hSgnPos_CA i, hSgnNeg_CA i]; norm_num
  have hSignPos : ∀ i : Idx,
      manifoldTransverseSign4D P.orient
        (discCoreMap4D (M0 (baseIdx i)).disc) (discCoreMap4D (C0.C_par (parIdx i)).disc)
        (vPos i).1 (uPos i).1 = 1 := fun i => by
    have heq : discCoreMap4D (M0 (baseIdx i)).disc (vPos i).1 =
        discCoreMap4D (C0.C_par (parIdx i)).disc (uPos i).1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact (hHitPos i).symm
    rw [← manifoldTransverseSign4D_swap P.orient heq]; exact hSgnPos_CA i
  have hSignNeg : ∀ i : Idx,
      manifoldTransverseSign4D P.orient
        (discCoreMap4D (M0 (baseIdx i)).disc) (discCoreMap4D (C0.C_par (parIdx i)).disc)
        (vNeg i).1 (uNeg i).1 = -1 := fun i => by
    have heq : discCoreMap4D (M0 (baseIdx i)).disc (vNeg i).1 =
        discCoreMap4D (C0.C_par (parIdx i)).disc (uNeg i).1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact (hHitNeg i).symm
    rw [← manifoldTransverseSign4D_swap P.orient heq]; exact hSgnNeg_CA i
  have hCoverHits : ∀ (α : Sub24BaseCapIdx Qv) (c : Sub24ParCapIdx S1) (u v : ClosedD2),
      (C0.C_par c).disc.core u = (M0 α).disc.core v →
        ∃ i : Idx, parIdx i = c ∧ baseIdx i = α ∧
          ((u = uPos i ∧ v = vPos i) ∨ (u = uNeg i ∧ v = vNeg i)) := by
    intro α c u v hEq
    let p : HitSet α c := ⟨(u, v), hEq⟩
    have habs : |sgnOf α c p.1| = 1 := (C0.hPair_par_base c α).sign_abs p
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp habs with h1 | hm1
    · exact ⟨⟨α, c, ⟨p, h1⟩⟩, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · let q := (C0.hPair_par_base c α).inv p
      have hq1 : sgnOf α c q.1 = 1 := by
        have hopp := (C0.hPair_par_base c α).opposite p
        change sgnOf α c q.1 = - sgnOf α c p.1 at hopp; omega
      refine ⟨⟨α, c, ⟨q, hq1⟩⟩, rfl, rfl, Or.inr ?_⟩
      have hinv : (C0.hPair_par_base c α).inv q = p := (C0.hPair_par_base c α).involutive p
      exact ⟨congrArg (fun x : HitSet α c => x.1.1) hinv.symm,
        congrArg (fun x : HitSet α c => x.1.2) hinv.symm⟩
  -- Finiteness of fibers & countability of `Idx`.
  have hIB_fin : ∀ α : Sub24BaseCapIdx Qv, {i : Idx | baseIdx i = α}.Finite := fun α => by
    let S_C : Set (Sub24ParCapIdx S1) :=
      {c | (Set.range (C0.C_par c).disc.framing ∩ Set.range (M0 α).disc.framing).Nonempty}
    have hSC_fin : S_C.Finite :=
      C0.hCpar_lf.finite_nonempty_inter_compact (isCompact_range (M0 α).disc.framing.continuous)
    have hFinC : ∀ c ∈ S_C, ({i : Idx | baseIdx i = α ∧ parIdx i = c}).Finite := fun c _ => by
      let f : {i : Idx | baseIdx i = α ∧ parIdx i = c} → HitSet α c := fun ⟨i, hi1, hi2⟩ =>
        ⟨(uPos i, vPos i), by
          change (C0.C_par c).disc.core (uPos i) = (M0 α).disc.core (vPos i)
          cases hi1; cases hi2; exact hHitPos i⟩
      have hf_inj : Function.Injective f := by
        rintro ⟨⟨α₁, c₁, ⟨p₁, hp₁⟩⟩, hα₁, hc₁⟩ ⟨⟨α₂, c₂, ⟨p₂, hp₂⟩⟩, hα₂, hc₂⟩ hEq
        dsimp only [baseIdx, parIdx] at hα₁ hc₁ hα₂ hc₂
        subst hα₁; subst hc₁; subst hα₂; subst hc₂
        apply Subtype.ext
        have hp_eq : p₁ = p₂ := Subtype.ext (congrArg Subtype.val hEq)
        subst hp_eq; rfl
      have : Finite (HitSet α c) := (C0.hPair_par_base c α).finite.to_subtype
      have : Finite {i : Idx | baseIdx i = α ∧ parIdx i = c} := Finite.of_injective f hf_inj
      exact Set.toFinite _
    refine (hSC_fin.biUnion hFinC).subset fun i hi =>
      Set.mem_iUnion₂.mpr ⟨parIdx i,
        ⟨(C0.C_par (parIdx i)).disc.core (uPos i),
          (C0.C_par (parIdx i)).disc.range_core_subset ⟨uPos i, rfl⟩,
          by rw [hHitPos i, hi]; exact (M0 α).disc.range_core_subset ⟨vPos i, rfl⟩⟩, hi, rfl⟩
  have hIA_fin : ∀ c : Sub24ParCapIdx S1, {i : Idx | parIdx i = c}.Finite := fun c => by
    let S_B : Set (Sub24BaseCapIdx Qv) :=
      {α | (Set.range (M0 α).disc.framing ∩ Set.range (C0.C_par c).disc.framing).Nonempty}
    have hSB_fin : S_B.Finite :=
      C0.hM0_lf.finite_nonempty_inter_compact (isCompact_range (C0.C_par c).disc.framing.continuous)
    have hFinA : ∀ α ∈ S_B, ({i : Idx | baseIdx i = α ∧ parIdx i = c}).Finite :=
      fun α _ => (hIB_fin α).subset fun _ h => h.1
    refine (hSB_fin.biUnion hFinA).subset fun i hi =>
      Set.mem_iUnion₂.mpr ⟨baseIdx i,
        ⟨(M0 (baseIdx i)).disc.core (vPos i),
          (M0 (baseIdx i)).disc.range_core_subset ⟨vPos i, rfl⟩,
          by rw [← hHitPos i, hi]; exact (C0.C_par c).disc.range_core_subset ⟨uPos i, rfl⟩⟩, rfl, hi⟩
  have hα_cnt : Countable (Sub24BaseCapIdx Qv) :=
    swarmW09B_countable_of_locallyFinite_nonempty C0.hM0_lf fun α =>
      ⟨(M0 α).disc.core ⟨0, mem_closedBall_self zero_le_one⟩,
        (M0 α).disc.range_core_subset ⟨_, rfl⟩⟩
  have hIdx_cnt : Countable Idx := by
    have : ∀ α : Sub24BaseCapIdx Qv, Countable {i : Idx // baseIdx i = α} :=
      fun α => (hIB_fin α).countable
    let e : Idx ≃ Σ α : Sub24BaseCapIdx Qv, {i : Idx // baseIdx i = α} :=
      { toFun := fun i => ⟨baseIdx i, ⟨i, rfl⟩⟩
        invFun := fun p => p.2.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, ⟨_, hi⟩⟩ => by subst hi; rfl }
    exact Countable.of_equiv _ e.symm
  -- Distinctness of endpoints per `α` and per `c`.
  have hEq_of_vHit : ∀ (i j : Idx), baseIdx i = baseIdx j →
      (vPos i = vPos j → i = j) ∧ (vNeg i = vNeg j → i = j) ∧ (vNeg i ≠ vPos j) := by
    intro i j hα
    rcases i with ⟨α₁, c₁, ⟨p₁, hp₁⟩⟩; rcases j with ⟨α₂, c₂, ⟨p₂, hp₂⟩⟩
    dsimp only [baseIdx, parIdx, uPos, vPos, uNeg, vNeg, negPt] at hα ⊢
    subst hα
    refine ⟨fun hv => ?_, fun hv => ?_, fun hv => ?_⟩
    · have hc_eq : c₁ = c₂ := by
        by_contra hne
        exact C0.hNoCross_Cpar_on_M0 c₁ c₂ α₁ p₁.1.1 p₂.1.1 p₁.1.2 hne p₁.2 (hv ▸ p₂.2)
      subst hc_eq
      have hu_eq : p₁.1.1 = p₂.1.1 :=
        (C0.hNoDP_Cpar_on_M0 c₁ α₁ p₁.1.1 p₁.1.2 p₁.2 p₂.1.1 (p₂.2.trans (hv ▸ p₁.2.symm))).symm
      have hp_eq : p₁ = p₂ := Subtype.ext (Prod.ext hu_eq hv)
      subst hp_eq; rfl
    · let q₁ := (C0.hPair_par_base c₁ α₁).inv p₁
      let q₂ := (C0.hPair_par_base c₂ α₁).inv p₂
      have hc_eq : c₁ = c₂ := by
        by_contra hne
        exact C0.hNoCross_Cpar_on_M0 c₁ c₂ α₁ q₁.1.1 q₂.1.1 q₁.1.2 hne q₁.2 (hv ▸ q₂.2)
      subst hc_eq
      have hu_eq : q₁.1.1 = q₂.1.1 :=
        (C0.hNoDP_Cpar_on_M0 c₁ α₁ q₁.1.1 q₁.1.2 q₁.2 q₂.1.1 (q₂.2.trans (hv ▸ q₁.2.symm))).symm
      have hq_eq : q₁ = q₂ := Subtype.ext (Prod.ext hu_eq hv)
      have hp_eq : p₁ = p₂ := by
        have h1 := (C0.hPair_par_base c₁ α₁).involutive p₁
        have h2 := (C0.hPair_par_base c₁ α₁).involutive p₂
        rw [← h1, ← h2]; exact congrArg (C0.hPair_par_base c₁ α₁).inv hq_eq
      subst hp_eq; rfl
    · let q₁ := (C0.hPair_par_base c₁ α₁).inv p₁
      have hc_eq : c₁ = c₂ := by
        by_contra hne
        exact C0.hNoCross_Cpar_on_M0 c₁ c₂ α₁ q₁.1.1 p₂.1.1 q₁.1.2 hne q₁.2 (hv ▸ p₂.2)
      subst hc_eq
      have hu_eq : q₁.1.1 = p₂.1.1 :=
        (C0.hNoDP_Cpar_on_M0 c₁ α₁ q₁.1.1 q₁.1.2 q₁.2 p₂.1.1 (p₂.2.trans (hv ▸ q₁.2.symm))).symm
      have hqp : q₁ = p₂ := Subtype.ext (Prod.ext hu_eq hv)
      have hs1 : sgnOf α₁ c₁ q₁.1 = -1 := by
        have hopp := (C0.hPair_par_base c₁ α₁).opposite p₁
        change sgnOf α₁ c₁ q₁.1 = - sgnOf α₁ c₁ p₁.1 at hopp; rw [hopp, hp₁]
      rw [hqp] at hs1; omega
  have hEq_of_uHit : ∀ (i j : Idx), parIdx i = parIdx j →
      (uPos i = uPos j → i = j) ∧ (uNeg i = uNeg j → i = j) ∧ (uNeg i ≠ uPos j) := by
    intro i j hc
    rcases i with ⟨α₁, c₁, ⟨p₁, hp₁⟩⟩; rcases j with ⟨α₂, c₂, ⟨p₂, hp₂⟩⟩
    dsimp only [baseIdx, parIdx, uPos, vPos, uNeg, vNeg, negPt] at hc ⊢
    subst hc
    refine ⟨fun hu => ?_, fun hu => ?_, fun hu => ?_⟩
    · have hα_eq : α₁ = α₂ := by
        by_contra hne
        exact C0.hNoCross_M0_on_Cpar c₁ α₁ α₂ p₁.1.1 p₁.1.2 p₂.1.2 hne p₁.2
          (p₁.2.symm.trans (hu ▸ p₂.2))
      subst hα_eq
      have hv_eq : p₁.1.2 = p₂.1.2 :=
        (C0.hNoDP_M0_on_Cpar c₁ α₁ p₁.1.1 p₁.1.2 p₁.2 p₂.1.2 (p₂.2.symm.trans (hu ▸ p₁.2))).symm
      have hp_eq : p₁ = p₂ := Subtype.ext (Prod.ext hu hv_eq)
      subst hp_eq; rfl
    · let q₁ := (C0.hPair_par_base c₁ α₁).inv p₁
      let q₂ := (C0.hPair_par_base c₁ α₂).inv p₂
      have hα_eq : α₁ = α₂ := by
        by_contra hne
        exact C0.hNoCross_M0_on_Cpar c₁ α₁ α₂ q₁.1.1 q₁.1.2 q₂.1.2 hne q₁.2
          (q₁.2.symm.trans (hu ▸ q₂.2))
      subst hα_eq
      have hv_eq : q₁.1.2 = q₂.1.2 :=
        (C0.hNoDP_M0_on_Cpar c₁ α₁ q₁.1.1 q₁.1.2 q₁.2 q₂.1.2 (q₂.2.symm.trans (hu ▸ q₁.2))).symm
      have hq_eq : q₁ = q₂ := Subtype.ext (Prod.ext hu hv_eq)
      have hp_eq : p₁ = p₂ := by
        have h1 := (C0.hPair_par_base c₁ α₁).involutive p₁
        have h2 := (C0.hPair_par_base c₁ α₁).involutive p₂
        rw [← h1, ← h2]; exact congrArg (C0.hPair_par_base c₁ α₁).inv hq_eq
      subst hp_eq; rfl
    · let q₁ := (C0.hPair_par_base c₁ α₁).inv p₁
      have hα_eq : α₁ = α₂ := by
        by_contra hne
        exact C0.hNoCross_M0_on_Cpar c₁ α₁ α₂ q₁.1.1 q₁.1.2 p₂.1.2 hne q₁.2
          (q₁.2.symm.trans (hu ▸ p₂.2))
      subst hα_eq
      have hv_eq : q₁.1.2 = p₂.1.2 :=
        (C0.hNoDP_M0_on_Cpar c₁ α₁ q₁.1.1 q₁.1.2 q₁.2 p₂.1.2 (p₂.2.symm.trans (hu ▸ q₁.2))).symm
      have hqp : q₁ = p₂ := Subtype.ext (Prod.ext hu hv_eq)
      have hs1 : sgnOf α₁ c₁ q₁.1 = -1 := by
        have hopp := (C0.hPair_par_base c₁ α₁).opposite p₁
        change sgnOf α₁ c₁ q₁.1 = - sgnOf α₁ c₁ p₁.1 at hopp; rw [hopp, hp₁]
      rw [hqp] at hs1; omega
  -- Route pairwise-disjoint strips on each `M0 α` avoiding all self-DPs and `M0`-crossings (`Z_B α`).
  let Z_B (α : Sub24BaseCapIdx Qv) : Set (Euc 2) :=
    ⋃ β : Sub24BaseCapIdx Qv,
      (fun p : ClosedD2 × ClosedD2 => p.1.1) ''
        {p : ClosedD2 × ClosedD2 | (α, p.1) ≠ (β, p.2) ∧ (M0 α).disc.core p.1 = (M0 β).disc.core p.2}
  have hZB_fin : ∀ α : Sub24BaseCapIdx Qv, (Z_B α).Finite := fun α => by
    let S_β : Set (Sub24BaseCapIdx Qv) :=
      {β | (Set.range (M0 β).disc.framing ∩ Set.range (M0 α).disc.framing).Nonempty}
    have hSβ_fin : S_β.Finite :=
      C0.hM0_lf.finite_nonempty_inter_compact (isCompact_range (M0 α).disc.framing.continuous)
    refine (hSβ_fin.biUnion fun β _ => by
      obtain ⟨pM, _⟩ := C0.hM0_pair_slab α β
      exact pM.finite.image (fun p : ClosedD2 × ClosedD2 => p.1.1)).subset fun w hw => ?_
    rcases Set.mem_iUnion.mp hw with ⟨β, ⟨p, hp, rfl⟩⟩
    exact Set.mem_iUnion₂.mpr ⟨β, ⟨(M0 α).disc.core p.1,
      hp.2 ▸ (M0 β).disc.range_core_subset ⟨p.2, rfl⟩,
      (M0 α).disc.range_core_subset ⟨p.1, rfl⟩⟩, ⟨p, hp, rfl⟩⟩
  have hZB_avoid_hit : ∀ i : Idx,
      (vPos i).1 ∉ Z_B (baseIdx i) ∧ (vNeg i).1 ∉ Z_B (baseIdx i) := fun i => by
    have haux : ∀ u v : ClosedD2,
        (C0.C_par (parIdx i)).disc.core u = (M0 (baseIdx i)).disc.core v →
        v.1 ∉ Z_B (baseIdx i) := by
      intro u v hEq hZ
      rcases Set.mem_iUnion.mp hZ with ⟨β, ⟨⟨v₁, v₂⟩, ⟨hne, hcr⟩, hv1⟩⟩
      have hvv : v₁ = v := Subtype.ext hv1; subst hvv
      by_cases hαβ : baseIdx i = β
      · subst hαβ
        have hv2 : v₂ = v₁ := C0.hNoDP_M0_on_Cpar (parIdx i) (baseIdx i) u v₁ hEq v₂ hcr.symm
        exact hne (by subst hv2; rfl)
      · exact C0.hNoCross_M0_on_Cpar (parIdx i) (baseIdx i) β u v₁ v₂ hαβ hEq hcr
    exact ⟨haux (uPos i) (vPos i) (hHitPos i), haux (uNeg i) (vNeg i) (hHitNeg i)⟩
  have hRouteB : ∀ α : Sub24BaseCapIdx Qv,
      ∃ (eB : Fin (Nat.card {i : Idx // baseIdx i = α}) ≃ {i : Idx // baseIdx i = α})
        (ΦB : Fin (Nat.card {i : Idx // baseIdx i = α}) → (Euc 2 ≃ₜ Euc 2))
        (εB : ℝ) (KB : Fin (Nat.card {i : Idx // baseIdx i = α}) → Set (Euc 2)),
        0 < εB ∧ εB ≤ 1 / 8 ∧
        (∀ k, ContDiff ℝ ∞ (ΦB k)) ∧ (∀ k, ContDiff ℝ ∞ (ΦB k).symm) ∧
        (∀ k, ΦB k (WithLp.toLp 2 ![0, 0]) = (vNeg (eB k).1).1) ∧
        (∀ k, ΦB k (WithLp.toLp 2 ![1, 0]) = (vPos (eB k).1).1) ∧
        (∀ k, KB k ⊆ Metric.ball (0 : Euc 2) (1 / 2)) ∧
        (∀ k, Disjoint (KB k) (Z_B α)) ∧
        Pairwise (fun k₁ k₂ => Disjoint (KB k₁) (KB k₂)) ∧
        (∀ k (w : Euc 2), w 0 ∈ Set.Icc (-εB) (1 + εB) → |w 1| ≤ εB → ΦB k w ∈ KB k) := by
    intro α
    have : Finite {i : Idx // baseIdx i = α} := (hIB_fin α).to_subtype
    let eB := (Finite.equivFin {i : Idx // baseIdx i = α}).symm
    obtain ⟨ΦB, εB, KB, hε0, hεle, hcd, hinv, h0, h1, _, hball, hZ, hpw, hstr⟩ :=
      exists_disjoint_2d_strips_in_ball (by norm_num : (0 : ℝ) < 1 / 2)
        (Nat.card {i : Idx // baseIdx i = α})
        (fun k => (vNeg (eB k).1).1) (fun k => (vPos (eB k).1).1) (hZB_fin α)
        (fun k => ⟨mem_ball_zero_iff.mpr (hNeg_half (eB k).1).2,
          mem_ball_zero_iff.mpr (hPos_half (eB k).1).2⟩)
        (fun k => ⟨by have h := (hZB_avoid_hit (eB k).1).2; rwa [(eB k).2] at h,
          by have h := (hZB_avoid_hit (eB k).1).1; rwa [(eB k).2] at h⟩)
        (fun k₁ k₂ h =>
          (hEq_of_vHit (eB k₁).1 (eB k₂).1 ((eB k₁).2.trans (eB k₂).2.symm)).2.2 (Subtype.ext h))
        (fun k₁ k₂ hne =>
          ⟨fun h => hne (eB.injective (Subtype.ext
              ((hEq_of_vHit _ _ ((eB k₁).2.trans (eB k₂).2.symm)).2.1 (Subtype.ext h)))),
           fun h => hne (eB.injective (Subtype.ext
              ((hEq_of_vHit _ _ ((eB k₁).2.trans (eB k₂).2.symm)).1 (Subtype.ext h))))⟩)
    exact ⟨eB, ΦB, εB, KB, hε0, hεle, hcd, hinv, h0, h1, hball, hZ, hpw, hstr⟩
  choose eB ΦB εB KB hεB0 hεBle hΦB_cd hΦB_inv hΦB_0 hΦB_1 hKB_ball hKB_Z hKB_pw hKB_strip
    using hRouteB
  -- Route pairwise-disjoint strips on each `C0.C_par c` avoiding all self-DPs and `C_par`-crossings.
  let Z_A (c : Sub24ParCapIdx S1) : Set (Euc 2) :=
    (fun p : ClosedD2 × ClosedD2 => p.1.1) '' (C0.C_par c).disc.doublePoints ∪
    ⋃ c' : {c' : Sub24ParCapIdx S1 // c' ≠ c},
      (fun p : ClosedD2 × ClosedD2 => p.1.1) ''
        {p : ClosedD2 × ClosedD2 | (C0.C_par c).disc.core p.1 = (C0.C_par c'.1).disc.core p.2}
  have hZA_fin : ∀ c : Sub24ParCapIdx S1, (Z_A c).Finite := fun c => by
    refine ((C0.hCpar_finDP c).image (fun p : ClosedD2 × ClosedD2 => p.1.1)).union ?_
    let S_c : Set {c' : Sub24ParCapIdx S1 // c' ≠ c} :=
      {c' | (Set.range (C0.C_par c'.1).disc.framing ∩ Set.range (C0.C_par c).disc.framing).Nonempty}
    have hSc_fin : S_c.Finite :=
      (C0.hCpar_lf.comp_injective Subtype.val_injective).finite_nonempty_inter_compact
        (isCompact_range (C0.C_par c).disc.framing.continuous)
    refine (hSc_fin.biUnion fun c' _ =>
      (C0.hCpar_cross_good c c'.1 c'.2.symm).2.image (fun p : ClosedD2 × ClosedD2 => p.1.1)).subset ?_
    rintro w hw
    rcases Set.mem_iUnion.mp hw with ⟨c', ⟨p, hp, rfl⟩⟩
    exact Set.mem_iUnion₂.mpr ⟨c', ⟨(C0.C_par c).disc.core p.1,
      hp ▸ (C0.C_par c'.1).disc.range_core_subset ⟨p.2, rfl⟩,
      (C0.C_par c).disc.range_core_subset ⟨p.1, rfl⟩⟩, ⟨p, hp, rfl⟩⟩
  have hZA_avoid_hit : ∀ i : Idx,
      (uPos i).1 ∉ Z_A (parIdx i) ∧ (uNeg i).1 ∉ Z_A (parIdx i) := fun i => by
    have haux : ∀ u v : ClosedD2,
        (C0.C_par (parIdx i)).disc.core u = (M0 (baseIdx i)).disc.core v →
        u.1 ∉ Z_A (parIdx i) := by
      intro u v hEq hZ
      rcases hZ with ⟨⟨u₁, u₂⟩, ⟨hne, hdp⟩, hu1⟩ | hCr
      · have huu : u₁ = u := Subtype.ext hu1; subst huu
        exact hne (C0.hNoDP_Cpar_on_M0 (parIdx i) (baseIdx i) u₁ v hEq u₂ hdp.symm).symm
      · rcases Set.mem_iUnion.mp hCr with ⟨c', ⟨⟨u₁, u₂⟩, hcr, hu1⟩⟩
        have huu : u₁ = u := Subtype.ext hu1; subst huu
        exact C0.hNoCross_Cpar_on_M0 (parIdx i) c'.1 (baseIdx i) u₁ u₂ v c'.2.symm hEq
          (hcr.symm.trans hEq)
    exact ⟨haux (uPos i) (vPos i) (hHitPos i), haux (uNeg i) (vNeg i) (hHitNeg i)⟩
  have hRouteA : ∀ c : Sub24ParCapIdx S1,
      ∃ (eA : Fin (Nat.card {i : Idx // parIdx i = c}) ≃ {i : Idx // parIdx i = c})
        (ΦA : Fin (Nat.card {i : Idx // parIdx i = c}) → (Euc 2 ≃ₜ Euc 2))
        (εA : ℝ) (KA : Fin (Nat.card {i : Idx // parIdx i = c}) → Set (Euc 2)),
        0 < εA ∧ εA ≤ 1 / 8 ∧
        (∀ k, ContDiff ℝ ∞ (ΦA k)) ∧ (∀ k, ContDiff ℝ ∞ (ΦA k).symm) ∧
        (∀ k, ΦA k (WithLp.toLp 2 ![0, 0]) = (uNeg (eA k).1).1) ∧
        (∀ k, ΦA k (WithLp.toLp 2 ![1, 0]) = (uPos (eA k).1).1) ∧
        (∀ k, KA k ⊆ Metric.ball (0 : Euc 2) (1 / 2)) ∧
        (∀ k, Disjoint (KA k) (Z_A c)) ∧
        Pairwise (fun k₁ k₂ => Disjoint (KA k₁) (KA k₂)) ∧
        (∀ k (w : Euc 2), w 0 ∈ Set.Icc (-εA) (1 + εA) → |w 1| ≤ εA → ΦA k w ∈ KA k) := by
    intro c
    have : Finite {i : Idx // parIdx i = c} := (hIA_fin c).to_subtype
    let eA := (Finite.equivFin {i : Idx // parIdx i = c}).symm
    obtain ⟨ΦA, εA, KA, hε0, hεle, hcd, hinv, h0, h1, _, hball, hZ, hpw, hstr⟩ :=
      exists_disjoint_2d_strips_in_ball (by norm_num : (0 : ℝ) < 1 / 2)
        (Nat.card {i : Idx // parIdx i = c})
        (fun k => (uNeg (eA k).1).1) (fun k => (uPos (eA k).1).1) (hZA_fin c)
        (fun k => ⟨mem_ball_zero_iff.mpr (hNeg_half (eA k).1).1,
          mem_ball_zero_iff.mpr (hPos_half (eA k).1).1⟩)
        (fun k => ⟨by have h := (hZA_avoid_hit (eA k).1).2; rwa [(eA k).2] at h,
          by have h := (hZA_avoid_hit (eA k).1).1; rwa [(eA k).2] at h⟩)
        (fun k₁ k₂ h =>
          (hEq_of_uHit (eA k₁).1 (eA k₂).1 ((eA k₁).2.trans (eA k₂).2.symm)).2.2 (Subtype.ext h))
        (fun k₁ k₂ hne =>
          ⟨fun h => hne (eA.injective (Subtype.ext
              ((hEq_of_uHit _ _ ((eA k₁).2.trans (eA k₂).2.symm)).2.1 (Subtype.ext h)))),
           fun h => hne (eA.injective (Subtype.ext
              ((hEq_of_uHit _ _ ((eA k₁).2.trans (eA k₂).2.symm)).1 (Subtype.ext h))))⟩)
    exact ⟨eA, ΦA, εA, KA, hε0, hεle, hcd, hinv, h0, h1, hball, hZ, hpw, hstr⟩
  choose eA ΦA εA KA hεA0 hεAle hΦA_cd hΦA_inv hΦA_0 hΦA_1 hKA_ball hKA_Z hKA_pw hKA_strip
    using hRouteA
  -- Local finiteness of `(9/20) * R_W` shells & Voronoi neighborhoods of the Whitney boundary circles.
  let p₀ : Idx → M := fun i => (M0 (baseIdx i)).disc.core (vPos i)
  have hShell920_lf : LocallyFinite fun i : Idx =>
      {y : M | dist (r (p₀ i)) (r y) <
        (9 / 20 : ℝ) * extra05_r1SlabClearRadius η_fill (r (p₀ i))} :=
    s24c_shell920_lf C0.hM0_lf baseIdx p₀
      (fun i => (M0 (baseIdx i)).disc.range_core_subset ⟨vPos i, rfl⟩) hIB_fin
  let rBOf (i : Idx) := (eB (baseIdx i)).symm ⟨i, rfl⟩
  let rAOf (i : Idx) := (eA (parIdx i)).symm ⟨i, rfl⟩
  have hrB_eq : ∀ i, (eB (baseIdx i) (rBOf i)).1 = i := fun i =>
    congrArg Subtype.val ((eB (baseIdx i)).apply_symm_apply ⟨i, rfl⟩)
  have hrA_eq : ∀ i, (eA (parIdx i) (rAOf i)).1 = i := fun i =>
    congrArg Subtype.val ((eA (parIdx i)).apply_symm_apply ⟨i, rfl⟩)
  have hB_strip_clean_core : ∀ (i : Idx) (α' : Sub24BaseCapIdx Qv) (v : ClosedD2) (w : Euc 2),
      w ∈ KB (baseIdx i) (rBOf i) →
      (M0 α').disc.core v = discCoreMap4D (M0 (baseIdx i)).disc w →
      α' = baseIdx i ∧ v.1 = w := by
    intro i α' v w hw hEq
    have hw_lt : ‖w‖ < 1 / 2 := mem_ball_zero_iff.mp (hKB_ball _ _ hw)
    let wD : ClosedD2 := ⟨w, mem_closedBall_zero_iff.mpr (by linarith)⟩
    rw [discCoreMap4D_eq_core (M0 (baseIdx i)).disc wD] at hEq
    by_contra hnot
    have hne : (baseIdx i, wD) ≠ (α', v) := fun h => by
      injection h with h1 h2
      exact hnot ⟨h1.symm, (congrArg Subtype.val h2).symm⟩
    exact Set.disjoint_left.mp (hKB_Z (baseIdx i) (rBOf i)) hw
      (Set.mem_iUnion.mpr ⟨α', ⟨(wD, v), ⟨hne, hEq.symm⟩, rfl⟩⟩)
  have hA_strip_clean_core : ∀ (i : Idx) (c' : Sub24ParCapIdx S1) (u : ClosedD2) (w : Euc 2),
      w ∈ KA (parIdx i) (rAOf i) →
      (C0.C_par c').disc.core u = discCoreMap4D (C0.C_par (parIdx i)).disc w →
      c' = parIdx i ∧ u.1 = w := by
    intro i c' u w hw hEq
    have hw_lt : ‖w‖ < 1 / 2 := mem_ball_zero_iff.mp (hKA_ball _ _ hw)
    let wD : ClosedD2 := ⟨w, mem_closedBall_zero_iff.mpr (by linarith)⟩
    rw [discCoreMap4D_eq_core (C0.C_par (parIdx i)).disc wD] at hEq
    have hc_eq : c' = parIdx i := by
      by_contra hne
      exact Set.disjoint_left.mp (hKA_Z (parIdx i) (rAOf i)) hw
        (Or.inr (Set.mem_iUnion.mpr ⟨⟨c', hne⟩, ⟨(wD, u), hEq.symm, rfl⟩⟩))
    subst hc_eq
    refine ⟨rfl, ?_⟩
    by_contra hne
    exact Set.disjoint_left.mp (hKA_Z (parIdx i) (rAOf i)) hw
      (Or.inl ⟨(wD, u), ⟨fun h => hne (congrArg Subtype.val h.symm), hEq.symm⟩, rfl⟩)
  have hmem_endptB : ∀ (α : Sub24BaseCapIdx Qv) (m : Idx) (hm : baseIdx m = α),
      (vPos m).1 ∈ KB α ((eB α).symm ⟨m, hm⟩) ∧ (vNeg m).1 ∈ KB α ((eB α).symm ⟨m, hm⟩) := by
    intro α m hm
    have heq_m : (eB α ((eB α).symm ⟨m, hm⟩)).1 = m :=
      congrArg Subtype.val ((eB α).apply_symm_apply ⟨m, hm⟩)
    refine ⟨?_, ?_⟩
    · have hw1 : ΦB α ((eB α).symm ⟨m, hm⟩) (WithLp.toLp 2 ![1, 0]) = (vPos m).1 := by
        rw [hΦB_1, heq_m]
      rw [← hw1]
      exact hKB_strip α _ _ ⟨by change -εB α ≤ (1 : ℝ); linarith [hεB0 α],
        by change (1 : ℝ) ≤ 1 + εB α; linarith [hεB0 α]⟩ (by simp [(hεB0 α).le])
    · have hw0 : ΦB α ((eB α).symm ⟨m, hm⟩) (WithLp.toLp 2 ![0, 0]) = (vNeg m).1 := by
        rw [hΦB_0, heq_m]
      rw [← hw0]
      exact hKB_strip α _ _ ⟨by change -εB α ≤ (0 : ℝ); linarith [hεB0 α],
        by change (0 : ℝ) ≤ 1 + εB α; linarith [hεB0 α]⟩ (by simp [(hεB0 α).le])
  have hmem_endptA : ∀ (c : Sub24ParCapIdx S1) (m : Idx) (hm : parIdx m = c),
      (uPos m).1 ∈ KA c ((eA c).symm ⟨m, hm⟩) ∧ (uNeg m).1 ∈ KA c ((eA c).symm ⟨m, hm⟩) := by
    intro c m hm
    have heq_m : (eA c ((eA c).symm ⟨m, hm⟩)).1 = m :=
      congrArg Subtype.val ((eA c).apply_symm_apply ⟨m, hm⟩)
    refine ⟨?_, ?_⟩
    · have hw1 : ΦA c ((eA c).symm ⟨m, hm⟩) (WithLp.toLp 2 ![1, 0]) = (uPos m).1 := by
        rw [hΦA_1, heq_m]
      rw [← hw1]
      exact hKA_strip c _ _ ⟨by change -εA c ≤ (1 : ℝ); linarith [hεA0 c],
        by change (1 : ℝ) ≤ 1 + εA c; linarith [hεA0 c]⟩ (by simp [(hεA0 c).le])
    · have hw0 : ΦA c ((eA c).symm ⟨m, hm⟩) (WithLp.toLp 2 ![0, 0]) = (uNeg m).1 := by
        rw [hΦA_0, heq_m]
      rw [← hw0]
      exact hKA_strip c _ _ ⟨by change -εA c ≤ (0 : ℝ); linarith [hεA0 c],
        by change (0 : ℝ) ≤ 1 + εA c; linarith [hεA0 c]⟩ (by simp [(hεA0 c).le])
  have hBA_strip_only : ∀ (i j : Idx) (wB wA : Euc 2),
      wB ∈ KB (baseIdx i) (rBOf i) → wA ∈ KA (parIdx j) (rAOf j) →
      discCoreMap4D (M0 (baseIdx i)).disc wB = discCoreMap4D (C0.C_par (parIdx j)).disc wA →
      i = j ∧ ((wB = (vPos i).1 ∧ wA = (uPos i).1) ∨ (wB = (vNeg i).1 ∧ wA = (uNeg i).1)) := by
    intro i j wB wA hwB hwA hEq
    have hwB_lt : ‖wB‖ < 1 / 2 := mem_ball_zero_iff.mp (hKB_ball _ _ hwB)
    have hwA_lt : ‖wA‖ < 1 / 2 := mem_ball_zero_iff.mp (hKA_ball _ _ hwA)
    let wBD : ClosedD2 := ⟨wB, mem_closedBall_zero_iff.mpr (by linarith)⟩
    let wAD : ClosedD2 := ⟨wA, mem_closedBall_zero_iff.mpr (by linarith)⟩
    rw [discCoreMap4D_eq_core (M0 (baseIdx i)).disc wBD,
      discCoreMap4D_eq_core (C0.C_par (parIdx j)).disc wAD] at hEq
    obtain ⟨m, hmc, hmα, hcases⟩ := hCoverHits (baseIdx i) (parIdx j) wAD wBD hEq.symm
    have hmi : m = i := by
      have hm_in : wB ∈ KB (baseIdx i) ((eB (baseIdx i)).symm ⟨m, hmα⟩) := by
        rcases hcases with ⟨_, hv⟩ | ⟨_, hv⟩
        · rw [show wB = (vPos m).1 from congrArg Subtype.val hv]
          exact (hmem_endptB (baseIdx i) m hmα).1
        · rw [show wB = (vNeg m).1 from congrArg Subtype.val hv]
          exact (hmem_endptB (baseIdx i) m hmα).2
      have hr : (eB (baseIdx i)).symm ⟨m, hmα⟩ = rBOf i := by
        by_contra hne; exact Set.disjoint_left.mp (hKB_pw (baseIdx i) hne) hm_in hwB
      have h1 := congrArg (fun k => (eB (baseIdx i) k).1) hr
      rw [hrB_eq i] at h1
      exact (congrArg Subtype.val ((eB (baseIdx i)).apply_symm_apply ⟨m, hmα⟩)).symm.trans h1
    have hmj : m = j := by
      have hm_in : wA ∈ KA (parIdx j) ((eA (parIdx j)).symm ⟨m, hmc⟩) := by
        rcases hcases with ⟨hu, _⟩ | ⟨hu, _⟩
        · rw [show wA = (uPos m).1 from congrArg Subtype.val hu]
          exact (hmem_endptA (parIdx j) m hmc).1
        · rw [show wA = (uNeg m).1 from congrArg Subtype.val hu]
          exact (hmem_endptA (parIdx j) m hmc).2
      have hr : (eA (parIdx j)).symm ⟨m, hmc⟩ = rAOf j := by
        by_contra hne; exact Set.disjoint_left.mp (hKA_pw (parIdx j) hne) hm_in hwA
      have h1 := congrArg (fun k => (eA (parIdx j) k).1) hr
      rw [hrA_eq j] at h1
      exact (congrArg Subtype.val ((eA (parIdx j)).apply_symm_apply ⟨m, hmc⟩)).symm.trans h1
    subst hmi
    refine ⟨hmj, ?_⟩
    rcases hcases with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨congrArg Subtype.val hv, congrArg Subtype.val hu⟩
    · exact Or.inr ⟨congrArg Subtype.val hv, congrArg Subtype.val hu⟩
  let C_circ (i : Idx) : Set M :=
    (fun s : ℝ => discCoreMap4D (M0 (baseIdx i)).disc
      (ΦB (baseIdx i) (rBOf i) (WithLp.toLp 2 ![(s + 1) / 2, 0]))) '' Set.Icc (-1 : ℝ) 1 ∪
    (fun s : ℝ => discCoreMap4D (C0.C_par (parIdx i)).disc
      (ΦA (parIdx i) (rAOf i) (WithLp.toLp 2 ![(s + 1) / 2, 0]))) '' Set.Icc (-1 : ℝ) 1
  have hmemB : ∀ (a : Idx) (s : ℝ), s ∈ Set.Icc (-1 : ℝ) 1 →
      ΦB (baseIdx a) (rBOf a) (WithLp.toLp 2 ![(s + 1) / 2, 0]) ∈ KB (baseIdx a) (rBOf a) :=
    fun a s hs => hKB_strip _ _ _
      ⟨by change -εB (baseIdx a) ≤ (s + 1) / 2; linarith [hs.1, hεB0 (baseIdx a)],
       by change (s + 1) / 2 ≤ 1 + εB (baseIdx a); linarith [hs.2, hεB0 (baseIdx a)]⟩
      (by simp [(hεB0 (baseIdx a)).le])
  have hmemA : ∀ (a : Idx) (s : ℝ), s ∈ Set.Icc (-1 : ℝ) 1 →
      ΦA (parIdx a) (rAOf a) (WithLp.toLp 2 ![(s + 1) / 2, 0]) ∈ KA (parIdx a) (rAOf a) :=
    fun a s hs => hKA_strip _ _ _
      ⟨by change -εA (parIdx a) ≤ (s + 1) / 2; linarith [hs.1, hεA0 (parIdx a)],
       by change (s + 1) / 2 ≤ 1 + εA (parIdx a); linarith [hs.2, hεA0 (parIdx a)]⟩
      (by simp [(hεA0 (parIdx a)).le])
  have hC_sub_shell : ∀ i : Idx, C_circ i ⊆
      {y : M | dist (r (p₀ i)) (r y) <
        (1 / 4 : ℝ) * extra05_r1SlabClearRadius η_fill (r (p₀ i))} := by
    intro i y hy
    have hRpos : 0 < extra05_r1SlabClearRadius η_fill (r (p₀ i)) :=
      (extra05_r1SlabClearRadius η_fill).pos _
    have hpre := s24c_r1PreSlab2_eq_div η_fill (r (p₀ i))
    rcases hy with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · have hlt : ‖ΦB (baseIdx i) (rBOf i) (WithLp.toLp 2 ![(s + 1) / 2, 0])‖ < 1 / 2 :=
        mem_ball_zero_iff.mp (hKB_ball _ _ (hmemB i s hs))
      let vD : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr (by linarith)⟩
      dsimp only; rw [discCoreMap4D_eq_core (M0 (baseIdx i)).disc vD]
      have hd := s24c_baseCap0_small outCaps (baseIdx i) (p₀ i)
        ((M0 (baseIdx i)).disc.range_core_subset ⟨vPos i, rfl⟩)
        ((M0 (baseIdx i)).disc.core vD) ((M0 (baseIdx i)).disc.range_core_subset ⟨vD, rfl⟩)
      rw [hpre] at hd; change dist (r (p₀ i)) (r _) < _; linarith
    · have hlt : ‖ΦA (parIdx i) (rAOf i) (WithLp.toLp 2 ![(s + 1) / 2, 0])‖ < 1 / 2 :=
        mem_ball_zero_iff.mp (hKA_ball _ _ (hmemA i s hs))
      let uD : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr (by linarith)⟩
      dsimp only; rw [discCoreMap4D_eq_core (C0.C_par (parIdx i)).disc uD]
      have hp₀_C : p₀ i ∈ Set.range (C0.C_par (parIdx i)).disc.framing := by
        dsimp only [p₀]; rw [← hHitPos i]
        exact (C0.C_par (parIdx i)).disc.range_core_subset ⟨uPos i, rfl⟩
      have hd := C0.hCpar_small (parIdx i) (p₀ i) hp₀_C
        ((C0.C_par (parIdx i)).disc.core uD) ((C0.C_par (parIdx i)).disc.range_core_subset ⟨uD, rfl⟩)
      rw [hpre] at hd; change dist (r (p₀ i)) (r _) < _; linarith
  have hC_cl : ∀ i : Idx, IsClosed (C_circ i) := fun i => by
    have hB_sm : Continuous (discCoreMap4D (M0 (baseIdx i)).disc) :=
      ((M0 (baseIdx i)).disc.contMDiff_extMap.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).continuous
    have hA_sm : Continuous (discCoreMap4D (C0.C_par (parIdx i)).disc) :=
      ((C0.C_par (parIdx i)).disc.contMDiff_extMap.comp
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).continuous
    have hseg : Continuous (fun s : ℝ => (WithLp.toLp 2 ![(s + 1) / 2, (0 : ℝ)] : Euc 2)) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => by
        fin_cases j <;> [exact (continuous_id.add continuous_const).div_const 2; exact continuous_const])
    exact (isCompact_Icc.image (hB_sm.comp ((ΦB _ _).continuous.comp hseg))).isClosed.union
      (isCompact_Icc.image (hA_sm.comp ((ΦA _ _).continuous.comp hseg))).isClosed
  have hC_ne : ∀ i : Idx, (C_circ i).Nonempty := fun i =>
    ⟨_, Or.inl ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hC_lf : LocallyFinite C_circ :=
    hShell920_lf.subset fun i y hy => by
      have h1 : dist (r (p₀ i)) (r y) < (1 / 4 : ℝ) * extra05_r1SlabClearRadius η_fill (r (p₀ i)) :=
        hC_sub_shell i hy
      have hpos : 0 < extra05_r1SlabClearRadius η_fill (r (p₀ i)) :=
        (extra05_r1SlabClearRadius η_fill).pos _
      change dist (r (p₀ i)) (r y) < _; linarith
  have htransB : ∀ (α₁ α₂ : Sub24BaseCapIdx Qv) (h : α₂ = α₁) (r₂ : {a : Idx // baseIdx a = α₂}),
      KB α₂ ((eB α₂).symm r₂) = KB α₁ ((eB α₁).symm ⟨r₂.1, r₂.2.trans h⟩) := by
    rintro α₁ _ rfl ⟨_, rfl⟩; rfl
  have htransA : ∀ (c₁ c₂ : Sub24ParCapIdx S1) (h : c₂ = c₁) (r₂ : {a : Idx // parIdx a = c₂}),
      KA c₂ ((eA c₂).symm r₂) = KA c₁ ((eA c₁).symm ⟨r₂.1, r₂.2.trans h⟩) := by
    rintro c₁ _ rfl ⟨_, rfl⟩; rfl
  have hC_pw : Pairwise fun i j : Idx => Disjoint (C_circ i) (C_circ j) := by
    intro i j hij
    rw [Set.disjoint_left]; intro y hyi hyj
    rcases hyi with ⟨s₁, hs₁, rfl⟩ | ⟨s₁, hs₁, rfl⟩ <;> rcases hyj with ⟨s₂, hs₂, hEq⟩ | ⟨s₂, hs₂, hEq⟩
    · have hw1 := hmemB i s₁ hs₁; have hw2 := hmemB j s₂ hs₂
      let v2 : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr
        (by linarith [mem_ball_zero_iff.mp (hKB_ball _ _ hw2)])⟩
      dsimp only at hEq; rw [discCoreMap4D_eq_core (M0 (baseIdx j)).disc v2] at hEq
      obtain ⟨hα_eq, hv_eq⟩ := hB_strip_clean_core i (baseIdx j) v2 _ hw1 hEq
      have hr_ne : rBOf i ≠ (eB (baseIdx i)).symm ⟨j, hα_eq⟩ := fun h => by
        have h1 := congrArg (fun k => (eB (baseIdx i) k).1) h
        rw [hrB_eq i] at h1
        exact hij (h1.trans (congrArg Subtype.val ((eB (baseIdx i)).apply_symm_apply ⟨j, hα_eq⟩)))
      have hw2' : v2.1 ∈ KB (baseIdx i) ((eB (baseIdx i)).symm ⟨j, hα_eq⟩) := by
        rw [← htransB (baseIdx i) (baseIdx j) hα_eq ⟨j, rfl⟩]; exact hw2
      rw [hv_eq] at hw2'
      exact Set.disjoint_left.mp (hKB_pw (baseIdx i) hr_ne) hw1 hw2'
    · exact hij (hBA_strip_only i j _ _ (hmemB i s₁ hs₁) (hmemA j s₂ hs₂) hEq.symm).1
    · exact hij (hBA_strip_only j i _ _ (hmemB j s₂ hs₂) (hmemA i s₁ hs₁) hEq).1.symm
    · have hw1 := hmemA i s₁ hs₁; have hw2 := hmemA j s₂ hs₂
      let u2 : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr
        (by linarith [mem_ball_zero_iff.mp (hKA_ball _ _ hw2)])⟩
      dsimp only at hEq; rw [discCoreMap4D_eq_core (C0.C_par (parIdx j)).disc u2] at hEq
      obtain ⟨hc_eq, hu_eq⟩ := hA_strip_clean_core i (parIdx j) u2 _ hw1 hEq
      have hr_ne : rAOf i ≠ (eA (parIdx i)).symm ⟨j, hc_eq⟩ := fun h => by
        have h1 := congrArg (fun k => (eA (parIdx i) k).1) h
        rw [hrA_eq i] at h1
        exact hij (h1.trans (congrArg Subtype.val ((eA (parIdx i)).apply_symm_apply ⟨j, hc_eq⟩)))
      have hw2' : u2.1 ∈ KA (parIdx i) ((eA (parIdx i)).symm ⟨j, hc_eq⟩) := by
        rw [← htransA (parIdx i) (parIdx j) hc_eq ⟨j, rfl⟩]; exact hw2
      rw [hu_eq] at hw2'
      exact Set.disjoint_left.mp (hKA_pw (parIdx i) hr_ne) hw1 hw2'
  obtain ⟨U_vor, hUvor_open, hUvor_cov, hUvor_pw⟩ :=
    s31c_exists_pairwise_disjoint_open_nbhd hC_cl hC_ne hC_lf hC_pw
  -- Closed obstacle avoided by all collar charts.
  let K_col : Set M :=
    s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) ∪
    ⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.whitney l).core
  have hKcol_cl : IsClosed K_col :=
    (s24cStage1Obs_isClosed Qv hLift hFull S1
      (s24cParTorusShellUnion_isClosed Qv hFull.cornerChart_lf)).union
      ((Qv.Q.S.whitney_lf.subset fun l => (Qv.Q.S.whitney l).range_core_subset).isClosed_iUnion
        fun l => (isCompact_range (Qv.Q.S.whitney l).core.continuous).isClosed)
  have hBuild : ∀ i : Idx,
      ∃ (φ_F φ_G : Euc 2 ≃ₜ Euc 2) (ρ_hi : ℝ) (Φ_col : Euc4 → M) (f_raw : Euc 2 → M),
        0 < ρ_hi ∧ ρ_hi < min (εB (baseIdx i)) (εA (parIdx i)) / 2 ∧
        ContDiff ℝ ∞ φ_F ∧ ContDiff ℝ ∞ φ_F.symm ∧
        ContDiff ℝ ∞ φ_G ∧ ContDiff ℝ ∞ φ_G.symm ∧
        φ_F (WithLp.toLp 2 ![(1 : ℝ), 0]) = (vPos i).1 ∧
        φ_F (WithLp.toLp 2 ![(-1 : ℝ), 0]) = (vNeg i).1 ∧
        φ_G (WithLp.toLp 2 ![(0 : ℝ), 1]) = (uPos i).1 ∧
        φ_G (WithLp.toLp 2 ![(0 : ℝ), -1]) = (uNeg i).1 ∧
        (∀ s t : ℝ, |s| ≤ 1 + min (εB (baseIdx i)) (εA (parIdx i)) →
          |t| ≤ min (εB (baseIdx i)) (εA (parIdx i)) →
          φ_F (WithLp.toLp 2 ![s, t]) ∈ KB (baseIdx i) (rBOf i)) ∧
        (∀ t s : ℝ, |s| ≤ 1 + min (εB (baseIdx i)) (εA (parIdx i)) →
          |t| ≤ min (εB (baseIdx i)) (εA (parIdx i)) →
          φ_G (WithLp.toLp 2 ![t, s]) ∈ KA (parIdx i) (rAOf i)) ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_hi parabLensBdry4D) ∧
        Set.InjOn Φ_col (Metric.thickening ρ_hi parabLensBdry4D) ∧
        (∀ z ∈ Metric.thickening ρ_hi parabLensBdry4D,
          Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z)) ∧
        Φ_col '' Metric.thickening ρ_hi parabLensBdry4D ⊆
          ({y : M | dist (r (p₀ i)) (r y) <
            (1 / 4 : ℝ) * extra05_r1SlabClearRadius η_fill (r (p₀ i))} ∩ K_colᶜ ∩ U_vor i) ∧
        (∀ s t : ℝ, |s| ≤ 1 + ρ_hi / 4 → |t| < ρ_hi / 4 →
          Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) =
            discCoreMap4D (M0 (baseIdx i)).disc (φ_F (WithLp.toLp 2 ![s, t]))) ∧
        (∀ t s : ℝ, |s| ≤ 1 + ρ_hi / 4 → |t| < ρ_hi / 4 →
          Φ_col (parabSheetG (WithLp.toLp 2 ![t, s])) =
            discCoreMap4D (C0.C_par (parIdx i)).disc (φ_G (WithLp.toLp 2 ![t, s]))) ∧
        ContinuousOn f_raw parabLens2D ∧
        (∀ p ∈ parabLensBdry2D, f_raw p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
        f_raw '' parabLens2D ⊆
          ({y : M | dist (r (p₀ i)) (r y) <
            (1 / 4 : ℝ) * extra05_r1SlabClearRadius η_fill (r (p₀ i))} ∩
            (extra05_bodyAndNeckSlabObs Qv)ᶜ) := by
    intro i
    let δ₀ : ℝ := min (εB (baseIdx i)) (εA (parIdx i))
    have hδ₀0 : 0 < δ₀ := lt_min (hεB0 (baseIdx i)) (hεA0 (parIdx i))
    have hδ₀_lt : δ₀ < 1 / 4 := (min_le_left _ _).trans_lt ((hεBle _).trans_lt (by norm_num))
    let Shell4 : Set M :=
      {y : M | dist (r (p₀ i)) (r y) < (1 / 4 : ℝ) * extra05_r1SlabClearRadius η_fill (r (p₀ i))}
    have hShell4_open : IsOpen Shell4 :=
      isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
    let U_col : Set M := Shell4 ∩ K_colᶜ ∩ U_vor i
    let U_fill : Set M := Shell4 ∩ (extra05_bodyAndNeckSlabObs Qv)ᶜ
    have hUcol_open : IsOpen U_col := (hShell4_open.inter hKcol_cl.isOpen_compl).inter (hUvor_open i)
    obtain ⟨D_seg, hDseg_bdy, hDseg_disj, hDseg_sm⟩ :=
      (C0.hPair_par_base (parIdx i) (baseIdx i)).fill i.2.2.1
    have hRpos : 0 < extra05_r1SlabClearRadius η_fill (r (p₀ i)) :=
      (extra05_r1SlabClearRadius η_fill).pos _
    have hpre := s24c_r1PreSlab2_eq_div η_fill (r (p₀ i))
    have hDseg_fill : Set.range D_seg ⊆ U_fill := by
      rintro y ⟨w, rfl⟩
      refine ⟨?_, Set.disjoint_left.mp hDseg_disj ⟨w, rfl⟩⟩
      let z0 : BoundaryS1 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)]⟩
      have hp0_mem : p₀ i ∈ Set.range D_seg := by
        refine ⟨boundaryS1ToD2 z0, ?_⟩
        rw [hDseg_bdy z0]
        change (if (0 : ℝ) ≤ (z0.1 : Euc 2) 1 then
          (C0.C_par (parIdx i)).disc.core
            (closedD2Seg (uPos i) (uNeg i) ((1 - (z0.1 : Euc 2) 0) / 2) _ _)
          else _) = p₀ i
        have hz0_0 : (z0.1 : Euc 2) 0 = 1 := rfl
        have hz0_1 : (z0.1 : Euc 2) 1 = 0 := rfl
        rw [ite_eq_left (by rw [hz0_1])]
        have hseg0 : ∀ h0 h1,
            closedD2Seg (uPos i) (uNeg i) ((1 - (z0.1 : Euc 2) 0) / 2) h0 h1 = uPos i :=
          fun h0 h1 => Subtype.ext (by
            change (1 - (1 - (z0.1 : Euc 2) 0) / 2) • (uPos i).1 +
              ((1 - (z0.1 : Euc 2) 0) / 2) • (uNeg i).1 = (uPos i).1
            rw [hz0_0]; norm_num)
        rw [hseg0]; exact hHitPos i
      exact s24c_r1_rawFill_in_shell hp0_mem hDseg_sm _ ⟨w, rfl⟩
    have hB_half_fill : ∀ v : ClosedD2, ‖(v : Euc 2)‖ < 1 / 2 → (M0 (baseIdx i)).disc.core v ∈ U_fill := by
      intro v hv
      refine ⟨?_, fun h => s24c_baseCap0_inner_clear_obs outCaps hClear (baseIdx i) v hv (Or.inl (Or.inl h))⟩
      have hd := s24c_baseCap0_small outCaps (baseIdx i) (p₀ i)
        ((M0 (baseIdx i)).disc.range_core_subset ⟨vPos i, rfl⟩)
        ((M0 (baseIdx i)).disc.core v) ((M0 (baseIdx i)).disc.range_core_subset ⟨v, rfl⟩)
      rw [hpre] at hd; change dist (r (p₀ i)) (r _) < _; linarith
    have hA_half_fill : ∀ u : ClosedD2, ‖(u : Euc 2)‖ < 1 / 2 → (C0.C_par (parIdx i)).disc.core u ∈ U_fill := by
      intro u hu
      refine ⟨?_, fun h => s24c_parCap_inner_clear_obs C0 (parIdx i) u hu (Or.inl (Or.inl h))⟩
      have hp₀_C : p₀ i ∈ Set.range (C0.C_par (parIdx i)).disc.framing := by
        dsimp only [p₀]; rw [← hHitPos i]
        exact (C0.C_par (parIdx i)).disc.range_core_subset ⟨uPos i, rfl⟩
      have hd := C0.hCpar_small (parIdx i) (p₀ i) hp₀_C
        ((C0.C_par (parIdx i)).disc.core u) ((C0.C_par (parIdx i)).disc.range_core_subset ⟨u, rfl⟩)
      rw [hpre] at hd; change dist (r (p₀ i)) (r _) < _; linarith
    have hS1obs_sub : s24cStage1Obs Qv hLift S1 (s24cParTorusShellUnion Qv) ⊆
        extra05_bodyAndNeckSlabObs Qv ∪
        (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
        s24cLocalFillUnion S1 := fun x hx => by
      rcases hx with (hB | hT) | hL
      · exact Or.inl (Or.inl (s24cBaseObs_subset_bodyAndNeckSlab Qv hLift subset_rfl hB))
      · exact Or.inl (Or.inr hT)
      · exact Or.inr hL
    exact s24c_single_collar_and_raw_fill P.orient (M0 (baseIdx i)) (C0.C_par (parIdx i))
      (hPos_half i).2 (hNeg_half i).2 (hPos_half i).1 (hNeg_half i).1
      (hHitPos i).symm (hHitNeg i).symm (hSignPos i) (hSignNeg i)
      (ΦB (baseIdx i) (rBOf i)) (ΦA (parIdx i) (rAOf i))
      (hΦB_cd _ _) (hΦB_inv _ _) (hΦA_cd _ _) (hΦA_inv _ _)
      (by rw [hΦB_0, hrB_eq i]) (by rw [hΦB_1, hrB_eq i])
      (by rw [hΦA_0, hrA_eq i]) (by rw [hΦA_1, hrA_eq i])
      hδ₀0 hδ₀_lt (hKB_ball _ _) (hKA_ball _ _)
      (fun w hw0 hw1 => hKB_strip _ _ w
        ⟨by linarith [hw0.1, min_le_left (εB (baseIdx i)) (εA (parIdx i))],
         by linarith [hw0.2, min_le_left (εB (baseIdx i)) (εA (parIdx i))]⟩
        (hw1.trans (min_le_left _ _)))
      (fun w hw0 hw1 => hKA_strip _ _ w
        ⟨by linarith [hw0.1, min_le_right (εB (baseIdx i)) (εA (parIdx i))],
         by linarith [hw0.2, min_le_right (εB (baseIdx i)) (εA (parIdx i))]⟩
        (hw1.trans (min_le_right _ _)))
      (fun w₁ hw₁ w₂ hw₂ hEq => by
        let w1D : ClosedD2 := ⟨w₁, mem_closedBall_zero_iff.mpr
          (by linarith [mem_ball_zero_iff.mp (hKB_ball _ _ hw₁)])⟩
        rw [discCoreMap4D_eq_core (M0 (baseIdx i)).disc w1D] at hEq
        exact (hB_strip_clean_core i (baseIdx i) w1D w₂ hw₂ hEq).2)
      (fun w₁ hw₁ w₂ hw₂ hEq => by
        let w1D : ClosedD2 := ⟨w₁, mem_closedBall_zero_iff.mpr
          (by linarith [mem_ball_zero_iff.mp (hKA_ball _ _ hw₁)])⟩
        rw [discCoreMap4D_eq_core (C0.C_par (parIdx i)).disc w1D] at hEq
        exact (hA_strip_clean_core i (parIdx i) w1D w₂ hw₂ hEq).2)
      (fun wB hwB wA hwA hEq => (hBA_strip_only i i wB wA hwB hwA hEq).2)
      hUcol_open
      (fun s hs => by
        have hmem : _ ∈ C_circ i := Or.inl ⟨s, hs, rfl⟩
        have hlt : ‖ΦB (baseIdx i) (rBOf i) (WithLp.toLp 2 ![(s + 1) / 2, 0])‖ < 1 / 2 :=
          mem_ball_zero_iff.mp (hKB_ball _ _ (hmemB i s hs))
        let vD : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr (by linarith)⟩
        refine ⟨⟨hC_sub_shell i hmem, ?_⟩, hUvor_cov i hmem⟩
        rw [discCoreMap4D_eq_core (M0 (baseIdx i)).disc vD]
        rintro (hS1 | hWh)
        · exact s24c_baseCap0_inner_clear_obs outCaps hClear (baseIdx i) vD hlt (hS1obs_sub hS1)
        · rcases Set.mem_iUnion.mp hWh with ⟨l, hl⟩
          exact Set.disjoint_left.mp (s24c_baseCap0_disj_whitney outCaps (baseIdx i) l)
            ((M0 (baseIdx i)).disc.range_core_subset ⟨vD, rfl⟩) hl)
      (fun s hs => by
        have hmem : _ ∈ C_circ i := Or.inr ⟨s, hs, rfl⟩
        have hlt : ‖ΦA (parIdx i) (rAOf i) (WithLp.toLp 2 ![(s + 1) / 2, 0])‖ < 1 / 2 :=
          mem_ball_zero_iff.mp (hKA_ball _ _ (hmemA i s hs))
        let uD : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr (by linarith)⟩
        refine ⟨⟨hC_sub_shell i hmem, ?_⟩, hUvor_cov i hmem⟩
        rw [discCoreMap4D_eq_core (C0.C_par (parIdx i)).disc uD]
        rintro (hS1 | hWh)
        · exact s24c_parCap_inner_clear_obs C0 (parIdx i) uD hlt (hS1obs_sub hS1)
        · rcases Set.mem_iUnion.mp hWh with ⟨l, hl⟩
          exact Set.disjoint_left.mp (s24c_parCap_disj_whitney C0 (parIdx i) l)
            ((C0.C_par (parIdx i)).disc.range_core_subset ⟨uD, rfl⟩) hl)
      hB_half_fill hA_half_fill D_seg hDseg_bdy hDseg_fill
  choose φ_F φ_G ρ_hi Φ_col f_raw hρhi0 hρhi_lt_min hφF_cd hφF_inv hφG_cd hφG_inv
    hφF_pos hφF_neg hφG_pos hφG_neg hStripF hStripG hΦ_sm hΦ_inj hΦ_bij hΦ_U
    hΦ_F hΦ_G hf_cont hf_bdry hf_U using hBuild
  let ρ_c : Idx → ℝ := fun i => ρ_hi i / 2
  let δ_strip : Idx → ℝ := fun i => ρ_c i / 8
  have hρc0 : ∀ i, 0 < ρ_c i := fun i => by dsimp only [ρ_c]; linarith [hρhi0 i]
  have hρc_lt_hi : ∀ i, ρ_c i < ρ_hi i := fun i => by dsimp only [ρ_c]; linarith [hρhi0 i]
  have hρhi_lt : ∀ i, ρ_hi i < 1 / 4 := fun i =>
    (hρhi_lt_min i).trans (by linarith [min_le_left (εB (baseIdx i)) (εA (parIdx i)), hεBle (baseIdx i)])
  have hδs0 : ∀ i, 0 < δ_strip i := fun i => by dsimp only [δ_strip]; linarith [hρc0 i]
  have hδs_lt : ∀ i, δ_strip i < ρ_c i / 4 := fun i => by dsimp only [δ_strip]; linarith [hρc0 i]
  have hδs_lt_hi : ∀ i, δ_strip i < ρ_hi i / 4 := fun i => by
    dsimp only [δ_strip, ρ_c]; linarith [hρhi0 i]
  have hδs_le_min : ∀ i, δ_strip i ≤ min (εB (baseIdx i)) (εA (parIdx i)) := fun i => by
    dsimp only [δ_strip, ρ_c]; linarith [hρhi_lt_min i, hρhi0 i]
  refine ⟨{
    Idx := Idx
    hIdx_countable := hIdx_cnt
    parIdx := parIdx
    baseIdx := baseIdx
    uPos := uPos
    uNeg := uNeg
    vPos := vPos
    vNeg := vNeg
    hHitPos := hHitPos
    hHitNeg := hHitNeg
    hPos_half := hPos_half
    hNeg_half := hNeg_half
    hSignPos := hSignPos
    hSignNeg := hSignNeg
    hOppSign := hOppSign
    hCoverHits := hCoverHits
    hIB_fin := hIB_fin
    hIA_fin := hIA_fin
    ρ_c := ρ_c
    ρ_hi := ρ_hi
    hρc0 := hρc0
    hρc_lt_hi := hρc_lt_hi
    hρhi_lt := hρhi_lt
    Φ_col := Φ_col
    hΦ_sm := hΦ_sm
    hΦ_inj := hΦ_inj
    hΦ_bij := hΦ_bij
    φ_F := φ_F
    φ_G := φ_G
    hφF_cd := hφF_cd
    hφF_inv := hφF_inv
    hφG_cd := hφG_cd
    hφG_inv := hφG_inv
    δ_strip := δ_strip
    hδs0 := hδs0
    hδs_lt := hδs_lt
    hφF_pts := fun i => ⟨hφF_pos i, hφF_neg i⟩
    hφG_pts := fun i => ⟨hφG_pos i, hφG_neg i⟩
    hφF_ball := fun i => by
      rintro _ ⟨p, ⟨hp0, hp1⟩, rfl⟩
      have hEq : p = WithLp.toLp 2 ![p 0, p 1] := by ext k; fin_cases k <;> rfl
      rw [hEq]
      exact hKB_ball _ _ (hStripF i (p 0) (p 1) (hp0.trans (by linarith [hδs_le_min i]))
        (hp1.trans (hδs_le_min i)))
    hφG_ball := fun i => by
      rintro _ ⟨p, ⟨hp0, hp1⟩, rfl⟩
      have hEq : p = WithLp.toLp 2 ![p 0, p 1] := by ext k; fin_cases k <;> rfl
      rw [hEq]
      exact hKA_ball _ _ (hStripG i (p 0) (p 1) (hp1.trans (by linarith [hδs_le_min i]))
        (hp0.trans (hδs_le_min i)))
    hΦ_sheetF_hi := hΦ_F
    hΦ_sheetG_hi := hΦ_G
    hΦ_sheetF := fun i s t hs ht =>
      hΦ_F i s t (hs.trans (by linarith [hδs_lt_hi i])) (ht.trans_lt (hδs_lt_hi i))
    hΦ_sheetG := fun i t s hs ht =>
      hΦ_G i t s (hs.trans (by linarith [hδs_lt_hi i])) (ht.trans_lt (hδs_lt_hi i))
    hF_strip_clean := fun i α v s t hs ht hEq => by
      rw [hΦ_F i s t (hs.trans (by linarith [hδs_lt_hi i])) (ht.trans_lt (hδs_lt_hi i))] at hEq
      exact hB_strip_clean_core i α v _
        (hStripF i s t (hs.trans (by linarith [hδs_le_min i])) (ht.trans (hδs_le_min i))) hEq
    hG_strip_clean_global := fun i c u t' s hs ht hEq => by
      rw [hΦ_G i t' s (hs.trans (by linarith [hδs_lt_hi i])) (ht.trans_lt (hδs_lt_hi i))] at hEq
      exact hA_strip_clean_core i c u _
        (hStripG i t' s (hs.trans (by linarith [hδs_le_min i])) (ht.trans (hδs_le_min i))) hEq
    hF_strip_pw := fun i j hij hα => by
      have hr_ne : rBOf i ≠ (eB (baseIdx i)).symm ⟨j, hα.symm⟩ := fun h => by
        have h1 := congrArg (fun k => (eB (baseIdx i) k).1) h
        rw [hrB_eq i] at h1
        exact hij (h1.trans (congrArg Subtype.val ((eB (baseIdx i)).apply_symm_apply ⟨j, hα.symm⟩)))
      refine (hKB_pw (baseIdx i) hr_ne).mono ?_ ?_
      · rintro _ ⟨p, ⟨hp0, hp1⟩, rfl⟩
        have hEq : p = WithLp.toLp 2 ![p 0, p 1] := by ext k; fin_cases k <;> rfl
        rw [hEq]
        exact hStripF i (p 0) (p 1) (hp0.trans (by linarith [hδs_le_min i])) (hp1.trans (hδs_le_min i))
      · rintro _ ⟨p, ⟨hp0, hp1⟩, rfl⟩
        have hEq : p = WithLp.toLp 2 ![p 0, p 1] := by ext k; fin_cases k <;> rfl
        rw [hEq, ← htransB (baseIdx i) (baseIdx j) hα.symm ⟨j, rfl⟩]
        exact hStripF j (p 0) (p 1) (hp0.trans (by linarith [hδs_le_min j])) (hp1.trans (hδs_le_min j))
    hG_strip_pw := fun i j hij hc => by
      have hr_ne : rAOf i ≠ (eA (parIdx i)).symm ⟨j, hc.symm⟩ := fun h => by
        have h1 := congrArg (fun k => (eA (parIdx i) k).1) h
        rw [hrA_eq i] at h1
        exact hij (h1.trans (congrArg Subtype.val ((eA (parIdx i)).apply_symm_apply ⟨j, hc.symm⟩)))
      refine (hKA_pw (parIdx i) hr_ne).mono ?_ ?_
      · rintro _ ⟨p, ⟨hp0, hp1⟩, rfl⟩
        have hEq : p = WithLp.toLp 2 ![p 0, p 1] := by ext k; fin_cases k <;> rfl
        rw [hEq]
        exact hStripG i (p 0) (p 1) (hp1.trans (by linarith [hδs_le_min i])) (hp0.trans (hδs_le_min i))
      · rintro _ ⟨p, ⟨hp0, hp1⟩, rfl⟩
        have hEq : p = WithLp.toLp 2 ![p 0, p 1] := by ext k; fin_cases k <;> rfl
        rw [hEq, ← htransA (parIdx i) (parIdx j) hc.symm ⟨j, rfl⟩]
        exact hStripG j (p 0) (p 1) (hp1.trans (by linarith [hδs_le_min j])) (hp0.trans (hδs_le_min j))
    hG_arc_off_B := fun i α v s hs hEq => by
      rw [hΦ_G i 0 s (by linarith [hρhi0 i]) (by simp [hρhi0 i])] at hEq
      have hwA := hStripG i 0 s
        (by linarith [hs, lt_min (hεB0 (baseIdx i)) (hεA0 (parIdx i))])
        (by simp [le_min (hεB0 (baseIdx i)).le (hεA0 (parIdx i)).le])
      let uD : ClosedD2 := ⟨φ_G i (WithLp.toLp 2 ![0, s]),
        mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp (hKA_ball _ _ hwA)])⟩
      rw [discCoreMap4D_eq_core (C0.C_par (parIdx i)).disc uD] at hEq
      obtain ⟨j, hjc, _, hcases⟩ := hCoverHits α (parIdx i) uD v hEq.symm
      have hu_in : uD.1 ∈ KA (parIdx i) ((eA (parIdx i)).symm ⟨j, hjc⟩) := by
        rcases hcases with ⟨hu, _⟩ | ⟨hu, _⟩
        · exact congrArg Subtype.val hu ▸ (hmem_endptA (parIdx i) j hjc).1
        · exact congrArg Subtype.val hu ▸ (hmem_endptA (parIdx i) j hjc).2
      have hr : (eA (parIdx i)).symm ⟨j, hjc⟩ = rAOf i := by
        by_contra hne; exact Set.disjoint_left.mp (hKA_pw (parIdx i) hne) hu_in hwA
      have hji : j = i :=
        (congrArg Subtype.val ((eA (parIdx i)).apply_symm_apply ⟨j, hjc⟩)).symm.trans
          (by have h := congrArg (fun k => (eA (parIdx i) k).1) hr; rwa [hrA_eq i] at h)
      subst hji
      rcases hcases with ⟨hu, _⟩ | ⟨hu, _⟩
      · have h1 : φ_G j (WithLp.toLp 2 ![0, s]) = φ_G j (WithLp.toLp 2 ![0, 1]) := by
          rw [hφG_pos j]; exact congrArg Subtype.val hu
        have hs1 : s = 1 := by simpa using congrArg (fun p : Euc 2 => p 1) ((φ_G j).injective h1)
        rw [hs1] at hs; norm_num at hs
      · have h1 : φ_G j (WithLp.toLp 2 ![0, s]) = φ_G j (WithLp.toLp 2 ![0, -1]) := by
          rw [hφG_neg j]; exact congrArg Subtype.val hu
        have hs1 : s = -1 := by simpa using congrArg (fun p : Euc 2 => p 1) ((φ_G j).injective h1)
        rw [hs1] at hs; norm_num at hs
    hF_arc_off_T := fun i c u s hs hEq => by
      rw [hΦ_F i s 0 (by linarith [hρhi0 i]) (by simp [hρhi0 i])] at hEq
      have hwB := hStripF i s 0
        (by linarith [hs, lt_min (hεB0 (baseIdx i)) (hεA0 (parIdx i))])
        (by simp [le_min (hεB0 (baseIdx i)).le (hεA0 (parIdx i)).le])
      let vD : ClosedD2 := ⟨φ_F i (WithLp.toLp 2 ![s, 0]),
        mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp (hKB_ball _ _ hwB)])⟩
      rw [discCoreMap4D_eq_core (M0 (baseIdx i)).disc vD] at hEq
      obtain ⟨j, _, hjα, hcases⟩ := hCoverHits (baseIdx i) c u vD hEq
      have hv_in : vD.1 ∈ KB (baseIdx i) ((eB (baseIdx i)).symm ⟨j, hjα⟩) := by
        rcases hcases with ⟨_, hv⟩ | ⟨_, hv⟩
        · exact congrArg Subtype.val hv ▸ (hmem_endptB (baseIdx i) j hjα).1
        · exact congrArg Subtype.val hv ▸ (hmem_endptB (baseIdx i) j hjα).2
      have hr : (eB (baseIdx i)).symm ⟨j, hjα⟩ = rBOf i := by
        by_contra hne; exact Set.disjoint_left.mp (hKB_pw (baseIdx i) hne) hv_in hwB
      have hji : j = i :=
        (congrArg Subtype.val ((eB (baseIdx i)).apply_symm_apply ⟨j, hjα⟩)).symm.trans
          (by have h := congrArg (fun k => (eB (baseIdx i) k).1) hr; rwa [hrB_eq i] at h)
      subst hji
      rcases hcases with ⟨_, hv⟩ | ⟨_, hv⟩
      · have h1 : φ_F j (WithLp.toLp 2 ![s, 0]) = φ_F j (WithLp.toLp 2 ![1, 0]) := by
          rw [hφF_pos j]; exact congrArg Subtype.val hv
        have hs1 : s = 1 := by simpa using congrArg (fun p : Euc 2 => p 0) ((φ_F j).injective h1)
        rw [hs1] at hs; norm_num at hs
      · have h1 : φ_F j (WithLp.toLp 2 ![s, 0]) = φ_F j (WithLp.toLp 2 ![-1, 0]) := by
          rw [hφF_neg j]; exact congrArg Subtype.val hv
        have hs1 : s = -1 := by simpa using congrArg (fun p : Euc 2 => p 0) ((φ_F j).injective h1)
        rw [hs1] at hs; norm_num at hs
    hCol_bdry_pw := fun i j hij =>
      (hUvor_pw hij).mono ((hΦ_U i).trans Set.inter_subset_right)
        ((hΦ_U j).trans Set.inter_subset_right)
    hCol_disj_stage1Obs := fun i => Set.disjoint_left.mpr fun y hy hS =>
      ((hΦ_U i hy).1.2) (Or.inl hS)
    hCol_disj_whitney := fun i l => Set.disjoint_left.mpr fun y hy hW =>
      ((hΦ_U i hy).1.2) (Or.inr (Set.mem_iUnion.mpr ⟨l, hW⟩))
    hCol_shell := fun i y hy => (hΦ_U i hy).1.1
    hShell920_lf := hShell920_lf
    f_raw := f_raw
    hf_raw_cont := hf_cont
    hf_raw_bdry := hf_bdry
    hf_raw_disj_bodyNeckSlab := fun i => Set.disjoint_left.mpr fun y hy hB => (hf_U i hy).2 hB
    hf_raw_shell := fun i p hp => (hf_U i ⟨p, hp, rfl⟩).1
  }⟩

end Round1StepBGlobal

#print axioms s24c_baseCap0_inner_clear_obs
#print axioms s24c_parCap_disj_whitney
#print axioms s24c_parCap_inner_clear_obs
#print axioms s24c_shell920_lf
#print axioms s24c_stageB_collar_and_raw_fill

end Poincare4DModern.Core
