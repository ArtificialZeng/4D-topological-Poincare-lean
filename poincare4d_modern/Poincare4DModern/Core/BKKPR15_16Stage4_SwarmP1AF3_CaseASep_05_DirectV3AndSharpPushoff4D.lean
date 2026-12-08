import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_03B_BReplacementPushoff4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46C_RobustBBRepairObstruction4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_JointCoreEntryClosure4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_03C_InnerCandidateFactory4D

/-!
# CaseASep Module 05: Inner-Only `M_B1` Reduction, Guard-Free Direct V3 Bridges & Sharp Push-Off Converse

Completes the exact positive/negative characterization of B-side cap separation for `Sub2.5`:
1. **Unconditional Inner-Only Reduction of `M_B1` Cleanliness**:
   Using `sep.hM1_hit_inner`, BOTH collective core injectivity of `sep.M_B1` (`caseASep_MB1_inj_iff_inner`)
   and core disjointness `sep.M_B1` vs `sep.M_A1` (`caseASep_MB1_disj_MA1_iff_inner`) reduce
   unconditionally to the strict inner half `{u : ClosedD2 | ‖u‖ < 1/2}`.
2. **Direct `CdxUltra25BInnerCandidateGeom` & Guard-Free V3 Bridges (`CdxUltra25_45/46D`, `CdxUltra25B_03C/07`)**:
   - `caseASep_innerCandidateGeom_of_clean_MB1` & `caseASep_innerCandidateGeom_of_orig_M1_clean`:
     directly inhabit the exact 6-condition `CdxUltra25BInnerCandidateGeom sep` from clean `sep.M_B1`
     (with ZERO hypotheses on original `sep.C_parB`).
   - `caseASep_round1_direct_of_inner_B_cores`, `caseASep_round1_coreEntry_of_clean_MB1`,
     `caseASep_round1_direct_of_clean_MB1`: guard-free literal `V0Round1WitnessV3` closures via
     `CdxUltra25_45` and `CdxUltra25_46D` (no `V0Stage1ClosedLocalFillClear`, no universal
     literal-body factory).
3. **Sharp Converse Obstructions for Small-Offset Parallel Push-Off from Immersed `sep.M_B1`**:
   Via `sep.hM1_hit_inner` + `sep.hM1_hit_transv` + `CdxUltra25_46C`, proves that BOTH `hMB1_inj`
   and `hMB1_disj_MA1` are **strictly necessary** for small-offset parallel push-off:
   - Any `sep.M_B1` self-hit forces ALL sufficiently small-offset `(sep.M_B1 l).swarmParSubCap`
     to retain a self-intersection (`caseASep_MB1_selfHit_forces_small_parSubCap_selfHit`).
   - Any `(k, u) ≠ (l, v)` hit between `sep.M_B1 k` and `sep.M_B1 l` (including `k = l`!) forces
     EVERY pair of sufficiently small-offset parallel subcaps to intersect each other
     (`caseASep_MB1_pairHit_forces_small_parSubCap_pairHit`).
   - Any `sep.M_A1 k` vs `sep.M_B1 l` hit forces ALL sufficiently small-offset parallel subcaps
     of `sep.M_B1 l` to intersect `sep.M_A1 k` (`caseASep_MA1_MB1_hit_forces_small_parSubCap_hit_MA1`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Unconditional Inner-Only Reduction of `M_B1` Core Cleanliness -/

section InnerMB1Reduction

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)

/-- For ANY `sep`, global collective core injectivity of `sep.M_B1` is equivalent to strict
inner-half (`‖u‖ < 1/2 ∧ ‖v‖ < 1/2`) collective core injectivity. -/
theorem caseASep_MB1_inj_iff_inner :
    (∀ k l (u v : ClosedD2),
      (sep.M_B1 k).disc.core u = (sep.M_B1 l).disc.core v → (k, u) = (l, v)) ↔
    (∀ k l (u v : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u = (sep.M_B1 l).disc.core v → (k, u) = (l, v)) := by
  constructor
  · exact fun h k l u v _ _ hEq => h k l u v hEq
  · intro hIn k l u v hEq
    by_contra hne
    have hne' : ((k, true), u) ≠ ((l, true), v) := by
      intro h; apply hne
      exact Prod.ext (congrArg (fun p : (Qv.Q.S.κ × Bool) × ClosedD2 => p.1.1) h)
        (congrArg (fun p : (Qv.Q.S.κ × Bool) × ClosedD2 => p.2) h)
    have ⟨hu, hv⟩ := sep.hM1_hit_inner k l true u v hne' hEq
    exact hne (hIn k l u v hu hv hEq)

/-- For ANY `sep`, global core disjointness of `sep.M_B1` from `sep.M_A1` is equivalent to strict
inner-half (`‖u‖ < 1/2 ∧ ‖v‖ < 1/2`) core disjointness. -/
theorem caseASep_MB1_disj_MA1_iff_inner :
    (∀ k m, Disjoint (Set.range (sep.M_B1 k).disc.core) (Set.range (sep.M_A1 m).disc.core)) ↔
    (∀ k m (u v : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u ≠ (sep.M_A1 m).disc.core v) := by
  constructor
  · intro h k m u v _ _ hEq
    exact Set.disjoint_left.mp (h k m) ⟨u, rfl⟩ ⟨v, hEq.symm⟩
  · intro hIn k m
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨v, hEq⟩
    have hne : ((m, false), v) ≠ ((k, true), u) := by
      intro h
      have hb := congrArg (fun p : (Qv.Q.S.κ × Bool) × ClosedD2 => p.1.2) h
      simp at hb
    have ⟨hv, hu⟩ := sep.hM1_hit_inner m k false v u hne hEq
    exact hIn k m u v hu hv hEq.symm

end InnerMB1Reduction

/-! ## Section 2: Direct `CdxUltra25BInnerCandidateGeom` & Guard-Free V3 Bridges -/

section CandidateAndDirectV3Bridges

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- Direct constructor of `CdxUltra25BInnerCandidateGeom sep` (`CdxUltra25B_03C`) from inner-clean
`sep.M_B1` (ZERO hypotheses on original `sep.C_parB`). -/
theorem caseASep_innerCandidateGeom_of_clean_MB1
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hMB1_inj_in : ∀ k l (u v : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u = (sep.M_B1 l).disc.core v → (k, u) = (l, v))
    (hMB1_disj_MA1_in : ∀ k m (u v : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u ≠ (sep.M_A1 m).disc.core v)
    (hMB1_inner_outerB : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖}))
    (hMA1_inner_outerB : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_A1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖})) :
    CdxUltra25BInnerCandidateGeom sep := by
  have hMB1_inj := (caseASep_MB1_inj_iff_inner sep).mpr hMB1_inj_in
  have hMB1_disj_MA1 := (caseASep_MB1_disj_MA1_iff_inner sep).mpr hMB1_disj_MA1_in
  obtain ⟨sep', ⟨_, hMA1, hMB1, _⟩, hB_core⟩ :=
    caseASep_exists_embedded_B_sep_preserve_base_of_clean_MB1 sep hFull hClear
      hMB1_inj hMB1_disj_MA1 hMB1_inner_outerB hMA1_inner_outerB
  have hCol : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (p : StandardHandle),
      x.2.1.isRight = true → (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (extra05E_sub25_initCap sep' x).disc.framing p =
        (extra05E_sub25_initCap sep x).disc.framing p := by
    rintro ⟨k, ⟨j | j, h⟩⟩ p hx hp
    · simp at hx
    · exact (sep'.hCpar_collar k j h p hp).2.trans (sep.hCpar_collar k j h p hp).2.symm
  refine ⟨extra05E_sub25_initCap sep', hCol, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨k, ⟨j | j, h⟩⟩ hx
    · simp at hx
    · exact (sep'.hCpar_small k j h).2
  · rintro ⟨k, ⟨j | j, h⟩⟩ u hx hu hmem
    · simp at hx
    · have hu_open : (u : Euc 2) ∈ OpenD2 := mem_ball_zero_iff.mpr (by linarith)
      rcases hmem with (hT | hObs) | hCresc
      · rcases mem_iUnion.mp hT with ⟨l, hl⟩
        by_cases hlk : l = k
        · rw [hlk] at hl
          exact Set.disjoint_left.mp (sep'.hCpar_open_disj_ownStage1 k j h).2 ⟨u, hu_open, rfl⟩ hl
        · exact Set.disjoint_left.mp (sep'.hCpar_clear_ext k j h).2 ⟨u, rfl⟩
            (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l, hlk⟩, hl⟩)))
      · exact Set.disjoint_left.mp (sep'.hCpar_open_clear_v0Stage4Obs k j h).2 ⟨u, hu_open, rfl⟩ hObs
      · rcases mem_iUnion.mp hCresc with ⟨m, hm⟩
        exact Set.disjoint_left.mp (sep'.hCpar_open_clear_crescent m k j h).2 ⟨u, hu_open, rfl⟩ hm
  · rintro ⟨k, ⟨j | j, h⟩⟩ u hx _ hmem
    · simp at hx
    · rcases hmem with hExt | hM
      · exact Set.disjoint_left.mp (sep'.hCpar_clear_ext k j h).2 ⟨u, rfl⟩ hExt
      · rcases mem_iUnion.mp hM with ⟨m, hm⟩
        have hdisj := (sep'.hCpar_disj_M1 m k j h).2
        rw [hMA1, hMB1] at hdisj
        exact Set.disjoint_left.mp hdisj ⟨u, rfl⟩ hm
  · intro x y u v hx hy _ _ hEq
    exact hB_core x y u v hx hy hEq
  · intro x y u v hx hy hu hv hEq
    have hEq' : (extra05E_sub25_initCap sep' x).disc.core u =
        (extra05E_sub25_initCap sep' y).disc.core v :=
      hEq.trans (hCol y (v, ⟨0, mem_closedBall_self zero_le_one⟩) hy hv).symm
    have huv : u = v := congrArg Prod.snd (hB_core x y u v hx hy hEq')
    rw [huv] at hu
    linarith

/-- Specialization of `caseASep_innerCandidateGeom_of_clean_MB1` when `sep.M_A1 = capA` and
`sep.M_B1 = capB`: discharges both outer-meridian hypotheses automatically from
`hFull.cap_outer_meridian_disj`. -/
theorem caseASep_innerCandidateGeom_of_orig_M1_clean
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hMA1_eq : sep.M_A1 = outCaps.toF3S2.clean.capA)
    (hMB1_eq : sep.M_B1 = outCaps.toF3S2.clean.capB)
    (hMB1_inj_in : ∀ k l (u v : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u = (sep.M_B1 l).disc.core v → (k, u) = (l, v))
    (hMB1_disj_MA1_in : ∀ k m (u v : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u ≠ (sep.M_A1 m).disc.core v) :
    CdxUltra25BInnerCandidateGeom sep := by
  have hMB1_io : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖}) := by
    intro k l u hu
    rw [hMB1_eq, outCaps.toF3S2.capB_eq_orig k]
    change (Qv.capSmooth k (extra05_capBIdx Qv k)).disc.framing
      (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∉ _
    simpa [extra05_capBIdx] using
      hFull.cap_outer_meridian_disj k l true true (u, ⟨0, mem_closedBall_self zero_le_one⟩) (Or.inr hu)
  have hMA1_io : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_A1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖}) := by
    intro k l u hu
    rw [hMA1_eq, outCaps.capA_core_eq_inner25 k u (by linarith)]
    change (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.framing
      (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∉ _
    simpa [extra05_capAIdx] using
      hFull.cap_outer_meridian_disj k l false true (u, ⟨0, mem_closedBall_self zero_le_one⟩) (Or.inr hu)
  exact caseASep_innerCandidateGeom_of_clean_MB1 sep hFull hClear hMB1_inj_in hMB1_disj_MA1_in
    hMB1_io hMA1_io

/-- Guard-free direct-child `V0Round1WitnessV3` closure (`CdxUltra25_45`) from inner-half B-core
injectivity (NO `V0Stage1ClosedLocalFillClear`, NO universal literal-body factory). -/
theorem caseASep_round1_direct_of_inner_B_cores
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (hIn : ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2),
      x.2.1.isRight = true → y.2.1.isRight = true →
      ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (extra05E_sub25_initCap sep x).disc.core u =
        (extra05E_sub25_initCap sep y).disc.core v → (x, u) = (y, v))
    (hIO : ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2),
      x.2.1.isRight = true → y.2.1.isRight = true →
      ‖(u : Euc 2)‖ < 1 / 2 → (1 / 2 : ℝ) ≤ ‖(v : Euc 2)‖ →
      (extra05E_sub25_initCap sep x).disc.core u ≠
        (extra05E_sub25_initCap sep y).disc.core v)
    (hChild : ∀ (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
        (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
      (Sel : Extra05EPunctureSelection G),
      (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) →
      ∀ (ρ : Qv.Q.S.κ → ℝ)
        (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
        (W : CdxUltra25WideGlobalPlan Sel V ρ)
        (GN : CdxUltra25WideGluedNeckAndOuterData W)
        (B : CdxUltra25WideBodyData GN), Nonempty (CdxUltra25WideDirectCaps B)) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  obtain ⟨G, _, Sel, hSel⟩ := caseASep_exists_B_core_inj_generic_of_inner_B_cores hFull hIn hIO
  have hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false :=
    fun p => hSel p.1 p.2
  exact cdxUltra25_round1_caseA_of_direct_child_provider (Sel := Sel) hFull probe hClear hCaseA
    (hChild G Sel hCaseA)

/-- Guard-free pointwise `CdxUltra25WideCoreEntryCap` (`CdxUltra25_46D`) closure from inner-clean
`sep.M_B1` (ZERO hypotheses on original `sep.C_parB`). -/
theorem caseASep_round1_coreEntry_of_clean_MB1
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (hMB1_inj_in : ∀ k l (u v : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u = (sep.M_B1 l).disc.core v → (k, u) = (l, v))
    (hMB1_disj_MA1_in : ∀ k m (u v : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u ≠ (sep.M_A1 m).disc.core v)
    (hMB1_inner_outerB : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖}))
    (hMA1_inner_outerB : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_A1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖}))
    (hEntry : ∀ (sep' : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
      (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep'.hG_eq))
        (s2bInitCap sep') P.orient (s2bZopen Qv S1) (s2bZcore sep'))
      (Sel : Extra05EPunctureSelection G),
      (∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) →
      ∀ (ρ : Qv.Q.S.κ → ℝ)
        (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
        (W : CdxUltra25WideGlobalPlan Sel V ρ)
        (GN : CdxUltra25WideGluedNeckAndOuterData W)
        (B : CdxUltra25WideBodyData GN),
        (∀ x (j : Fin (B.branch x).g), CdxUltra25WideCoreEntryCap B x ((B.branch x).bA j)) ∧
        (∀ x (j : Fin (B.branch x).g), CdxUltra25WideCoreEntryCap B x ((B.branch x).bB j))) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  have hMB1_inj := (caseASep_MB1_inj_iff_inner sep).mpr hMB1_inj_in
  have hMB1_disj_MA1 := (caseASep_MB1_disj_MA1_iff_inner sep).mpr hMB1_disj_MA1_in
  obtain ⟨sep', G, _, Sel, hSel⟩ := caseASep_exists_B_core_inj_generic_of_clean_MB1 sep hFull hClear.1
    hMB1_inj hMB1_disj_MA1 hMB1_inner_outerB hMA1_inner_outerB
  have hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false :=
    fun p => hSel p.1 p.2
  exact cdxUltra25_round1_caseA_of_direct_child_provider (Sel := Sel) hFull probe hClear hCaseA
    fun ρ V W GN B =>
      let ⟨hA, hB⟩ := hEntry sep' G Sel hCaseA ρ V W GN B
      cdxUltra25_directCaps_of_coreEntry B hA hB

/-- Guard-free `CdxUltra25BSelectedDirectChildLeaf` closure (`CdxUltra25B_07`) from inner-clean
`sep.M_B1`. -/
theorem caseASep_round1_of_clean_MB1_and_selectedDirectChildLeaf
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (hMB1_inj_in : ∀ k l (u v : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u = (sep.M_B1 l).disc.core v → (k, u) = (l, v))
    (hMB1_disj_MA1_in : ∀ k m (u v : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u ≠ (sep.M_A1 m).disc.core v)
    (hMB1_inner_outerB : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖}))
    (hMA1_inner_outerB : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_A1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖}))
    (hChild : CdxUltra25BSelectedDirectChildLeaf) :
    ∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
      Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1) := by
  have hMB1_inj := (caseASep_MB1_inj_iff_inner sep).mpr hMB1_inj_in
  have hMB1_disj_MA1 := (caseASep_MB1_disj_MA1_iff_inner sep).mpr hMB1_disj_MA1_in
  obtain ⟨sep', G, _, Sel, hSel⟩ := caseASep_exists_B_core_inj_generic_of_clean_MB1 sep hFull hClear.1
    hMB1_inj hMB1_disj_MA1 hMB1_inner_outerB hMA1_inner_outerB
  exact cdxUltra25B_sub25V3_on_selected_caseA_direct hChild η_fill Qv hLift hFull outCaps probe
    hε hεA S1 hClear sep' ⟨G, Sel, fun p => hSel p.1 p.2⟩

end CandidateAndDirectV3Bridges

/-! ## Section 3: Sharp Converse Obstructions for Small-Offset Parallel Push-Off from Immersed `sep.M_B1` -/

section SharpPushoffConverse

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private def caseASepPuncInv (u : ClosedD2) : ClosedD2 :=
  ⟨swarmPuncDiskDiffeo2D.toEquiv.symm u.1, by
    rw [mem_closedBall_zero_iff]
    have hnorm := norm_swarmPuncDiskDiffeo2D (swarmPuncDiskDiffeo2D.toEquiv.symm u.1)
    change ‖swarmPuncDiskDiffeo2D.toEquiv (swarmPuncDiskDiffeo2D.toEquiv.symm u.1)‖ = _ at hnorm
    rw [swarmPuncDiskDiffeo2D.toEquiv.apply_symm_apply] at hnorm
    rw [← hnorm]
    exact mem_closedBall_zero_iff.mp u.2⟩

private lemma caseASepPuncInv_continuous : Continuous caseASepPuncInv :=
  (swarmPuncDiskDiffeo2D.contDiff_invFun.continuous.comp continuous_subtype_val).subtype_mk _

private lemma caseASepPuncInv_injective : Function.Injective caseASepPuncInv := by
  intro u v h
  exact Subtype.ext (swarmPuncDiskDiffeo2D.toEquiv.symm.injective (congrArg Subtype.val h))

/-- As the parallel offset `o → 0`, `(C.swarmParSubCap s ho hρ0 hρ).disc.core ∘ caseASepPuncInv`
converges uniformly on `ClosedD2` to `C.disc.core`. -/
lemma caseASep_swarmParSubCap_uniform_close
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (s : Bool) {o ρ : ℝ} (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
      |o| < δ → ∀ u : ClosedD2,
        dist (C.disc.core u) ((C.swarmParSubCap s ho hρ0 hρ).disc.core (caseASepPuncInv u)) < ε := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have hUC : UniformContinuous C.disc.framing :=
    CompactSpace.uniformContinuous_of_continuous C.disc.framing.continuous
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuous_iff.mp hUC ε hε
  refine ⟨δ, hδ0, fun s o ρ ho hρ0 hρ hod u => ?_⟩
  have hEq : (C.swarmParSubCap s ho hρ0 hρ).disc.core (caseASepPuncInv u) =
      C.disc.framing (u, ⟨SwarmV5.swarmCapOffset o, by
        rw [mem_closedBall_zero_iff, SwarmV5.swarmCapOffset_norm]
        exact ho.trans (by norm_num)⟩) := by
    rw [caseASep_swarmParSubCap_core_eq_framing]
    congr 1
    apply Prod.ext
    · exact Subtype.ext (swarmPuncDiskDiffeo2D.toEquiv.apply_symm_apply u.1)
    · rfl
  rw [hEq]
  refine hδ (a := (u, ⟨0, mem_closedBall_self zero_le_one⟩))
    (b := (u, ⟨SwarmV5.swarmCapOffset o, by
      rw [mem_closedBall_zero_iff, SwarmV5.swarmCapOffset_norm]
      exact ho.trans (by norm_num)⟩)) ?_
  rw [Prod.dist_eq, dist_self]
  have hd : dist (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)
      ⟨SwarmV5.swarmCapOffset o, by
        rw [mem_closedBall_zero_iff, SwarmV5.swarmCapOffset_norm]
        exact ho.trans (by norm_num)⟩ = |o| := by
    change dist (0 : Euc2) (SwarmV5.swarmCapOffset o) = |o|
    rw [dist_zero_left, SwarmV5.swarmCapOffset_norm]
  rw [hd, max_eq_right (abs_nonneg o)]
  exact hod

variable [SecondCountableTopology M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- **Sharp Converse (1/3) — Self-Hit Persistence under Small Parallel Push-Off**:
If `sep.M_B1 l` has ANY self-intersection, then EVERY sufficiently small-offset parallel push-off
`(sep.M_B1 l).swarmParSubCap` STILL has a self-intersection (so `hMB1_inj` for `k = l` is strictly
necessary for small-offset push-off). -/
theorem caseASep_MB1_selfHit_forces_small_parSubCap_selfHit
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (l : Qv.Q.S.κ) (u v : ClosedD2) (huv : u ≠ v)
    (hEq : (sep.M_B1 l).disc.core u = (sep.M_B1 l).disc.core v) :
    ∃ δ > 0, ∀ (s : Bool) {o ρ : ℝ} (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
      |o| < δ →
      ∃ a b : ClosedD2, a ≠ b ∧
        ((sep.M_B1 l).swarmParSubCap s ho hρ0 hρ).disc.core a =
          ((sep.M_B1 l).swarmParSubCap s ho hρ0 hρ).disc.core b := by
  have hne : ((l, true), u) ≠ ((l, true), v) := fun h => huv (congrArg Prod.snd h)
  have ⟨hu, hv⟩ := sep.hM1_hit_inner l l true u v hne hEq
  have htr := sep.hM1_hit_transv l l true u v hne hEq
  obtain ⟨ε, hε, hStable⟩ := cdxUltra25_transverse_self_small_repair_hits (sep.M_B1 l) u v huv
    (mem_ball_zero_iff.mpr (by linarith)) (mem_ball_zero_iff.mpr (by linarith)) hEq htr
  obtain ⟨δ, hδ0, hClose⟩ := caseASep_swarmParSubCap_uniform_close (sep.M_B1 l) hε
  refine ⟨δ, hδ0, fun s o ρ ho hρ0 hρ hod => ?_⟩
  let f : C(ClosedD2, M) := ⟨fun w => ((sep.M_B1 l).swarmParSubCap s ho hρ0 hρ).disc.core (caseASepPuncInv w),
    ((sep.M_B1 l).swarmParSubCap s ho hρ0 hρ).disc.core.continuous.comp caseASepPuncInv_continuous⟩
  obtain ⟨a, b, hab, hHit⟩ := hStable f (hClose s ho hρ0 hρ hod)
  exact ⟨caseASepPuncInv a, caseASepPuncInv b, fun h => hab (caseASepPuncInv_injective h), hHit⟩

/-- **Sharp Converse (2/3) — Pair-Hit Persistence under Small Parallel Push-Off**:
If `sep.M_B1 k` and `sep.M_B1 l` have ANY core coincidence `(k, u) ≠ (l, v)` (including `k = l`!),
then EVERY pair of sufficiently small-offset parallel push-offs `(sep.M_B1 k).swarmParSubCap` and
`(sep.M_B1 l).swarmParSubCap` MUST intersect each other. -/
theorem caseASep_MB1_pairHit_forces_small_parSubCap_pairHit
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (k l : Qv.Q.S.κ) (u v : ClosedD2) (hne : (k, u) ≠ (l, v))
    (hEq : (sep.M_B1 k).disc.core u = (sep.M_B1 l).disc.core v) :
    ∃ δ > 0, ∀ (s₁ s₂ : Bool) {o₁ o₂ ρ₁ ρ₂ : ℝ}
      (ho₁ : |o₁| ≤ 1 / 2) (ho₂ : |o₂| ≤ 1 / 2)
      (hρ₁0 : 0 < ρ₁) (hρ₁ : ρ₁ ≤ 1 / 32) (hρ₂0 : 0 < ρ₂) (hρ₂ : ρ₂ ≤ 1 / 32),
      |o₁| < δ → |o₂| < δ →
      ∃ a b : ClosedD2,
        ((sep.M_B1 k).swarmParSubCap s₁ ho₁ hρ₁0 hρ₁).disc.core a =
          ((sep.M_B1 l).swarmParSubCap s₂ ho₂ hρ₂0 hρ₂).disc.core b := by
  have hne' : ((k, true), u) ≠ ((l, true), v) := by
    intro h; apply hne
    exact Prod.ext (congrArg (fun p : (Qv.Q.S.κ × Bool) × ClosedD2 => p.1.1) h)
      (congrArg (fun p : (Qv.Q.S.κ × Bool) × ClosedD2 => p.2) h)
  have ⟨hu, hv⟩ := sep.hM1_hit_inner k l true u v hne' hEq
  have htr := sep.hM1_hit_transv k l true u v hne' hEq
  obtain ⟨ε, hε, hStable⟩ := cdxUltra25_transverse_caps_local_repair_hits (sep.M_B1 k) (sep.M_B1 l) u v
    Metric.isOpen_ball Metric.isOpen_ball Subset.rfl Subset.rfl
    (mem_ball_zero_iff.mpr (by linarith)) (mem_ball_zero_iff.mpr (by linarith)) hEq htr
  obtain ⟨δ₁, hδ₁0, hClose₁⟩ := caseASep_swarmParSubCap_uniform_close (sep.M_B1 k) hε
  obtain ⟨δ₂, hδ₂0, hClose₂⟩ := caseASep_swarmParSubCap_uniform_close (sep.M_B1 l) hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁0 hδ₂0, fun s₁ s₂ o₁ o₂ ρ₁ ρ₂ ho₁ ho₂ hρ₁0 hρ₁ hρ₂0 hρ₂ h1 h2 => ?_⟩
  let f : C(ClosedD2, M) := ⟨fun w => ((sep.M_B1 k).swarmParSubCap s₁ ho₁ hρ₁0 hρ₁).disc.core (caseASepPuncInv w),
    ((sep.M_B1 k).swarmParSubCap s₁ ho₁ hρ₁0 hρ₁).disc.core.continuous.comp caseASepPuncInv_continuous⟩
  let g : C(ClosedD2, M) := ⟨fun w => ((sep.M_B1 l).swarmParSubCap s₂ ho₂ hρ₂0 hρ₂).disc.core (caseASepPuncInv w),
    ((sep.M_B1 l).swarmParSubCap s₂ ho₂ hρ₂0 hρ₂).disc.core.continuous.comp caseASepPuncInv_continuous⟩
  obtain ⟨a, b, _, _, hHit⟩ := hStable f g
    (hClose₁ s₁ ho₁ hρ₁0 hρ₁ (h1.trans_le (min_le_left _ _)))
    (hClose₂ s₂ ho₂ hρ₂0 hρ₂ (h2.trans_le (min_le_right _ _)))
  exact ⟨caseASepPuncInv a, caseASepPuncInv b, hHit⟩

/-- **Sharp Converse (3/3) — `M_A1`-Hit Persistence under Small Parallel Push-Off**:
If `sep.M_A1 k` intersects `sep.M_B1 l`, then EVERY sufficiently small-offset parallel push-off
`(sep.M_B1 l).swarmParSubCap` STILL intersects `sep.M_A1 k` (violating `hCpar_disj_M1`, so
`hMB1_disj_MA1` is strictly necessary for small-offset push-off). -/
theorem caseASep_MA1_MB1_hit_forces_small_parSubCap_hit_MA1
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (k l : Qv.Q.S.κ) (u v : ClosedD2)
    (hEq : (sep.M_A1 k).disc.core u = (sep.M_B1 l).disc.core v) :
    ∃ δ > 0, ∀ (s : Bool) {o ρ : ℝ} (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
      |o| < δ →
      ∃ a b : ClosedD2,
        (sep.M_A1 k).disc.core a = ((sep.M_B1 l).swarmParSubCap s ho hρ0 hρ).disc.core b := by
  have hne : ((k, false), u) ≠ ((l, true), v) := by
    intro h
    have hb := congrArg (fun p : (Qv.Q.S.κ × Bool) × ClosedD2 => p.1.2) h
    simp at hb
  have ⟨hu, hv⟩ := sep.hM1_hit_inner k l false u v hne hEq
  have htr := sep.hM1_hit_transv k l false u v hne hEq
  obtain ⟨ε, hε, hStable⟩ := cdxUltra25_transverse_caps_local_repair_hits (sep.M_A1 k) (sep.M_B1 l) u v
    Metric.isOpen_ball Metric.isOpen_ball Subset.rfl Subset.rfl
    (mem_ball_zero_iff.mpr (by linarith)) (mem_ball_zero_iff.mpr (by linarith)) hEq htr
  obtain ⟨δ, hδ0, hClose⟩ := caseASep_swarmParSubCap_uniform_close (sep.M_B1 l) hε
  refine ⟨δ, hδ0, fun s o ρ ho hρ0 hρ hod => ?_⟩
  let g : C(ClosedD2, M) := ⟨fun w => ((sep.M_B1 l).swarmParSubCap s ho hρ0 hρ).disc.core (caseASepPuncInv w),
    ((sep.M_B1 l).swarmParSubCap s ho hρ0 hρ).disc.core.continuous.comp caseASepPuncInv_continuous⟩
  obtain ⟨a, b, _, _, hHit⟩ := hStable (sep.M_A1 k).disc.core g
    (fun w => by simpa only [dist_self] using hε) (hClose s ho hρ0 hρ hod)
  exact ⟨a, caseASepPuncInv b, hHit⟩

end SharpPushoffConverse

#print axioms caseASep_MB1_inj_iff_inner
#print axioms caseASep_MB1_disj_MA1_iff_inner
#print axioms caseASep_innerCandidateGeom_of_clean_MB1
#print axioms caseASep_innerCandidateGeom_of_orig_M1_clean
#print axioms caseASep_round1_direct_of_inner_B_cores
#print axioms caseASep_round1_coreEntry_of_clean_MB1
#print axioms caseASep_round1_of_clean_MB1_and_selectedDirectChildLeaf
#print axioms caseASep_swarmParSubCap_uniform_close
#print axioms caseASep_MB1_selfHit_forces_small_parSubCap_selfHit
#print axioms caseASep_MB1_pairHit_forces_small_parSubCap_pairHit
#print axioms caseASep_MA1_MB1_hit_forces_small_parSubCap_hit_MA1

end Poincare4DModern.Core
