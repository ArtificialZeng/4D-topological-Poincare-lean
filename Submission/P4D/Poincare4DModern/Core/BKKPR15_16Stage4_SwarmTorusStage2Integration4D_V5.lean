-- AUTO-GENERATED W4 V5 PORT from `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusStage2Integration4D.lean`
-- by AGY #60 (`../tmp/port_torus_v5.py`). Targets `P1AStage4TorusAttachments_v5_canon`.

import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStage1Necks4D_V5
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusRound2Prod_04_PureStage1Closer_V5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-1 / Stage-2 Exact-Dual Integration & Special-Regime Seal
(`BKKPR15_16Stage4_SwarmTorusStage2Integration4D`)

Connects our unconditional Stage-1 ambient neck-insertion theorem
(`SwarmTorusStage1Necks4D.exists_swarmTorusStage1NeckHandoff` and
`exists_swarmTorusStage1NeckHandoff_within_eps`) directly into AGY #46's bug-free,
non-vacuous exact-dual two-round pipeline (`SwarmTorusRound2Prod_04_PureStage1Closer`,
which replaced AGY #33's provably-empty `SwarmTwoRoundCoreUpdateData`):

1. **Unconditional Obligation-1 Elimination (`Obligation2BOnlyReductions`)**:
   - `swarm_torus_v4_canon_of_oblig2B_exact_only`: reduces `P1AStage4TorusAttachments_v5_canon`
     strictly to Obligation 2B (`SwarmTwoRoundBranchResolution` + satisfiable
     `SwarmRound2ExactCoreUpdateData`), with **zero** `hStage1` obligation, **zero** pre-base
     budget, and **zero** vacuity.
   - `swarm_torus_v4_canon_of_oblig2B_routed_only`: reduces `P1AStage4TorusAttachments_v5_canon`
     strictly to routed Stage-2 cap specs (`SwarmRound2RoutedStage2Spec`) + satisfiable
     `SwarmRound2ExactCoreUpdateData`, with **zero** `hStage1` obligation.
2. **Exact Contraction-Neck & Outer-Slab Avoidance (`ExactDualStage1Clearance`)**:
   - `swarm_torus_exactNeckAndSlab_union_closed_and_clear`: proves that the global union
     `⋃ k, swarmRound2ModelExactNeckAndSlab Qv k` of all canonical `η = 1 / 16` contraction necks
     and outer half-collar `w 1 = 0` slabs is closed and avoids every `W_l.core x ≠ Qv.Q.q l`.
   - `exists_swarmTorusStage1NeckHandoff_exactDual_clear`: **unconditional** Stage-1 neck handoff
     (over generic `{η : ControlRadius}`, with no embeddedness hypothesis on `Qv.capSmooth`) whose
     every `.localFill` closed puncture ball (hence every `.localFill` torus), every `.parallelTorus`
     neck compactum `K_n`, and every `.parallelTorus` torus avoids all exact contraction necks and
     all outer half-collar `w 1 = 0` slabs, and whose retained bases, local-fill balls, and neck
     compacta avoid all original `Qv.capSmooth` framings.
   - `exists_swarmTorusStage1_firstSphereFactory`: constructs **BKKPR Prop. 16.2 Fig. 16.9**
     (simultaneous Stage-1 embedded tubing `S1` within arbitrary `ε > 0` PLUS the first exact
     contraction dual sphere family `S : ∀ k, SwarmGuideContractionSphere Qv k _`) avoiding every
     Stage-1 torus, every local-fill closed ball, every foreign Stage-1 retained base, and every
     outer collar — with **zero** embeddedness hypothesis on `Qv.capSmooth` (requiring only that
     each original B-cap open core avoids its own 4D `body.thickening`).
3. **Unconditional Embedded-Cap Regime Closure (`EmbeddedCapUnconditionalClosure`)**:
   - `swarm_torus_v4_canon_of_embedded_caps_uncond`: closes `P1AStage4TorusAttachments_v5_canon`
     unconditionally whenever the original transverse caps `Qv.capSmooth` have injective,
     pairwise-disjoint framings whose open discs avoid their own 4D `body.thickening` — with
     **zero** hypothesis on `S1`, `D`, `M_B`, or `hStage2`, and allowing arbitrarily many
     transverse self- and cross-intersections among the Whitney discs `Qv.Q.S.whitney`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Pure Obligation-2B Reductions (Obligation 1 Unconditionally Discharged) -/

section Obligation2BOnlyReductions

private lemma s2i_stage1_within_eps_parIdx
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (ε : SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ S1 : SwarmTorusStage1NeckHandoff Qv hLift,
      ∀ x : SwarmStage1ParPunctureIdx S1,
        let l := S1.parTorusLabel x.1 x.2.1 x.2.2
        let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
        let ρ := S1.parTorusRho x.1 x.2.1 x.2.2
        0 < α ∧ α ≤ 1 / 200 ∧ ρ ≤ α / 8 ∧
        |8 * α| < ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩ ∧
        |-(8 * α)| < ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩ := by
  obtain ⟨S1, hS1⟩ := exists_swarmTorusStage1NeckHandoff_within_eps Qv hLift ε hε
  refine ⟨S1, fun x => ?_⟩
  rcases x with ⟨k, j, hj⟩
  have hk := hS1 k j
  cases hkind : S1.kind k j with
  | localFill =>
      exact False.elim (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hkind] at hj)
  | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
      rw [hkind] at hk
      obtain ⟨hl, _, hαe, hρe⟩ := S1.parTorus_eq_of_kind k j hkind hj
      dsimp only
      rw [hl, hαe, hρe]
      exact hk

/-- **Pure Obligation-2B Exact Two-Round Reduction (`swarm_torus_v4_canon_of_oblig2B_exact_only`)**:
Discharges Obligation 1 (`hStage1`) unconditionally via `exists_swarmTorusStage1NeckHandoff_within_eps`
and plugs directly into `swarm_round2Prod_torus_v4_canon_of_exact_twoRound`.
Leaves strictly Obligation 2B (`SwarmTwoRoundBranchResolution` + non-vacuous
`SwarmRound2ExactCoreUpdateData`) with zero pre-base budget. -/
theorem swarm_torus_v4_canon_of_oblig2B_exact_only
    (hStage2_exact : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv)
      (ε : SwarmV4CapLabel Qv → ℝ) (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
      (F : SwarmSelectedParSubcapFamily Qv ε)
      (_hIdx : F.Idx = SwarmCombinedCapIdx S1)
      (pair : ∀ a b : F.Idx,
        SwarmFilledPairing r (stage4LoopFillRadius_A3 η_fill) Qv.Q.bodyObstacle_v4
          (F.cap a).disc.core (F.cap b).disc.core
          {p : ClosedD2 × ClosedD2 |
            (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
            (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
      (Z_fill : Set M),
      IsClosed Z_fill →
      Disjoint Z_fill Qv.Q.bodyObstacle_v4 →
      (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
          (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
          (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
              p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
              ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
          Set.range D ⊆ Z_fill ∧
          HasControlDiameter r (stage4LoopFillRadius_A3 η_fill) (Set.range D)) →
      (∀ (n : Qv.Q.S.κ → ℕ) (a_cap : Qv.Q.S.κ → ℝ), (∀ l, 0 < a_cap l) →
        ∃ (α : ∀ l, Fin (n l) → ℝ) (w : Qv.Q.S.κ → ℝ),
          (∀ l, 0 < w l) ∧
          (∀ l i, 0 < α l i ∧ α l i ≤ a_cap l ∧ α l i ≤ 1 / 200 ∧ w l ≤ α l i / 8) ∧
          ∀ (sgn : ∀ l, Fin (n l) → Bool) (ρ : ∀ l, Fin (n l) → ℝ)
            (hρ0 : ∀ l i, 0 < ρ l i), (∀ l i, ρ l i ≤ w l) →
            ∃ (hα : ∀ l i, |α l i| ≤ 1 / 16) (hρ : ∀ l i, ρ l i ≤ 1 / 32)
              (t : ∀ l i, SwarmLiftedParallelTorus Qv l (sgn l i) (α l i) (ρ l i)
                (hα l i) (hρ0 l i) (hρ l i)),
              Pairwise (fun a b : Σ l, Fin (n l) =>
                Disjoint ((t a.1 a.2).torusMap '' swarmFullThickTorus4D)
                  ((t b.1 b.2).torusMap '' swarmFullThickTorus4D)) ∧
              (∀ l i (x : SwarmStage1ParPunctureIdx S1)
                  (hαx : |S1.parTorusAlpha x.1 x.2.1 x.2.2| ≤ 1 / 16)
                  (hρx0 : 0 < S1.parTorusRho x.1 x.2.1 x.2.2)
                  (hρx : S1.parTorusRho x.1 x.2.1 x.2.2 ≤ 1 / 32),
                Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
                  ((swarmLiftParTorus Qv hLift (S1.parTorusLabel x.1 x.2.1 x.2.2)
                    (S1.parTorusSgn x.1 x.2.1 x.2.2) hαx hρx0 hρx).torusMap ''
                      swarmFullThickTorus4D)) ∧
              (∀ l i (η_n : ℝ),
                Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
                  ((fun u : SphereS2 => (Qv.Q.cornerChart l).chart.scaledEmbed
                    (swarmBlendNeckShifted η_n (u.1, 0))) '' swarmContractionNeck)) ∧
              (∀ l i, Disjoint ((t l i).torusMap '' swarmFullThickTorus4D) Z_fill)) →
      ∃ R : SwarmTwoRoundBranchResolution S1 (swarmGuidePieceRadius η_fill),
        ∀ (S2_r1 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill)),
          (∀ k j, (S2_r1.GA k j).bodyCarrier ⊆ R.totalBodyEnv k (.inl j)) →
          (∀ k j, (S2_r1.GB k j).bodyCarrier ⊆ R.totalBodyEnv k (.inr j)) →
          (∀ k j, (S2_r1.GA k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inl j)) →
          (∀ k j, (S2_r1.GB k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inr j)) →
          Nonempty (SwarmRound2ExactCoreUpdateData
            (η_branch := swarmGuidePieceRadius η_fill)
            (η_capB := chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega))
            S2_r1)) :
    P1AStage4TorusAttachments_v5_canon :=
  swarm_round2Prod_torus_v4_canon_of_exact_twoRound
    (fun _ _ _ _ _ _ _ _ _ _ Qv hLift ε hε =>
      s2i_stage1_within_eps_parIdx Qv hLift ε (fun i => (hε i).1))
    hStage2_exact

/-- **Pure Obligation-2B Routed Two-Round Reduction (`swarm_torus_v4_canon_of_oblig2B_routed_only`)**:
Discharges Obligation 1 (`hStage1`) unconditionally via `exists_swarmTorusStage1NeckHandoff_within_eps`
and plugs directly into `swarm_torus_v4_canon_of_pure_stage1_only`.
Leaves strictly the routed multi-punctured Stage-2 cap spec (`SwarmRound2RoutedStage2Spec`) +
non-vacuous Round-2 `SwarmRound2ExactCoreUpdateData`. -/
theorem swarm_torus_v4_canon_of_oblig2B_routed_only
    (hOblig2B : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv)
      (ε : SwarmV4CapLabel Qv → ℝ) (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
      (F : SwarmSelectedParSubcapFamily Qv ε)
      (_hIdx : F.Idx = SwarmCombinedCapIdx S1)
      (pair : ∀ a b : F.Idx,
        SwarmFilledPairing r (stage4LoopFillRadius_A3 η_fill) Qv.Q.bodyObstacle_v4
          (F.cap a).disc.core (F.cap b).disc.core
          {p : ClosedD2 × ClosedD2 |
            (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
            (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
      (Z_fill : Set M),
      IsClosed Z_fill →
      Disjoint Z_fill Qv.Q.bodyObstacle_v4 →
      (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
          (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
          (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
              p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
              ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
          Set.range D ⊆ Z_fill ∧
          HasControlDiameter r (stage4LoopFillRadius_A3 η_fill) (Set.range D)) →
      (∀ (n : Qv.Q.S.κ → ℕ) (a_cap : Qv.Q.S.κ → ℝ), (∀ l, 0 < a_cap l) →
        ∃ (α : ∀ l, Fin (n l) → ℝ) (w : Qv.Q.S.κ → ℝ),
          (∀ l, 0 < w l) ∧
          (∀ l i, 0 < α l i ∧ α l i ≤ a_cap l ∧ α l i ≤ 1 / 200 ∧ w l ≤ α l i / 8) ∧
          ∀ (sgn : ∀ l, Fin (n l) → Bool) (ρ : ∀ l, Fin (n l) → ℝ)
            (hρ0 : ∀ l i, 0 < ρ l i), (∀ l i, ρ l i ≤ w l) →
            ∃ (hα : ∀ l i, |α l i| ≤ 1 / 16) (hρ : ∀ l i, ρ l i ≤ 1 / 32)
              (t : ∀ l i, SwarmLiftedParallelTorus Qv l (sgn l i) (α l i) (ρ l i)
                (hα l i) (hρ0 l i) (hρ l i)),
              Pairwise (fun a b : Σ l, Fin (n l) =>
                Disjoint ((t a.1 a.2).torusMap '' swarmFullThickTorus4D)
                  ((t b.1 b.2).torusMap '' swarmFullThickTorus4D)) ∧
              (∀ l i (x : SwarmStage1ParPunctureIdx S1)
                  (hαx : |S1.parTorusAlpha x.1 x.2.1 x.2.2| ≤ 1 / 16)
                  (hρx0 : 0 < S1.parTorusRho x.1 x.2.1 x.2.2)
                  (hρx : S1.parTorusRho x.1 x.2.1 x.2.2 ≤ 1 / 32),
                Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
                  ((swarmLiftParTorus Qv hLift (S1.parTorusLabel x.1 x.2.1 x.2.2)
                    (S1.parTorusSgn x.1 x.2.1 x.2.2) hαx hρx0 hρx).torusMap ''
                      swarmFullThickTorus4D)) ∧
              (∀ l i (η_n : ℝ),
                Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
                  ((fun u : SphereS2 => (Qv.Q.cornerChart l).chart.scaledEmbed
                    (swarmBlendNeckShifted η_n (u.1, 0))) '' swarmContractionNeck)) ∧
              (∀ l i, Disjoint ((t l i).torusMap '' swarmFullThickTorus4D) Z_fill)) →
      ∃ sp : SwarmRound2RoutedStage2Spec S1 (swarmGuidePieceRadius η_fill),
        ∀ (S2_r1 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill)),
          (∀ k j (h : S1.isParTorus k (j.cast (sp.hG_eq k))),
            (S2_r1.GA k j).bodyCarrier ⊆ (sp.choiceA k j h).bodyEnv ∧
            (S2_r1.GA k j).openCapsCarrier ⊆ (sp.choiceA k j h).openCapsEnv) →
          (∀ k j (h : S1.isParTorus k (j.cast (sp.hG_eq k))),
            (S2_r1.GB k j).bodyCarrier ⊆ (sp.choiceB k j h).bodyEnv ∧
            (S2_r1.GB k j).openCapsCarrier ⊆ (sp.choiceB k j h).openCapsEnv) →
          Nonempty (SwarmRound2ExactCoreUpdateData
            (η_branch := swarmGuidePieceRadius η_fill)
            (η_capB := chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega))
            S2_r1)) :
    P1AStage4TorusAttachments_v5_canon :=
  swarm_torus_v4_canon_of_pure_stage1_only
    (fun _ _ _ _ _ _ _ _ _ _ Qv hLift ε hε =>
      s2i_stage1_within_eps_parIdx Qv hLift ε (fun i => (hε i).1))
    hOblig2B

end Obligation2BOnlyReductions

/-! ## Section 2: Unconditional Exact-Dual Stage-1 Clearance & First Sphere Factory -/

section ExactDualStage1Clearance

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma s2i_locallyFinite_union {α : Type*} {f g : α → Set M}
    (hf : LocallyFinite f) (hg : LocallyFinite g) :
    LocallyFinite (fun a => f a ∪ g a) := fun x => by
  obtain ⟨U, hU, hfinU⟩ := hf x
  obtain ⟨V, hV, hfinV⟩ := hg x
  refine ⟨U ∩ V, Filter.inter_mem hU hV, (hfinU.union hfinV).subset ?_⟩
  rintro a ⟨y, hyf | hyg, hyU, hyV⟩
  · exact Or.inl ⟨y, hyf, hyU⟩
  · exact Or.inr ⟨y, hyg, hyV⟩

private lemma s2i_neck_sub_closedTorusCarrier
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv) (k : Qv.Q.S.κ) :
    ((fun u : SphereS2 => (Qv.Q.cornerChart k).chart.scaledEmbed
        (swarmBlendNeckShifted (1 / 16) (u.1, 0))) '' swarmContractionNeck) ⊆
      Qv.swarmClosedTorusCarrier k := by
  rintro _ ⟨u, hu, rfl⟩
  rcases swarmBlendNeckShifted_core_mem_body_or_puncture (1 / 16) hu with hB | ⟨p, hp⟩
  · left; rw [hLift.body_thickening_eq k]; exact ⟨_, hB, rfl⟩
  · right; exact ⟨p, by rw [hLift.puncture_framing_eq k p, hp]⟩

private lemma s2i_neck_mem_closedBall4 {u : SphereS2} (hu : u ∈ swarmContractionNeck) :
    swarmBlendNeckShifted (1 / 16) (u.1, 0) ∈ Metric.closedBall (0 : Euc4) 4 := by
  rcases swarmBlendNeckShifted_core_mem_body_or_puncture (1 / 16) hu with hB | ⟨p, hp⟩
  · exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (swarmModelStage_thickening_subset_ball2 hB))
  · rw [← hp, ← swarmModelPuncture.extMap_eq]
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (swarmModelPunctureExt_mem_ball2 (handleToEuc4 p)))

private lemma s2i_slab_sub_capB
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    ((Qv.Q.cornerChart k).chart.scaledEmbed ''
      (swarmModelMeridianB.framing ''
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})) ⊆
      Set.range (Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing := by
  rintro _ ⟨_, ⟨p, ⟨hp_half, _⟩, rfl⟩, rfl⟩
  refine ⟨p, ?_⟩
  rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar k p hp_half]

private lemma s2i_exactNeckAndSlab_isCompact
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    IsCompact (swarmRound2ModelExactNeckAndSlab Qv k) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hNeck_cpt : IsCompact swarmContractionNeck := by
    have hcl : IsClosed swarmContractionNeck :=
      isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs
        continuous_const
    exact hcl.isCompact
  have hNeck_img : IsCompact ((fun u : SphereS2 => (Qv.Q.cornerChart k).chart.scaledEmbed
      (swarmBlendNeckShifted (1 / 16) (u.1, 0))) '' swarmContractionNeck) := by
    refine hNeck_cpt.image_of_continuousOn ?_
    have hcont_shift : Continuous (fun u : SphereS2 => swarmBlendNeckShifted (1 / 16) (u.1, 0)) :=
      (contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp
        (continuous_subtype_val.prodMk continuous_const)
    have hcont_emb : ContinuousOn (Qv.Q.cornerChart k).chart.scaledEmbed (Metric.closedBall (0 : Euc4) 4) :=
      (Qv.Q.cornerChart k).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart k).scale_four.le
    exact hcont_emb.comp hcont_shift.continuousOn (fun _ hu => s2i_neck_mem_closedBall4 hu)
  have hSlab_dom : IsCompact
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
      (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_snd)) continuous_const)).isCompact
  have hSlab_img : IsCompact ((Qv.Q.cornerChart k).chart.scaledEmbed ''
      (swarmModelMeridianB.framing ''
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})) := by
    have hEq : (Qv.Q.cornerChart k).chart.scaledEmbed ''
        (swarmModelMeridianB.framing ''
          {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) =
        (Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing ''
          {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} := by
      ext y; constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact ⟨p, hp, by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar k p hp.1]⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨swarmModelMeridianB.framing p, ⟨p, hp, rfl⟩,
          by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar k p hp.1]⟩
    rw [hEq]
    exact hSlab_dom.image (Qv.capSmooth k _).disc.framing.continuous
  exact hNeck_img.union hSlab_img

private lemma s2i_closedTorusCarrier_lf
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) :
    LocallyFinite Qv.swarmClosedTorusCarrier :=
  Qv.swarm_corner_balls_lf.subset fun k =>
    (Set.union_subset (Qv.Q.body_chart k) (Qv.Q.puncture_chart k)).trans
      ((Qv.Q.clifford k).tubNhd_subset.trans
        ((Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le))

/-- The global union `⋃ k, swarmRound2ModelExactNeckAndSlab Qv k` of all canonical `η = 1 / 16`
contraction necks and outer half-collar `w 1 = 0` slabs is closed and misses every Whitney core
point other than the private hits `Qv.Q.q l`. -/
theorem swarm_torus_exactNeckAndSlab_union_closed_and_clear
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv) :
    IsClosed (⋃ k : Qv.Q.S.κ, swarmRound2ModelExactNeckAndSlab Qv k) ∧
    (∀ l (x : ClosedD2), (Qv.Q.S.whitney l).core x ≠ Qv.Q.q l →
      (Qv.Q.S.whitney l).core x ∉ ⋃ k : Qv.Q.S.κ, swarmRound2ModelExactNeckAndSlab Qv k) := by
  have hlf_tor : LocallyFinite Qv.swarmClosedTorusCarrier := s2i_closedTorusCarrier_lf Qv
  have hlf_capB : LocallyFinite (fun k : Qv.Q.S.κ =>
      Set.range (Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing) :=
    Qv.Q.transverse_lf.subset fun k _ ⟨p, hp⟩ => by
      rw [Qv.capSmooth_eq] at hp
      exact Or.inr (Set.mem_iUnion.mpr ⟨(0 : Fin 1).cast (Qv.Q.genus_one k).symm, p, hp⟩)
  have hlf : LocallyFinite (fun k : Qv.Q.S.κ => swarmRound2ModelExactNeckAndSlab Qv k) :=
    (s2i_locallyFinite_union hlf_tor hlf_capB).subset fun k =>
      Set.union_subset_union (s2i_neck_sub_closedTorusCarrier Qv hLift k) (s2i_slab_sub_capB Qv k)
  refine ⟨hlf.isClosed_iUnion fun k => (s2i_exactNeckAndSlab_isCompact Qv k).isClosed, ?_⟩
  intro l x hneq hmem
  rcases Set.mem_iUnion.mp hmem with ⟨k, hNeck | hSlab⟩
  · have hmem_cl : (Qv.Q.S.whitney l).core x ∈ Qv.swarmClosedTorusCarrier k :=
      s2i_neck_sub_closedTorusCarrier Qv hLift k hNeck
    have hlk : l = k := by
      by_contra hne
      exact Set.disjoint_left.mp
        (Qv.swarm_closed_torus_carrier_foreign_whitney_clear k l (Ne.symm hne))
        hmem_cl ⟨x, rfl⟩
    subst hlk
    rcases hNeck with ⟨u, hu, huEq⟩
    have hQ := Qv.body_own_whitney_model l ⟨⟨x, rfl⟩, hmem_cl⟩
    rcases hQ with ⟨w, ⟨hwQ, hw4⟩, hwEq⟩
    have hInj := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
    have hweq : swarmBlendNeckShifted (1 / 16) (u.1, 0) = w :=
      hInj (s2i_neck_mem_closedBall4 hu) hw4 (huEq.trans hwEq.symm)
    have hu_pole : u = swarmContractionHitPole :=
      (swarmBlendNeckShifted_inter_whitneyQuarter_iff (1 / 16) hu).mp (hweq.symm ▸ hwQ)
    obtain ⟨_, _, hq_eq, _⟩ := Qv.Q.body_transverse l
    apply hneq
    rw [← huEq, hu_pole]
    dsimp only
    rw [swarmBlendNeckShifted_hitPole (1 / 16), ← hq_eq]
  · have hcap := s2i_slab_sub_capB Qv k hSlab
    rw [Qv.capSmooth_eq] at hcap
    exact Set.disjoint_left.mp
      (Qv.Q.final_cap_whitney_clear k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)))
      hcap (Set.mem_iUnion.mpr ⟨l, x, rfl⟩)

/-- **Unconditional Exact-Dual Stage-1 Neck Handoff (`exists_swarmTorusStage1NeckHandoff_exactDual_clear`)**:
For arbitrary positive offset/width/band/thinning caps and arbitrary extra closed obstacle `Z_extra`
avoiding `⋃ l, W_l.core '' {‖x‖ < 1/2 ∧ W_l.core x ≠ Qv.Q.q l}`, produces `S1` whose:
- `.localFill` closed puncture balls (and hence full `.localFill` tori) avoid `Z_extra`, all
  canonical contraction necks & outer half-collar `w 1 = 0` slabs, and all `Qv.capSmooth` framings;
- `.parallelTorus` neck compacta `K_n` avoid the same full union;
- `.parallelTorus` full tori `(S1.t l).torusMap j '' modelPuncturedTorus4D` avoid ALL canonical
  contraction necks & outer half-collar `w 1 = 0` slabs (`k = l` and `k ≠ l`) AND all foreign
  original cap framings (`k ≠ l_target`);
- retained bases avoid all original `Qv.capSmooth` framings. -/
theorem exists_swarmTorusStage1NeckHandoff_exactDual_clear
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (α_cap ρ_cap : Qv.Q.S.κ → ℝ)
    (hα_cap : ∀ l, 0 < α_cap l) (hρ_cap : ∀ l, 0 < ρ_cap l)
    (a_min : Qv.Q.S.κ → ℝ) (ha_min : ∀ k, a_min k < 1 / 2)
    (ρ_min_cap : Qv.Q.S.κ → ℝ) (hρ_min_cap : ∀ k, 0 < ρ_min_cap k)
    {Z_extra : Set M} (hZ_closed : IsClosed Z_extra)
    (hZ_clear : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < 1 / 2 →
      (Qv.Q.S.whitney l).core x ≠ Qv.Q.q l → (Qv.Q.S.whitney l).core x ∉ Z_extra) :
    let Z_exact : Set M := ⋃ k : Qv.Q.S.κ, swarmRound2ModelExactNeckAndSlab Qv k
    let Z_caps : Set M := ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
      Set.range (Qv.capSmooth m c).disc.framing
    ∃ S1 : SwarmTorusStage1NeckHandoff Qv hLift,
      (∀ k, a_min k ≤ S1.B.a k) ∧
      (∀ k, (S1.ρ k).1 ≤ ρ_min_cap k) ∧
      (∀ k j, match S1.kind k j with
        | .localFill .. =>
            Disjoint
              ((S1.B.base k).F (S1.ρ k) '' (handleToEuc4 '' {p : StandardHandle |
                ‖(p.1 : Euc 2) - (swarmS1Choice Qv k).u j‖ ≤ (S1.δ k).1 j}))
              (Z_extra ∪ Z_exact ∪ Z_caps) ∧
            Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D)
              (Z_extra ∪ Z_exact ∪ Z_caps)
        | .parallelTorus l sgn α ρ_par hα hρ0 hρ _ _ =>
            0 < α ∧ α ≤ α_cap l ∧ α ≤ 1 / 200 ∧
            ρ_par ≤ ρ_cap l ∧ ρ_par ≤ α / 8 ∧
            (∃ K_n : Set M, IsCompact K_n ∧
              (S1.t k).torusMap j '' modelPuncturedTorus4D ⊆
                K_n ∪ (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D ∧
              Disjoint K_n (Z_extra ∪ Z_exact ∪ Z_caps)) ∧
            Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) Z_exact ∧
            (∀ m (c : PreparedCapIndex (Qv.Q.transverseSurface m)), m ≠ l →
              Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D)
                (Set.range (Qv.capSmooth m c).disc.framing))) ∧
      (∀ k m c, Disjoint (S1.B.swarmRetainedBase S1.ρ k)
        (Set.range (Qv.capSmooth m c).disc.framing)) := by
  intro Z_exact Z_caps
  obtain ⟨hZe_cl, hZe_clear⟩ := swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift
  obtain ⟨S1, ha, hρ, hkind, hBase⟩ := exists_swarmTorusStage1NeckHandoff Qv hLift
    α_cap ρ_cap hα_cap hρ_cap a_min ha_min ρ_min_cap hρ_min_cap
    (hZ_closed.union hZe_cl)
    (fun l x hx hnq hmem => hmem.elim (hZ_clear l x hx hnq) (hZe_clear l x hnq))
  refine ⟨S1, ha, hρ, fun k j => ?_, hBase⟩
  have hkj := hkind k j
  cases hk : S1.kind k j with
  | localFill V fill htor_eq _ _ _ _ _ =>
      rw [hk] at hkj
      refine ⟨hkj, ?_⟩
      rw [htor_eq]
      exact hkj.mono_left fill.htor_sub
  | parallelTorus l sgn α ρ_par hα hρ0 hρ hA hB =>
      rw [hk] at hkj
      obtain ⟨hα0, hαle, hα200, hρle, hρ8, K_n, hKn_cpt, hsub, hKn_disj⟩ := hkj
      refine ⟨hα0, hαle, hα200, hρle, hρ8, ⟨K_n, hKn_cpt, hsub, hKn_disj⟩, ?_, ?_⟩
      · refine (Disjoint.union_left
          (hKn_disj.mono_right (Set.subset_union_right.trans Set.subset_union_left)) ?_).mono_left hsub
        rw [Set.disjoint_iUnion_right]; intro m
        refine Disjoint.union_right ?_ ?_
        · exact swarm_round2Prod_parTorus_disjoint_all_exactContractionNecks
            Qv hLift m l sgn hα0 hα200 hρ0 hρ8 (1 / 16)
        · let jB : PreparedCapIndex (Qv.Q.transverseSurface m) :=
            Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one m).symm)
          have hSlabEq : (Qv.Q.cornerChart m).chart.scaledEmbed ''
              (swarmModelMeridianB.framing ''
                {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) =
              (Qv.capSmooth m jB).disc.framing ''
                {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} := by
            ext y; constructor
            · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
              exact ⟨p, hp, by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar m p hp.1]⟩
            · rintro ⟨p, hp, rfl⟩
              exact ⟨swarmModelMeridianB.framing p, ⟨p, hp, rfl⟩,
                by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar m p hp.1]⟩
          rw [hSlabEq]
          exact swarm_round2Prod_parTorus_disjoint_all_capB_collarSlab Qv hLift m l
            (Qv.capSmooth m jB)
            (fun p hp => by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar m p hp])
            sgn hα0 hα200 hρ0 hρ8
      · intro m c hml
        refine (Disjoint.union_left
          (hKn_disj.mono_right ((Set.subset_iUnion₂ m c).trans Set.subset_union_right)) ?_).mono_left hsub
        have hT := (swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).subset_body_union_puncture
        have hD : Disjoint
            ((Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing)
            (Set.range (Qv.capSmooth m c).disc.framing) := by
          rw [Qv.capSmooth_eq m c]
          exact Disjoint.union_left
            (Qv.cap_foreign_body_clear m l hml c).symm
            (Qv.cap_puncture_clear m l c).symm
        exact hD.mono_left hT

private lemma s2i_torus_disj_ownCapB_core_of_openClear
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    (hOwnB_clear :
      Disjoint
        ((Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).disc.core ''
          {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
        (Qv.Q.transverseSurface l).body.thickening) :
    Disjoint
      ((swarmLiftParTorus Qv hLift l sgn
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
        swarmFullThickTorus4D)
      (Set.range (Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).disc.core) := by
  let jB : PreparedCapIndex (Qv.Q.transverseSurface l) :=
    Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)
  rw [Set.disjoint_left]
  rintro y hyT ⟨x, hx⟩
  by_cases hhalf : (1 / 2 : ℝ) ≤ ‖(x : Euc 2)‖
  · have hSlab := swarm_round2Prod_parTorus_disjoint_all_capB_collarSlab Qv hLift l l
      (Qv.capSmooth l jB)
      (fun p hp => by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar l p hp])
      sgn hα0 hα200 hρ0 hρ8
    exact Set.disjoint_left.mp hSlab hyT
      ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hhalf, by simp⟩, hx⟩
  · have hlt1 : ‖(x : Euc 2)‖ < 1 := by linarith
    have hbp := (swarmLiftParTorus Qv hLift l sgn
      (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).subset_body_union_puncture hyT
    rcases hbp with hB | hP
    · exact Set.disjoint_left.mp hOwnB_clear ⟨x, hlt1, hx⟩ hB
    · have hmem : y ∈ Set.range (preparedCapFraming (Qv.Q.transverseSurface l) jB) := by
        rw [← Qv.capSmooth_eq l jB]
        exact ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hx⟩
      exact Set.disjoint_left.mp (Qv.cap_puncture_clear l l jB) hmem hP

private lemma s2i_exactDualCore_sub
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    swarmRound2ExactDualCore Qv k
        (Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))) ⊆
      swarmRound2ModelExactNeckAndSlab Qv k ∪
        Set.range (Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing := by
  rintro y ((hN | ⟨p, hp, rfl⟩) | ⟨x, rfl⟩)
  · exact Or.inl (Or.inl hN)
  · exact Or.inl (Or.inr ⟨swarmModelMeridianB.framing p, ⟨p, hp, rfl⟩,
      by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar k p hp.1]⟩)
  · exact Or.inr ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩

/-- **First Exact Contraction Sphere Factory (`exists_swarmTorusStage1_firstSphereFactory`)**:
Realizes **BKKPR Proposition 16.2 Fig. 16.9** with **zero** embeddedness assumption on
`Qv.capSmooth`: given only that each canonical B-cap's open 2D core misses its own 4D
`body.thickening`, simultaneously constructs:
- `S1 : SwarmTorusStage1NeckHandoff Qv hLift` with all parallel-torus offsets strictly within `ε`,
- thinned canonical B-caps `M_B' k` agreeing with `swarmModelMeridianB` on `{1/2 ≤ ‖p.1‖}`, and
- exact contraction dual spheres `S k : SwarmGuideContractionSphere Qv k (swarmGuideDualCoreRadius η_fill)`
  whose cores avoid every Stage-1 torus `(S1.t l).torusMap j '' modelPuncturedTorus4D`, every
  `.localFill` closed puncture ball, and every outer collar (and whose contraction sheets avoid
  every Stage-1 retained base `S1.B.swarmRetainedBase S1.ρ l` for all `l`). -/
theorem exists_swarmTorusStage1_firstSphereFactory
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (ε : SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    (hOwnB_clear : ∀ k : Qv.Q.S.κ,
      Disjoint
        ((Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.core ''
          {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
        (Qv.Q.transverseSurface k).body.thickening) :
    ∃ (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
      (S : ∀ k : Qv.Q.S.κ, SwarmGuideContractionSphere Qv k (swarmGuideDualCoreRadius η_fill)),
      (∀ x : SwarmStage1ParPunctureIdx S1,
        let l := S1.parTorusLabel x.1 x.2.1 x.2.2
        let α := S1.parTorusAlpha x.1 x.2.1 x.2.2
        let ρ := S1.parTorusRho x.1 x.2.1 x.2.2
        0 < α ∧ α ≤ 1 / 200 ∧ ρ ≤ α / 8 ∧
        |8 * α| < ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩ ∧
        |-(8 * α)| < ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) ∧
      (∀ k l j, Disjoint (Set.range (S k).sphere.core)
        ((S1.t l).torusMap j '' modelPuncturedTorus4D)) ∧
      (∀ k l, l ≠ k → Disjoint (Set.range (S k).sphere.core)
        (S1.T l).stage.toThickened.thickening) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let hlf_tor := s2i_closedTorusCarrier_lf Qv
  -- For each Whitney label `l`, choose `ρ_for l > 0` and `a_for l < 1/2` so foreign closed torus
  -- carriers `k ≠ l` stay disjoint from `W_l.framing` both inside `{‖p.2‖ ≤ ρ_for l}` and in `{a_for l ≤ ‖p.1‖}`.
  have hfor_param (l : Qv.Q.S.κ) :
      ∃ (ρ_f a_f : ℝ), 0 < ρ_f ∧ a_f < 1 / 2 ∧
        (∀ p : StandardHandle, ‖(p.2 : Euc 2)‖ ≤ ρ_f →
          (Qv.Q.S.whitney l).framing p ∉ ⋃ (k : Qv.Q.S.κ) (_ : k ≠ l), Qv.swarmClosedTorusCarrier k) ∧
        (∀ p : StandardHandle, a_f ≤ ‖(p.1 : Euc 2)‖ →
          (Qv.Q.S.whitney l).framing p ∉ ⋃ (k : Qv.Q.S.κ) (_ : k ≠ l), Qv.swarmClosedTorusCarrier k) := by
    let Zf : Set M := ⋃ (k : Qv.Q.S.κ) (_ : k ≠ l), Qv.swarmClosedTorusCarrier k
    have hZf_cl : IsClosed Zf :=
      (hlf_tor.subset fun k => Set.iUnion_subset fun _ => Subset.rfl).isClosed_iUnion fun k => by
        by_cases hkl : k = l
        · subst hkl
          have hempty : (⋃ (_ : k ≠ k), Qv.swarmClosedTorusCarrier k) = ∅ := by ext; simp
          rw [hempty]; exact isClosed_empty
        · have hfull : (⋃ (_ : k ≠ l), Qv.swarmClosedTorusCarrier k) = Qv.swarmClosedTorusCarrier k := by
            ext; simp [hkl]
          rw [hfull]
          exact (Qv.swarm_closed_torus_carrier_compact k).isClosed
    have hCore_out : ∀ x : ClosedD2, (Qv.Q.S.whitney l).framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) ∉ Zf := by
      intro x hx
      rcases Set.mem_iUnion₂.mp hx with ⟨k, hkl, hk⟩
      exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_foreign_whitney_clear k l hkl) hk ⟨x, rfl⟩
    obtain ⟨ρ₀, hρ₀, hρ_out⟩ := swarm_guide_normal_thinning_avoids_closed (Qv.Q.S.whitney l).framing hZf_cl hCore_out
    have hHalf_out : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        (Qv.Q.S.whitney l).framing p ∉ Zf := by
      intro p hp hx
      rcases Set.mem_iUnion₂.mp hx with ⟨k, hkl, hk⟩
      have hcol : (Qv.Q.S.whitney l).framing p ∈ Set.range (Qv.Q.S.outerCollar l).collarMap := by
        have ht_le : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
        let u : ClosedD2 := ⟨(1 / 2 : ℝ) • p.1.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith⟩
        have hu_mem : 1 / 4 ≤ ‖(u : Euc 2)‖ ∧ ‖(u : Euc 2)‖ ≤ 1 / 2 := by
          have : ‖(u : Euc 2)‖ = (1 / 2 : ℝ) * ‖(p.1 : Euc 2)‖ := by
            change ‖(1 / 2 : ℝ) • p.1.1‖ = _
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          constructor <;> linarith
        refine ⟨⟨(u, p.2), hu_mem.1⟩, ?_⟩
        rw [Qv.Q.inner_match l ⟨(u, p.2), hu_mem.1⟩ hu_mem.2]
        congr 1; apply Prod.ext
        · apply Subtype.ext
          change (2 : ℝ) • ((1 / 2 : ℝ) • p.1.1) = p.1.1
          rw [smul_smul]; norm_num
        · rfl
      exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear k l) hk hcol
    let Sbad : Set StandardHandle := (Qv.Q.S.whitney l).framing ⁻¹' Zf
    have hSbad_cpt : IsCompact Sbad := (hZf_cl.preimage (Qv.Q.S.whitney l).framing.continuous).isCompact
    by_cases hne : Sbad.Nonempty
    · obtain ⟨pm, hpm, hpm_max⟩ := hSbad_cpt.exists_isMaxOn hne
        ((continuous_subtype_val.comp continuous_fst).norm).continuousOn
      have hpm_lt : ‖(pm.1 : Euc 2)‖ < 1 / 2 := lt_of_not_ge fun hge => hHalf_out pm hge hpm
      refine ⟨ρ₀ / 2, (‖(pm.1 : Euc 2)‖ + 1 / 2) / 2, half_pos hρ₀, by linarith,
        fun p hp => hρ_out p.1 p.2 (by linarith),
        fun p hp hmem => by linarith [show ‖(p.1 : Euc 2)‖ ≤ ‖(pm.1 : Euc 2)‖ from hpm_max hmem]⟩
    · refine ⟨ρ₀ / 2, 0, half_pos hρ₀, by norm_num,
        fun p hp => hρ_out p.1 p.2 (by linarith),
        fun p _ hmem => hne ⟨p, hmem⟩⟩
  choose ρ_for a_for hρf_pos haf_lt hρf_out haf_out using hfor_param
  let α_cap (l : Qv.Q.S.κ) : ℝ :=
    min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
        (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) / 16
  have hα_pos : ∀ l, 0 < α_cap l := fun l => div_pos (lt_min (hε _) (hε _)) (by norm_num)
  obtain ⟨S1, ha_ge, hρ_le, hkind, hBase_caps⟩ :=
    exists_swarmTorusStage1NeckHandoff_exactDual_clear Qv hLift
      α_cap (fun _ => 1 / 32) hα_pos (fun _ => by norm_num)
      a_for haf_lt ρ_for hρf_pos isClosed_empty (fun _ _ _ _ h => h)
  let jB (k : Qv.Q.S.κ) : PreparedCapIndex (Qv.Q.transverseSurface k) :=
    Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
  let M_B (k : Qv.Q.S.κ) := Qv.capSmooth k (jB k)
  -- `hTor_clear`: every Stage-1 torus `(l, j)` avoids `swarmRound2ExactDualCore Qv k (M_B k)`.
  have hTor_clear : ∀ k l j,
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (swarmRound2ExactDualCore Qv k (M_B k)) := fun k l j => by
    have hlj := hkind l j
    cases hk : S1.kind l j with
    | localFill V fill htor_eq _ _ _ _ _ =>
        rw [hk] at hlj
        exact hlj.2.mono_right ((s2i_exactDualCore_sub Qv k).trans <|
          Set.union_subset
            (fun _ hx => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hx⟩)))
            (fun _ hx => Or.inr (Set.mem_iUnion₂.mpr ⟨k, jB k, hx⟩)))
    | parallelTorus m sgn α ρ_par hα hρ0 hρ hA hB =>
        rw [hk] at hlj
        obtain ⟨hα0, _, hα200, _, hρ8, ⟨K_n, _, hsub, hKn_disj⟩, _, hfor_cap⟩ := hlj
        refine (Disjoint.union_left ?_ ?_).mono_left hsub
        · exact hKn_disj.mono_right ((s2i_exactDualCore_sub Qv k).trans <|
            Set.union_subset
              (fun _ hx => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hx⟩)))
              (fun _ hx => Or.inr (Set.mem_iUnion₂.mpr ⟨k, jB k, hx⟩)))
        · refine swarm_round2Prod_parTorus_clear_exactDual_of_core_clear Qv hLift k m (M_B k)
            (fun p hp => by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar k p hp])
            sgn hα0 hα200 hρ0 hρ8 ?_
          by_cases hkm : k = m
          · subst hkm
            exact s2i_torus_disj_ownCapB_core_of_openClear Qv hLift k sgn hα0 hα200 hρ0 hρ8
              (hOwnB_clear k)
          · have hT := (swarmLiftParTorus Qv hLift m sgn
              (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).subset_body_union_puncture
            have hD : Disjoint
                ((Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing)
                (Set.range (M_B k).disc.framing) := by
              dsimp only [M_B]; rw [Qv.capSmooth_eq]
              exact Disjoint.union_left
                (Qv.cap_foreign_body_clear k m hkm (jB k)).symm
                (Qv.cap_puncture_clear k m (jB k)).symm
            exact hD.mono hT (M_B k).disc.range_core_subset
  -- Locally finite closure of all Stage-1 tori:
  have hTor_lf : LocallyFinite (fun l : Qv.Q.S.κ =>
      ⋃ j, (S1.t l).torusMap j '' modelPuncturedTorus4D) := by
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    have hlf_st : LocallyFinite (fun l : Qv.Q.S.κ => (S1.T l).stage.toThickened.thickening) := by
      refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.S.whitney_lf ?_
      intro R
      obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic
        (stage4CapSepRadius_A3 (stage4TwoRoundEta_v4 η_fill)) R
      refine ⟨R + C, fun l x hx hxr => ?_⟩
      let p0 : attachingRegion :=
        ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
      have hp0_st : (Qv.Q.S.b_W l).map p0 ∈ (S1.T l).stage.toThickened.thickening :=
        (S1.T l).stage.toThickened.bdry_subset ⟨p0, rfl⟩
      have hd := ((S1.stage1_small_capSep l) x hx _ hp0_st).le.trans (hC _ hxr)
      have hd' : |(r x).1 - (r ((Qv.Q.S.b_W l).map p0)).1| ≤ C := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hd
      exact ⟨(Qv.Q.S.b_W l).map p0, ⟨p0.1, (Qv.Q.S.whitney l).agrees_boundary p0⟩,
        by linarith [(abs_le.mp hd').1]⟩
    exact hlf_st.subset fun l => by
      rw [S1.stage1_thickening_eq l]; exact Set.subset_union_right
  let Z_tor : Set M := ⋃ l : Qv.Q.S.κ, ⋃ j, (S1.t l).torusMap j '' modelPuncturedTorus4D
  have hZtor_cl : IsClosed Z_tor :=
    hTor_lf.isClosed_iUnion fun l =>
      isClosed_iUnion_of_finite fun j =>
        (swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          (((S1.t l).htor_cd j).continuousOn.mono ((S1.t l).htor_dom j))).isClosed
  have hBuildS (k : Qv.Q.S.κ) :
      ∃ Sk : SwarmGuideContractionSphere Qv k (swarmGuideDualCoreRadius η_fill),
        Disjoint (Set.range Sk.sphere.core) Z_tor ∧
        (∀ l, l ≠ k → Disjoint (Set.range Sk.sphere.core) (S1.B.swarmRetainedBase S1.ρ l)) := by
    have hMB_ok := swarm_round2Prod_canonical_capB_valid Qv k
    have hSlab_disj : Disjoint
        ((M_B k).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0})
        Z_tor := by
      rw [Set.disjoint_iUnion_right]; intro l
      rw [Set.disjoint_iUnion_right]; intro j
      exact (hTor_clear k l j).symm.mono_left (Set.subset_union_right.trans Set.subset_union_left)
    have hCore_disj : Disjoint (Set.range (M_B k).disc.core) Z_tor := by
      rw [Set.disjoint_iUnion_right]; intro l
      rw [Set.disjoint_iUnion_right]; intro j
      exact (hTor_clear k l j).symm.mono_left Set.subset_union_right
    obtain ⟨M_B', hCol', _, hSheet_tor, hSub', _, _⟩ :=
      (M_B k).exists_thinHalfCollar_slab_avoids_closed_v5 hZtor_cl hSlab_disj hCore_disj
    have hRad : ∀ t, stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
        chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega) t := fun t =>
      (stage4PieceRadius_le_fill (stage4TwoRoundEta_v4 η_fill) t).trans
        (swarmTorusTwoRoundChainBudget η_fill t)
    have hSub_car : Set.range M_B'.disc.framing ⊆ (Qv.Q.transverseSurface k).carrier :=
      hSub'.trans fun _ ⟨p, hp⟩ => by
        dsimp only [M_B] at hp; rw [Qv.capSmooth_eq] at hp
        exact Or.inr (Set.mem_iUnion.mpr ⟨(0 : Fin 1).cast (Qv.Q.genus_one k).symm, p, hp⟩)
    have hSheet_sub (s : Bool) :
        (Set.range fun u : ClosedD2 => M_B'.disc.framing (u, swarmContractionOffset s)) ⊆
          Set.range M_B'.disc.framing := by
      rintro _ ⟨u, rfl⟩; exact ⟨(u, swarmContractionOffset s), rfl⟩
    obtain ⟨Sk, _, _, hCore_eq⟩ := exists_swarmRound2_exact_contraction_of_capB Qv hLift k M_B'
      (fun p hp => (hCol' p hp).trans (hMB_ok.1 p hp))
      (fun s l => (Qv.Q.transverse_full_collar_clear k l).mono_left ((hSheet_sub s).trans hSub_car))
      (fun s l => by
        have hsub_fr : (Set.range fun u : ClosedD2 => M_B'.disc.framing (u, swarmContractionOffset s)) ⊆
            Set.range (preparedCapFraming (Qv.Q.transverseSurface k) (jB k)) :=
          (hSheet_sub s).trans (hSub'.trans (by dsimp only [M_B]; rw [Qv.capSmooth_eq]))
        exact (Qv.Q.final_cap_whitney_clear k (jB k)).mono hsub_fr
          (fun _ hy => Set.mem_iUnion.mpr ⟨l, hy⟩))
      (hMB_ok.2.1.mono hSub') hRad
    refine ⟨Sk, ?_, ?_⟩
    · rw [hCore_eq]
      refine Disjoint.union_left (Disjoint.union_left ?_ (hSheet_tor true)) (hSheet_tor false)
      rw [Set.disjoint_iUnion_right]; intro l
      rw [Set.disjoint_iUnion_right]; intro j
      exact (hTor_clear k l j).symm.mono_left (Set.subset_union_left.trans Set.subset_union_left)
    · intro l hlk
      rw [hCore_eq]
      have hSh_base (s : Bool) :
          Disjoint (Set.range fun u : ClosedD2 => M_B'.disc.framing (u, swarmContractionOffset s))
            (S1.B.swarmRetainedBase S1.ρ l) :=
        (hBase_caps l k (jB k)).symm.mono_left ((hSheet_sub s).trans hSub')
      refine Disjoint.union_left (Disjoint.union_left ?_ (hSh_base true)) (hSh_base false)
      rw [Set.disjoint_right]
      rintro y ⟨_, ⟨p, _, rfl⟩, rfl⟩ hNeck
      have hmem_zf : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) ∈
          ⋃ (k' : Qv.Q.S.κ) (_ : k' ≠ l), Qv.swarmClosedTorusCarrier k' :=
        Set.mem_iUnion₂.mpr ⟨k, hlk.symm, s2i_neck_sub_closedTorusCarrier Qv hLift k hNeck⟩
      have hρ1 : (S1.ρ l).1 ≤ 1 := (S1.ρ l).2.2.trans (S1.B.base l).ρmax_le
      have hbd := thinNormalScale_bounds (r₀ := 2 * S1.B.a l) hρ1 (2 * ‖(p.1 : Euc 2)‖)
      let s_sc : ℝ := thinNormalScale (S1.ρ l).1 (2 * S1.B.a l) (2 * ‖(p.1 : Euc 2)‖)
      have hq_mem : s_sc • (p.2 : Euc 2) ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg ((S1.ρ l).2.1.le.trans hbd.1)]
        exact (mul_le_of_le_one_right ((S1.ρ l).2.1.le.trans hbd.1)
          (mem_closedBall_zero_iff.mp p.2.2)).trans hbd.2)
      let q : StandardHandle := (p.1, ⟨s_sc • p.2.1, hq_mem⟩)
      have hEq_fq : (S1.B.base l).F (S1.ρ l) (handleToEuc4 p) = (Qv.Q.S.whitney l).framing q := by
        change (Qv.Q.S.whitney l).extMap (preparedThinMap (S1.ρ l).1 (S1.B.a l)
          (euc2ProdToEuc4 (p.1.1, p.2.1))) = _
        rw [preparedThinMap_product_eq_v3]
        exact (Qv.Q.S.whitney l).extMap_eq q
      rw [hEq_fq] at hmem_zf
      by_cases hlt : ‖(p.1 : Euc 2)‖ < S1.B.a l
      · have hsc_eq : s_sc = (S1.ρ l).1 :=
          thinNormalScale_eq_rho (by linarith [(S1.B.a_room l).2]) (by linarith)
        have hvn : ‖(q.2 : Euc 2)‖ ≤ ρ_for l := by
          change ‖s_sc • (p.2 : Euc 2)‖ ≤ ρ_for l
          rw [hsc_eq, norm_smul, Real.norm_of_nonneg (S1.ρ l).2.1.le]
          exact (mul_le_of_le_one_right (S1.ρ l).2.1.le
            (mem_closedBall_zero_iff.mp p.2.2)).trans (hρ_le l)
        exact hρf_out l q hvn hmem_zf
      · exact haf_out l q ((ha_ge l).trans (le_of_not_gt hlt)) hmem_zf
  choose S hS_tor hS_base using hBuildS
  refine ⟨S1, S, ?_, ?_, ?_⟩
  · rintro ⟨k, j, hj⟩
    have hkj := hkind k j
    cases hk : S1.kind k j with
    | localFill =>
        exact False.elim (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk] at hj)
    | parallelTorus l sgn α ρ hα hρ0 hρ hA hB =>
        rw [hk] at hkj
        obtain ⟨hl, _, hαe, hρe⟩ := S1.parTorus_eq_of_kind k j hk hj
        obtain ⟨hα0, hαle, hα200, _, hρ8, _⟩ := hkj
        dsimp only; rw [hl, hαe, hρe]
        have h8 : 8 * α < min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
            (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) := by
          dsimp only [α_cap] at hαle
          linarith [lt_min (hε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
            (hε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)]
        refine ⟨hα0, hα200, hρ8, ?_, ?_⟩
        · rw [abs_of_pos (by linarith)]; exact h8.trans_le (min_le_left _ _)
        · rw [abs_neg, abs_of_pos (by linarith)]; exact h8.trans_le (min_le_right _ _)
  · intro k l j
    exact (hS_tor k).mono_right (fun _ hx => Set.mem_iUnion₂.mpr ⟨l, j, hx⟩)
  · intro k l hlk
    rw [S1.stage1_thickening_eq l]
    exact Disjoint.union_right (hS_base k l hlk)
      ((hS_tor k).mono_right (fun _ hx => Set.mem_iUnion.mpr ⟨l, hx⟩))

end ExactDualStage1Clearance

/-! ## Section 3: Unconditional Embedded-Cap Regime Closure of `P1AStage4TorusAttachments_v5_canon` -/

section EmbeddedCapUnconditionalClosure

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma s2i_rot_anti_dist {x : ℝ} (hx : |x| ≤ 1) :
    (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * x) torusAntiE0 - torusBaseE0‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero, add_zero, Real.norm_eq_abs, sq_abs]
  have hcs := Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * x)
  have hcos : 0 < Real.cos ((1 / 8 : ℝ) * x) := by
    apply Real.cos_pos_of_mem_Ioo
    have ha : |(1 / 8 : ℝ) * x| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    constructor <;> linarith [abs_le.mp ha]
  nlinarith

private lemma s2i_norm_torusAntiE0 : ‖torusAntiE0‖ = 1 := by
  have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusAntiE0]
  nlinarith [norm_nonneg torusAntiE0]

private lemma s2i_torusBasisAMap_mem (p : attachingRegion) :
    torusBasisAMap p ∈ modelPuncturedTorus4D := by
  have hv0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) (0 : Fin 2)).trans
      (mem_closedBall_zero_iff.mp p.1.2.2)
  refine ⟨((⟨p.1.1.1, p.2⟩, ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, s2i_norm_torusAntiE0]⟩),
    ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0, by
      rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ _ + _
  linarith [s2i_rot_anti_dist hv0, sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]

private lemma s2i_torusBasisBMap_mem (p : attachingRegion) :
    torusBasisBMap p ∈ modelPuncturedTorus4D := by
  have hv0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) (0 : Fin 2)).trans
      (mem_closedBall_zero_iff.mp p.1.2.2)
  refine ⟨((⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, s2i_norm_torusAntiE0]⟩, ⟨p.1.1.1, p.2⟩),
    ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0, by
      rw [mem_closedBall_zero_iff, norm_rotAngle2D, s2i_norm_torusAntiE0]⟩), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ _ + _
  linarith [s2i_rot_anti_dist hv0, sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]

omit [SecondCountableTopology M] in
private lemma s2i_parSubCap_disjoint_of_bdry_disjoint
    {b : FramedDiskBoundary M K} (C : SmoothCap4D b) (hInj : Function.Injective C.disc.framing)
    {sgn₁ sgn₂ : Bool} {o₁ o₂ ρ₁ ρ₂ : ℝ}
    (ho₁ : |o₁| ≤ 1 / 2) (hρ₁0 : 0 < ρ₁) (hρ₁ : ρ₁ ≤ 1 / 32)
    (ho₂ : |o₂| ≤ 1 / 2) (hρ₂0 : 0 < ρ₂) (hρ₂ : ρ₂ ≤ 1 / 32)
    (hBdry : ∀ p₁ p₂ : attachingRegion,
      (C.swarmParSubCap sgn₁ ho₁ hρ₁0 hρ₁).disc.framing p₁.1 ≠
        (C.swarmParSubCap sgn₂ ho₂ hρ₂0 hρ₂).disc.framing p₂.1) :
    Disjoint
      (Set.range (C.swarmParSubCap sgn₁ ho₁ hρ₁0 hρ₁).disc.framing)
      (Set.range (C.swarmParSubCap sgn₂ ho₂ hρ₂0 hρ₂).disc.framing) := by
  obtain ⟨e₁, _, he₁, _, _, hy₁⟩ := C.swarmParSubCap_handle_control_v5 sgn₁ ho₁ hρ₁0 hρ₁
  obtain ⟨e₂, _, he₂, _, _, hy₂⟩ := C.swarmParSubCap_handle_control_v5 sgn₂ ho₂ hρ₂0 hρ₂
  rw [Set.disjoint_left]
  rintro _ ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
  rw [he₁ p₁, he₂ p₂] at hEq
  have heq_e : e₁ p₁ = e₂ p₂ := hInj hEq.symm
  let y : ℝ := ((e₁ p₁).2 : Euc 2) 1
  have h1 : |y - o₁| ≤ ρ₁ := hy₁ p₁
  have h2 : |y - o₂| ≤ ρ₂ := by simpa only [y, heq_e] using hy₂ p₂
  let t₁ : ℝ := (if sgn₁ then -1 else 1) * ((y - o₁) / ρ₁)
  let t₂ : ℝ := (if sgn₂ then -1 else 1) * ((y - o₂) / ρ₂)
  have ht₁ : |t₁| ≤ 1 := by
    dsimp only [t₁]; rw [abs_mul, abs_div, abs_of_pos hρ₁0]
    have hs : |(if sgn₁ then (-1 : ℝ) else 1)| = 1 := by cases sgn₁ <;> simp
    rw [hs, one_mul, div_le_one hρ₁0]; exact h1
  have ht₂ : |t₂| ≤ 1 := by
    dsimp only [t₂]; rw [abs_mul, abs_div, abs_of_pos hρ₂0]
    have hs : |(if sgn₂ then (-1 : ℝ) else 1)| = 1 := by cases sgn₂ <;> simp
    rw [hs, one_mul, div_le_one hρ₂0]; exact h2
  let v₁ : ClosedD2 := ⟨WithLp.toLp 2 ![0, t₁], by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), t₁] : Euc 2)‖ ^ 2 = t₁ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have : t₁ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t₁]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), t₁] : Euc 2)]⟩
  let v₂ : ClosedD2 := ⟨WithLp.toLp 2 ![0, t₂], by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), t₂] : Euc 2)‖ ^ 2 = t₂ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have : t₂ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t₂]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), t₂] : Euc 2)]⟩
  let u₀ : ClosedD2 := ⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩
  let a₁ : attachingRegion := ⟨(u₀, v₁), basePointS1.2⟩
  let a₂ : attachingRegion := ⟨(u₀, v₂), basePointS1.2⟩
  apply hBdry a₁ a₂
  change C.disc.framing _ = C.disc.framing _
  congr 1; apply Prod.ext
  · rfl
  · apply Subtype.ext; ext i; fin_cases i
    · change ρ₁ * (0 : ℝ) = ρ₂ * 0; ring
    · change o₁ + (if sgn₁ then -ρ₁ else ρ₁) * t₁ = o₂ + (if sgn₂ then -ρ₂ else ρ₂) * t₂
      have hm1 : o₁ + (if sgn₁ then -ρ₁ else ρ₁) * t₁ = y := by
        dsimp only [t₁]; cases sgn₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          field_simp [hρ₁0.ne'] <;> ring
      have hm2 : o₂ + (if sgn₂ then -ρ₂ else ρ₂) * t₂ = y := by
        dsimp only [t₂]; cases sgn₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          field_simp [hρ₂0.ne'] <;> ring
      rw [hm1, hm2]

/-- **Unconditional Embedded-Cap Regime Closure (`swarm_torus_v4_canon_of_embedded_caps_uncond`)**:
Closes `P1AStage4TorusAttachments_v5_canon` 100% unconditionally (zero `hStage1`, zero `hStage2`,
zero pre-base budget, zero external dual spheres or B-caps, and allowing arbitrary transverse
self- and cross-intersections among the Whitney discs `Qv.Q.S.whitney`) whenever the original
transverse caps `Qv.capSmooth` have injective, pairwise-disjoint 4D framings whose open discs
avoid their own 4D `body.thickening`. -/
theorem swarm_torus_v4_canon_of_embedded_caps_uncond
    (hEmb : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r
        (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P),
      (∀ i : SwarmV4CapLabel Qv, Function.Injective (Qv.capSmooth i.1 i.2).disc.framing) ∧
      Pairwise (fun i j : SwarmV4CapLabel Qv =>
        Disjoint (Set.range (Qv.capSmooth i.1 i.2).disc.framing)
          (Set.range (Qv.capSmooth j.1 j.2).disc.framing)) ∧
      (∀ (k : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface k)),
        Disjoint ((Qv.capSmooth k c).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
          (Qv.Q.transverseSurface k).body.thickening)) :
    P1AStage4TorusAttachments_v5_canon := by
  refine swarm_torus_v4_canon_of_pure_stage1_embedded_only
    fun η_fill M _ _ _ _ r K ι P Qv hLift => ?_
  obtain ⟨hCapInj, hCapDisj, hCapOpenBody⟩ := hEmb η_fill Qv
  obtain ⟨S1, _, _, hkind, hBase_caps⟩ :=
    exists_swarmTorusStage1NeckHandoff_exactDual_clear Qv hLift
      (fun _ => 1 / 200) (fun _ => 1 / 32) (fun _ => by norm_num) (fun _ => by norm_num)
      (fun _ => 0) (fun _ => by norm_num)
      (fun _ => 1) (fun _ => zero_lt_one)
      isClosed_empty (fun _ _ _ _ h => h)
  let jA (l : Qv.Q.S.κ) : PreparedCapIndex (Qv.Q.transverseSurface l) :=
    Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)
  let jB (l : Qv.Q.S.κ) : PreparedCapIndex (Qv.Q.transverseSurface l) :=
    Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)
  have hTor_pw_any : ∀ {k₁ k₂ : Qv.Q.S.κ} {j₁ : Fin (S1.C k₁).g} {j₂ : Fin (S1.C k₂).g},
      (⟨k₁, j₁⟩ : Σ k, Fin (S1.C k).g) ≠ ⟨k₂, j₂⟩ →
      Disjoint ((S1.t k₁).torusMap j₁ '' modelPuncturedTorus4D)
        ((S1.t k₂).torusMap j₂ '' modelPuncturedTorus4D) := by
    intro k₁ k₂ j₁ j₂ hne
    by_cases hk : k₁ = k₂
    · subst hk
      exact (S1.t k₁).htor_pw (fun h => hne (by rw [h]))
    · exact (S1.torus_pw_cross hk).mono
        (fun _ hx => Set.mem_iUnion.mpr ⟨j₁, hx⟩)
        (fun _ hx => Set.mem_iUnion.mpr ⟨j₂, hx⟩)
  have hCap_sub_orig : ∀ {k : Qv.Q.S.κ} {c : PreparedCapIndex (Qv.Q.transverseSurface k)}
      {sgn : Bool} {o ρ : ℝ} (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
      Set.range ((Qv.capSmooth k c).swarmParSubCap sgn ho hρ0 hρ).disc.framing ⊆
        Set.range (Qv.capSmooth k c).disc.framing := by
    intro k c sgn o ρ ho hρ0 hρ
    rintro _ ⟨p, rfl⟩
    obtain ⟨e, _, he, _, _, _⟩ := (Qv.capSmooth k c).swarmParSubCap_handle_control_v5 sgn ho hρ0 hρ
    exact ⟨e p, (he p).symm⟩
  have hOpenCap_sub_orig : ∀ {k : Qv.Q.S.κ} {c : PreparedCapIndex (Qv.Q.transverseSurface k)}
      {sgn : Bool} {o ρ : ℝ} (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
      ((Qv.capSmooth k c).swarmParSubCap sgn ho hρ0 hρ).disc.framing ''
          {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
        (Qv.capSmooth k c).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
    intro k c sgn o ρ ho hρ0 hρ
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨e, _, he, hnorm, _, _⟩ := (Qv.capSmooth k c).swarmParSubCap_handle_control_v5 sgn ho hρ0 hρ
    exact ⟨e p, show ((e p).1 : Euc 2) ∈ OpenD2 by
      rw [mem_ball_zero_iff, hnorm p]; exact mem_ball_zero_iff.mp hp, (he p).symm⟩
  have hOpenCap_disj_ownClosed : ∀ (l : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface l)),
      Disjoint ((Qv.capSmooth l c).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        ((Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing) :=
    fun l c => Disjoint.union_right (hCapOpenBody l c)
      (by
        have hp := Qv.cap_puncture_clear l l c
        rw [← Qv.capSmooth_eq l c] at hp
        exact hp.mono_left (Set.image_subset_range _ _))
  have hCap_disj_forClosed : ∀ (l m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface l)),
      l ≠ m →
      Disjoint (Set.range (Qv.capSmooth l c).disc.framing)
        ((Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing) :=
    fun l m c hlm => by
      have hb := Qv.cap_foreign_body_clear l m hlm c
      have hp := Qv.cap_puncture_clear l m c
      rw [← Qv.capSmooth_eq l c] at hb hp
      exact Disjoint.union_right hb hp
  have hParCap_disj_neck : ∀ (k l : Qv.Q.S.κ) (isB : Bool) (sgn : Bool) {α ρ : ℝ}
      (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8),
      let c := if isB then jB l else jA l
      let o := if isB then -(8 * α) else 8 * α
      let ho : |o| ≤ 1 / 2 := by
        dsimp only [o]; cases isB
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hα0]; linarith
        · simp only [↓reduceIte]
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hα0]; linarith
      Disjoint (Set.range ((Qv.capSmooth l c).swarmParSubCap sgn ho hρ0 (by linarith)).disc.framing)
        ((fun u : SphereS2 => (Qv.Q.cornerChart k).chart.scaledEmbed
          (swarmBlendNeckShifted (1 / 16) (u.1, 0))) '' swarmContractionNeck) := by
    intro k l isB sgn α ρ hα0 hα200 hρ0 hρ8 c o ho
    by_cases hkl : k = l
    · subst hkl
      rw [Set.disjoint_left]
      rintro y ⟨p, rfl⟩ hNeck
      by_cases h1 : ‖(p.1 : Euc 2)‖ = 1
      · let ar : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
        have hT := swarm_round2Prod_parTorus_disjoint_all_exactContractionNecks
          Qv hLift k k sgn hα0 hα200 hρ0 hρ8 (1 / 16)
        have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
        have hρ32 : ρ ≤ 1 / 32 := by linarith
        cases isB
        · have hb := (swarmLiftParTorus Qv hLift k sgn hα16 hρ0 hρ32).basisA_eq ar
          exact Set.disjoint_left.mp hT
            ⟨torusBasisAMap ar, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
              (s2i_torusBasisAMap_mem ar), hb⟩ hNeck
        · have hb := (swarmLiftParTorus Qv hLift k sgn hα16 hρ0 hρ32).basisB_eq ar
          exact Set.disjoint_left.mp hT
            ⟨torusBasisBMap ar, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
              (s2i_torusBasisBMap_mem ar), hb⟩ hNeck
      · have hopen : (p.1 : Euc 2) ∈ OpenD2 :=
          mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) h1)
        exact Set.disjoint_left.mp (hOpenCap_disj_ownClosed k c)
          (hOpenCap_sub_orig ho hρ0 (by linarith) ⟨p, hopen, rfl⟩)
          (s2i_neck_sub_closedTorusCarrier Qv hLift k hNeck)
    · exact (hCap_disj_forClosed l k c (Ne.symm hkl)).mono
        (hCap_sub_orig ho hρ0 (by linarith)) (s2i_neck_sub_closedTorusCarrier Qv hLift k)
  refine ⟨{
    S1 := S1
    hTor_clear_exact := fun k l j => by
      have hlj := hkind l j
      cases hk : S1.kind l j with
      | localFill V fill htor_eq _ _ _ _ _ =>
          rw [hk] at hlj
          exact hlj.2.mono_right ((s2i_exactDualCore_sub Qv k).trans <|
            Set.union_subset
              (fun _ hx => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hx⟩)))
              (fun _ hx => Or.inr (Set.mem_iUnion₂.mpr ⟨k, jB k, hx⟩)))
      | parallelTorus m sgn α ρ hα hρ0 hρ _ _ =>
          rw [hk] at hlj
          obtain ⟨hα0, _, hα200, _, hρ8, ⟨K_n, _, hsub, hKn_disj⟩, _, _⟩ := hlj
          refine (Disjoint.union_left ?_ ?_).mono_left hsub
          · exact hKn_disj.mono_right ((s2i_exactDualCore_sub Qv k).trans <|
              Set.union_subset
                (fun _ hx => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hx⟩)))
                (fun _ hx => Or.inr (Set.mem_iUnion₂.mpr ⟨k, jB k, hx⟩)))
          · refine swarm_round2Prod_parTorus_clear_exactDual_of_core_clear Qv hLift k m
              (Qv.capSmooth k (jB k))
              (fun p hp => by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar k p hp])
              sgn hα0 hα200 hρ0 hρ8 ?_
            by_cases hkm : k = m
            · subst hkm
              exact s2i_torus_disj_ownCapB_core_of_openClear Qv hLift k sgn hα0 hα200 hρ0 hρ8
                ((hCapOpenBody k (jB k)).mono_left (by
                  rintro _ ⟨x, hx, rfl⟩
                  exact ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hx, rfl⟩))
            · exact (hCap_disj_forClosed k m (jB k) hkm).symm.mono
                (swarmLiftParTorus Qv hLift m sgn
                  (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).subset_body_union_puncture
                (Qv.capSmooth k (jB k)).disc.range_core_subset
    hEnv_clear_exact := fun k l j => by
      have hlj := hkind l j
      unfold SwarmTorusStage1NeckHandoff.branchEnvA SwarmTorusStage1NeckHandoff.branchEnvB
      cases hk : S1.kind l j with
      | localFill V fill htor_eq _ _ _ _ _ =>
          rw [hk] at hlj; dsimp only
          have hsub_open :
              (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
                ‖(p.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j ∧ (p.2 : Euc 2) ∈ OpenD2}) ⊆
              (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
                ‖(p.1 : Euc 2) - (swarmS1Choice Qv l).u j‖ ≤ (S1.δ l).1 j}) :=
            Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))
          have hd := hlj.1.mono hsub_open ((s2i_exactDualCore_sub Qv k).trans <|
            Set.union_subset
              (fun _ hx => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hx⟩)))
              (fun _ hx => Or.inr (Set.mem_iUnion₂.mpr ⟨k, jB k, hx⟩)))
          exact ⟨hd, hd⟩
      | parallelTorus m sgn α ρ hα hρ0 hρ _ _ =>
          rw [hk] at hlj; dsimp only
          obtain ⟨hα0, _, hα200, _, hρ8, _⟩ := hlj
          have hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
          have hB8 : |-(8 * α)| ≤ 1 / 2 := by
            rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
          have hAB_ne : (⟨m, jA m⟩ : SwarmV4CapLabel Qv) ≠ ⟨k, jB k⟩ := by
            intro h; have hmk : m = k := congrArg Sigma.fst h; subst hmk
            have h2 := eq_of_heq (Sigma.mk.inj h).2
            cases h2
          constructor
          · refine Disjoint.union_right (Disjoint.union_right
              (hParCap_disj_neck k m false sgn hα0 hα200 hρ0 hρ8) ?_) ?_
            · exact (hCapDisj hAB_ne).mono (hCap_sub_orig hA8 hρ0 hρ) (Set.image_subset_range _ _)
            · exact (hCapDisj hAB_ne).mono (hCap_sub_orig hA8 hρ0 hρ)
                (Qv.capSmooth k (jB k)).disc.range_core_subset
          · refine Disjoint.union_right (Disjoint.union_right
              (hParCap_disj_neck k m true sgn hα0 hα200 hρ0 hρ8) ?_) ?_
            · by_cases hmk : m = k
              · subst hmk
                obtain ⟨e, _, he, _, _, hy⟩ :=
                  (Qv.capSmooth m (jB m)).swarmParSubCap_handle_control_v5 sgn hB8 hρ0 hρ
                rw [Set.disjoint_left]
                rintro _ ⟨p, rfl⟩ ⟨q, ⟨_, hq1⟩, hEq⟩
                rw [he p] at hEq
                have hpq : e p = q := hCapInj ⟨m, jB m⟩ hEq.symm
                have hlt : ((e p).2 : Euc 2) 1 < 0 := by linarith [(abs_le.mp (hy p)).2]
                rw [hpq] at hlt; linarith
              · exact (@hCapDisj ⟨m, jB m⟩ ⟨k, jB k⟩ (fun h => hmk (congrArg Sigma.fst h))).mono
                  (hCap_sub_orig hB8 hρ0 hρ) (Set.image_subset_range _ _)
            · by_cases hmk : m = k
              · subst hmk
                obtain ⟨e, _, he, _, _, hy⟩ :=
                  (Qv.capSmooth m (jB m)).swarmParSubCap_handle_control_v5 sgn hB8 hρ0 hρ
                rw [Set.disjoint_left]
                rintro _ ⟨p, rfl⟩ ⟨x, hx⟩
                rw [he p] at hx
                have hpq : e p = (x, ⟨0, mem_closedBall_self zero_le_one⟩) :=
                  hCapInj ⟨m, jB m⟩ hx.symm
                have hlt : ((e p).2 : Euc 2) 1 < 0 := by linarith [(abs_le.mp (hy p)).2]
                rw [hpq] at hlt; simp at hlt
              · exact (@hCapDisj ⟨m, jB m⟩ ⟨k, jB k⟩ (fun h => hmk (congrArg Sigma.fst h))).mono
                  (hCap_sub_orig hB8 hρ0 hρ) (Qv.capSmooth k (jB k)).disc.range_core_subset
    hParInj := fun k j => by
      cases hk : S1.kind k j with
      | localFill => trivial
      | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
          dsimp only
          have hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
          have hB8 : |-(8 * α)| ≤ 1 / 2 := by
            rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
          obtain ⟨eA, heA_inj, heA, _, _, _⟩ :=
            (Qv.capSmooth l (jA l)).swarmParSubCap_handle_control_v5 sgn hA8 hρ0 hρ
          obtain ⟨eB, heB_inj, heB, _, _, _⟩ :=
            (Qv.capSmooth l (jB l)).swarmParSubCap_handle_control_v5 sgn hB8 hρ0 hρ
          exact ⟨fun p q h => heA_inj (hCapInj ⟨l, jA l⟩ ((heA p).symm.trans (h.trans (heA q)))),
                 fun p q h => heB_inj (hCapInj ⟨l, jB l⟩ ((heB p).symm.trans (h.trans (heB q))))⟩
    hParOpenDisjStage1 := fun k j m => by
      cases hk : S1.kind k j with
      | localFill => trivial
      | parallelTorus l sgn α ρ hα hρ0 hρ hbasisA hbasisB =>
          dsimp only
          have hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
          have hB8 : |-(8 * α)| ≤ 1 / 2 := by
            rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
          have hOpen_disj (c : PreparedCapIndex (Qv.Q.transverseSurface l)) :
              Disjoint ((Qv.capSmooth l c).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
                (S1.T m).stage.toThickened.thickening := by
            rw [S1.stage1_thickening_eq m]
            refine Disjoint.union_right
              ((hBase_caps m l c).symm.mono_left (Set.image_subset_range _ _)) ?_
            rw [Set.disjoint_iUnion_right]; intro j'
            have hmj' := hkind m j'
            cases hkm' : S1.kind m j' with
            | localFill =>
                rw [hkm'] at hmj'
                exact hmj'.2.symm.mono_left
                  (fun _ hx => Or.inr (Set.mem_iUnion₂.mpr ⟨l, c, Set.image_subset_range _ _ hx⟩))
            | parallelTorus l' sgn' α' ρ' hα' hρ'0 hρ' _ _ =>
                rw [hkm'] at hmj'
                obtain ⟨_, _, _, _, _, ⟨K_n', _, hsub', hKn'_disj⟩, _, _⟩ := hmj'
                refine (Disjoint.union_right
                  (hKn'_disj.symm.mono_left
                    (fun _ hx => Or.inr (Set.mem_iUnion₂.mpr ⟨l, c, Set.image_subset_range _ _ hx⟩))) ?_).mono_right hsub'
                have hT' := (swarmLiftParTorus Qv hLift l' sgn' hα' hρ'0 hρ').subset_body_union_puncture
                by_cases hll : l = l'
                · subst hll; exact (hOpenCap_disj_ownClosed l c).mono_right hT'
                · exact (hCap_disj_forClosed l l' c hll).mono (Set.image_subset_range _ _) hT'
          have hFull_for (isB : Bool) (hmk : m ≠ k) :
              let c := if isB then jB l else jA l
              let o := if isB then -(8 * α) else 8 * α
              let ho : |o| ≤ 1 / 2 := by cases isB <;> assumption
              Disjoint (Set.range ((Qv.capSmooth l c).swarmParSubCap sgn ho hρ0 hρ).disc.framing)
                (S1.T m).stage.toThickened.thickening := by
            intro c o ho
            rw [Set.disjoint_left]
            rintro y ⟨p, rfl⟩ hyM
            by_cases h1 : ‖(p.1 : Euc 2)‖ = 1
            · rw [S1.stage1_thickening_eq m] at hyM
              rcases hyM with hyB | hyT
              · exact Set.disjoint_left.mp (hBase_caps m l c) hyB
                  (hCap_sub_orig ho hρ0 hρ ⟨p, rfl⟩)
              · rcases Set.mem_iUnion.mp hyT with ⟨j', hj'⟩
                let ar : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
                have hmem_kj :
                    ((Qv.capSmooth l c).swarmParSubCap sgn ho hρ0 hρ).disc.framing p ∈
                      (S1.t k).torusMap j '' modelPuncturedTorus4D := by
                  cases isB
                  · exact ⟨torusBasisAMap ar, s2i_torusBasisAMap_mem ar, hbasisA ar⟩
                  · exact ⟨torusBasisBMap ar, s2i_torusBasisBMap_mem ar, hbasisB ar⟩
                exact Set.disjoint_left.mp
                  (hTor_pw_any (fun h => hmk (congrArg Sigma.fst h).symm)) hmem_kj hj'
            · have hopen : (p.1 : Euc 2) ∈ OpenD2 :=
                mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) h1)
              exact Set.disjoint_left.mp (hOpen_disj c)
                (hOpenCap_sub_orig ho hρ0 hρ ⟨p, hopen, rfl⟩) hyM
          exact ⟨(hOpen_disj (jA l)).mono_left (hOpenCap_sub_orig hA8 hρ0 hρ),
                 (hOpen_disj (jB l)).mono_left (hOpenCap_sub_orig hB8 hρ0 hρ),
                 fun hmk => hFull_for false hmk,
                 fun hmk => hFull_for true hmk⟩
    hParDisjLocal := fun k₁ j₁ k₂ j₂ => by
      cases hk₁ : S1.kind k₁ j₁ with
      | localFill => trivial
      | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
          have h2 := hkind k₂ j₂
          cases hk₂ : S1.kind k₂ j₂ with
          | parallelTorus => trivial
          | localFill =>
              rw [hk₂] at h2; dsimp only
              have hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
              have hB8 : |-(8 * α)| ≤ 1 / 2 := by
                rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
              have hsub_lb :
                  (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
                    ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ < (S1.δ k₂).1 j₂ ∧ (p.2 : Euc 2) ∈ OpenD2}) ⊆
                  (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
                    ‖(p.1 : Euc 2) - (swarmS1Choice Qv k₂).u j₂‖ ≤ (S1.δ k₂).1 j₂}) :=
                Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))
              exact ⟨h2.1.symm.mono
                  (fun _ hx => Or.inr (Set.mem_iUnion₂.mpr ⟨l, jA l, hCap_sub_orig hA8 hρ0 hρ hx⟩)) hsub_lb,
                h2.1.symm.mono
                  (fun _ hx => Or.inr (Set.mem_iUnion₂.mpr ⟨l, jB l, hCap_sub_orig hB8 hρ0 hρ hx⟩)) hsub_lb⟩
    hParPairwise := fun k₁ j₁ k₂ j₂ => by
      cases hk₁ : S1.kind k₁ j₁ with
      | localFill => trivial
      | parallelTorus l₁ sgn₁ α₁ ρ₁ hα₁ hρ₁0 hρ₁ hA₁_eq hB₁_eq =>
          cases hk₂ : S1.kind k₂ j₂ with
          | localFill => trivial
          | parallelTorus l₂ sgn₂ α₂ ρ₂ hα₂ hρ₂0 hρ₂ hA₂_eq hB₂_eq =>
              dsimp only
              have hA₁ : |8 * α₁| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
              have hB₁ : |-(8 * α₁)| ≤ 1 / 2 := by
                rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
              have hA₂ : |8 * α₂| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
              have hB₂ : |-(8 * α₂)| ≤ 1 / 2 := by
                rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
              refine ⟨?_, fun hne => ?_⟩
              · have hne_ab : (⟨l₁, jA l₁⟩ : SwarmV4CapLabel Qv) ≠ ⟨l₂, jB l₂⟩ := by
                  intro h; have hl : l₁ = l₂ := congrArg Sigma.fst h; subst hl
                  cases eq_of_heq (Sigma.mk.inj h).2
                exact (hCapDisj hne_ab).mono (hCap_sub_orig hA₁ hρ₁0 hρ₁) (hCap_sub_orig hB₂ hρ₂0 hρ₂)
              · by_cases hll : l₁ = l₂
                · subst hll
                  have hpw := hTor_pw_any hne
                  constructor
                  · exact s2i_parSubCap_disjoint_of_bdry_disjoint (Qv.capSmooth l₁ (jA l₁))
                      (hCapInj ⟨l₁, jA l₁⟩) hA₁ hρ₁0 hρ₁ hA₂ hρ₂0 hρ₂ fun p₁ p₂ hEq =>
                      Set.disjoint_left.mp hpw
                        ⟨torusBasisAMap p₁, s2i_torusBasisAMap_mem p₁, hA₁_eq p₁⟩
                        ⟨torusBasisAMap p₂, s2i_torusBasisAMap_mem p₂, (hA₂_eq p₂).trans hEq.symm⟩
                  · exact s2i_parSubCap_disjoint_of_bdry_disjoint (Qv.capSmooth l₁ (jB l₁))
                      (hCapInj ⟨l₁, jB l₁⟩) hB₁ hρ₁0 hρ₁ hB₂ hρ₂0 hρ₂ fun p₁ p₂ hEq =>
                      Set.disjoint_left.mp hpw
                        ⟨torusBasisBMap p₁, s2i_torusBasisBMap_mem p₁, hB₁_eq p₁⟩
                        ⟨torusBasisBMap p₂, s2i_torusBasisBMap_mem p₂, (hB₂_eq p₂).trans hEq.symm⟩
                · exact ⟨(@hCapDisj ⟨l₁, jA l₁⟩ ⟨l₂, jA l₂⟩ (fun h => hll (congrArg Sigma.fst h))).mono
                      (hCap_sub_orig hA₁ hρ₁0 hρ₁) (hCap_sub_orig hA₂ hρ₂0 hρ₂),
                    (@hCapDisj ⟨l₁, jB l₁⟩ ⟨l₂, jB l₂⟩ (fun h => hll (congrArg Sigma.fst h))).mono
                      (hCap_sub_orig hB₁ hρ₁0 hρ₁) (hCap_sub_orig hB₂ hρ₂0 hρ₂)⟩
  }⟩

end EmbeddedCapUnconditionalClosure



/-- W4 canonical `v5` export of `swarm_torus_v4_canon_of_oblig2B_exact_only` directly in `Poincare4DModern.Core`. -/
theorem _root_.Poincare4DModern.Core.swarmV5_torus_v5_canon_of_oblig2B_exact_only
    (hStage2_exact : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv)
      (ε : SwarmV4CapLabel Qv → ℝ) (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
      (F : SwarmSelectedParSubcapFamily Qv ε)
      (_hIdx : F.Idx = SwarmCombinedCapIdx S1)
      (pair : ∀ a b : F.Idx,
        SwarmFilledPairing r (stage4LoopFillRadius_A3 η_fill) Qv.Q.bodyObstacle_v4
          (F.cap a).disc.core (F.cap b).disc.core
          {p : ClosedD2 × ClosedD2 |
            (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
            (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
      (Z_fill : Set M),
      IsClosed Z_fill →
      Disjoint Z_fill Qv.Q.bodyObstacle_v4 →
      (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
          (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
          (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
              p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
              ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
          Set.range D ⊆ Z_fill ∧
          HasControlDiameter r (stage4LoopFillRadius_A3 η_fill) (Set.range D)) →
      (∀ (n : Qv.Q.S.κ → ℕ) (a_cap : Qv.Q.S.κ → ℝ), (∀ l, 0 < a_cap l) →
        ∃ (α : ∀ l, Fin (n l) → ℝ) (w : Qv.Q.S.κ → ℝ),
          (∀ l, 0 < w l) ∧
          (∀ l i, 0 < α l i ∧ α l i ≤ a_cap l ∧ α l i ≤ 1 / 200 ∧ w l ≤ α l i / 8) ∧
          ∀ (sgn : ∀ l, Fin (n l) → Bool) (ρ : ∀ l, Fin (n l) → ℝ)
            (hρ0 : ∀ l i, 0 < ρ l i), (∀ l i, ρ l i ≤ w l) →
            ∃ (hα : ∀ l i, |α l i| ≤ 1 / 16) (hρ : ∀ l i, ρ l i ≤ 1 / 32)
              (t : ∀ l i, SwarmLiftedParallelTorus Qv l (sgn l i) (α l i) (ρ l i)
                (hα l i) (hρ0 l i) (hρ l i)),
              Pairwise (fun a b : Σ l, Fin (n l) =>
                Disjoint ((t a.1 a.2).torusMap '' swarmFullThickTorus4D)
                  ((t b.1 b.2).torusMap '' swarmFullThickTorus4D)) ∧
              (∀ l i (x : SwarmStage1ParPunctureIdx S1)
                  (hαx : |S1.parTorusAlpha x.1 x.2.1 x.2.2| ≤ 1 / 16)
                  (hρx0 : 0 < S1.parTorusRho x.1 x.2.1 x.2.2)
                  (hρx : S1.parTorusRho x.1 x.2.1 x.2.2 ≤ 1 / 32),
                Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
                  ((swarmLiftParTorus Qv hLift (S1.parTorusLabel x.1 x.2.1 x.2.2)
                    (S1.parTorusSgn x.1 x.2.1 x.2.2) hαx hρx0 hρx).torusMap ''
                      swarmFullThickTorus4D)) ∧
              (∀ l i (η_n : ℝ),
                Disjoint ((t l i).torusMap '' swarmFullThickTorus4D)
                  ((fun u : SphereS2 => (Qv.Q.cornerChart l).chart.scaledEmbed
                    (swarmBlendNeckShifted η_n (u.1, 0))) '' swarmContractionNeck)) ∧
              (∀ l i, Disjoint ((t l i).torusMap '' swarmFullThickTorus4D) Z_fill)) →
      ∃ R : SwarmTwoRoundBranchResolution S1 (swarmGuidePieceRadius η_fill),
        ∀ (S2_r1 : SwarmTorusStage2BranchHandoff S1 (swarmGuidePieceRadius η_fill)),
          (∀ k j, (S2_r1.GA k j).bodyCarrier ⊆ R.totalBodyEnv k (.inl j)) →
          (∀ k j, (S2_r1.GB k j).bodyCarrier ⊆ R.totalBodyEnv k (.inr j)) →
          (∀ k j, (S2_r1.GA k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inl j)) →
          (∀ k j, (S2_r1.GB k j).openCapsCarrier ⊆ R.totalOpenCapsEnv k (.inr j)) →
          Nonempty (SwarmRound2ExactCoreUpdateData
            (η_branch := swarmGuidePieceRadius η_fill)
            (η_capB := chainControlRadius (swarmGuideDualCoreRadius η_fill) 3 (by omega))
            S2_r1)) :
    P1AStage4TorusAttachments_v5_canon :=
  swarm_torus_v4_canon_of_oblig2B_exact_only hStage2_exact

end SwarmV5

end Poincare4DModern.Core
