import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_03_Stage4Reduction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_01_AuditAndObstructions4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusRound2Prod_04_PureStage1Closer_V5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY_F3_R2 — Frontier #3 Stage-4 Sub3: Round-2 Exact Core Update Existence & Slab Avoidance
Module 01: 2nd-Level Top-Down Skeleton & Witness-Form Reduction
(`BKKPR15_16Stage4_SwarmP1AF3_R2_01_Skeleton4D`)

Targets the exact Stage-4 Sub3 named goal `P1AStage4Sub3_Round2ExactCoreUpdate Extra Inv2`
from `BKKPR15_16Stage4_SwarmP1AExtra_03_Stage4Reduction4D` in **WITNESS FORM** (NOT universal over
arbitrary adversarial `S2_r1`, so Obstruction 8 is dead via `v6attack_obstruction8_basisA/B_impossible`
and Obstruction 9D is avoided by working with post-puncture `bodyCarrier` rather than unpunctured
`coarseBodyEnv`).

## Structure
1. **Exact Dual Core Decomposition (`ExactDualCoreDecomp`)**:
   - `swarmP1AF3R2_exactDualCore_decomp`: whenever `M_B` agrees with `swarmModelMeridianB` on
     `{1/2 ≤ ‖p.1‖}`, `SwarmV5.swarmRound2ExactDualCore Qv k M_B` equals the union of the **fixed**
     3D neck + outer `w 1 = 0` slab `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k` (containing
     `v6attack_capBOuterSlab Qv k`) and the **inner** 2D core `M_B.disc.core '' {u | ‖u‖ < 1/2}`.
   - `swarmP1AF3R2_canonicalCapB_valid`: unconditional validity certificate for canonical
     `M_B k := Qv.capSmooth k (swarmP1AF3R2_capBIdx Qv k)` via `SwarmV5.swarm_round2Prod_canonical_capB_valid`.
2. **Four Named 2nd-Level Sublemmas (`SwarmP1AF3R2SublemmasOf Extra Inv2`)**:
   - `SwarmP1AF3R2Sub1_SlabRetraction`: Claude Msg 09 §2.3 compliant 5-face cup retraction clearing
     any continuous filling disc `D : C(ClosedD2, M)` (zero smooth/Lipschitz regularity required!)
     simultaneously off `⋃ k, swarmRound2ModelExactNeckAndSlab Qv k` while fixing `BoundaryS1`,
     preserving `Z_obs ⊇ bodyObstacle_v4`, and preserving `HasControlDiameter`.
   - `SwarmP1AF3R2Sub2_Stage1ExactDualClear Extra`: certifies canonical `M_B` validity + Stage-1
     tori `(S1.t l).torusMap j '' modelPuncturedTorus4D` + `.localFill` balls clearing
     `swarmRound2ExactDualCore Qv k (M_B k)`.
   - `SwarmP1AF3R2Sub3_S2BodyExactDualClear Extra Inv2`: Obstruction-9D-free witness-form clearance
     for Stage-2 bodies `(S2_r1.GA/GB l j).bodyCarrier` against `swarmRound2ExactDualCore Qv k (M_B' k)`.
   - `SwarmP1AF3R2Sub4_TopCapCoreUpdate Extra Inv2`: Round-2 top-cap 2D core separation from
     `swarmRound2ExactDualCore Qv k (M_B' k)` (supporting both direct `ofExistingTopCaps` and
     ambient-diffeo / Whitney core updates preserving bodies, collars, finiteness, and diameters).
3. **Top-Down Reductions (`R2TopDownReductions`)**:
   - `swarmP1AF3R2_exists_exactCoreUpdate_of_sublemmas`: explicit witness form
     `∃ M_B, ∃ U : SwarmRound2ExactCoreUpdateData S2_r1, U.M_B = M_B`.
   - `swarmP1AF3R2_sub3_of_sublemmas`: discharges literal `P1AStage4Sub3_Round2ExactCoreUpdate Extra Inv2`.
   - `swarmP1AF3R2_sub4_of_existingTopCaps`: modular constructor discharging Sublemma 4 via
     `SwarmV5.SwarmRound2ExactCoreUpdateData.ofExistingTopCaps`.
   - `swarmP1AF3R2_sub3_canonicalExactInv_of_stage1Clear`: direct witness-chain closure on
     `SwarmP1AF3R2CanonicalExactInv` from Stage-1 exact-dual clearance alone.
   - `swarmP1AF3R2_hP1A_v3_of_sub2_and_r2Sublemmas`: end-to-end link into untouched frozen `hP1A_v3`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section ExactDualCoreDecomp

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Canonical B-cap index on the genus-1 transverse surface at `k`. -/
abbrev swarmP1AF3R2_capBIdx
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    PreparedCapIndex (Qv.Q.transverseSurface k) :=
  Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)

/-- Canonical Round-2 B-cap `Qv.capSmooth k B`. -/
abbrev swarmP1AF3R2_canonicalCapB
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (swarmP1AF3R2_capBIdx Qv k)) :=
  Qv.capSmooth k (swarmP1AF3R2_capBIdx Qv k)

/-- Validity predicate for a candidate Round-2 B-cap family `M_B` (matching the 4 validity
fields of `SwarmV5.SwarmRound2ExactCoreUpdateData`). -/
structure SwarmP1AF3R2ValidCapB
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (M_B : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (swarmP1AF3R2_capBIdx Qv k))) :
    Prop where
  hMB_collar : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (M_B k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)
  hMB_small : ∀ k, HasControlDiameter r
    (chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
    (Set.range (M_B k).disc.framing)
  hMB_collar_core : ∀ k l : Qv.Q.S.κ,
    Disjoint (Set.range (M_B k).disc.core) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hMB_whitney_core : ∀ k l : Qv.Q.S.κ,
    Disjoint (Set.range (M_B k).disc.core) (Set.range (Qv.Q.S.whitney l).core)

/-- **Unconditional Validity of Canonical `Qv.capSmooth k B`** at `stage4TwoRoundEta_v4 η_fill`. -/
theorem swarmP1AF3R2_canonicalCapB_valid
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) :
    SwarmP1AF3R2ValidCapB Qv (swarmP1AF3R2_canonicalCapB Qv) :=
  { hMB_collar := fun k => (SwarmV5.swarm_round2Prod_canonical_capB_valid Qv k).1
    hMB_small := fun k => (SwarmV5.swarm_round2Prod_canonical_capB_valid Qv k).2.1
    hMB_collar_core := fun k => (SwarmV5.swarm_round2Prod_canonical_capB_valid Qv k).2.2.1
    hMB_whitney_core := fun k => (SwarmV5.swarm_round2Prod_canonical_capB_valid Qv k).2.2.2 }

/-- **Exact Dual Core Decomposition**: for ANY `M_B` matching `swarmModelMeridianB` on
`{1/2 ≤ ‖p.1‖}`, `swarmRound2ExactDualCore Qv k M_B` splits into the FIXED 3D model contraction
neck + outer `w 1 = 0` slab (`swarmRound2ModelExactNeckAndSlab Qv k`) union ONLY the open inner
2D core `M_B.disc.core '' {u | ‖u‖ < 1/2}`! -/
theorem swarmP1AF3R2_exactDualCore_decomp
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ)
    (M_B : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (swarmP1AF3R2_capBIdx Qv k)))
    (hMB_collar : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      M_B.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)) :
    SwarmV5.swarmRound2ExactDualCore Qv k M_B =
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ∪
        (M_B.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2}) := by
  ext y
  unfold SwarmV5.swarmRound2ExactDualCore SwarmV5.swarmRound2ModelExactNeckAndSlab
  constructor
  · rintro ((hNeck | ⟨p, ⟨hp_half, hp_w1⟩, rfl⟩) | ⟨u, rfl⟩)
    · exact Or.inl (Or.inl hNeck)
    · rw [hMB_collar p hp_half]
      exact Or.inl (Or.inr ⟨swarmModelMeridianB.framing p, ⟨p, ⟨hp_half, hp_w1⟩, rfl⟩, rfl⟩)
    · by_cases hu : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖
      · let p : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hcore_eq : M_B.disc.core u = M_B.disc.framing p := rfl
        rw [hcore_eq, hMB_collar p hu]
        exact Or.inl (Or.inr ⟨swarmModelMeridianB.framing p, ⟨p, ⟨hu, rfl⟩, rfl⟩, rfl⟩)
      · exact Or.inr ⟨u, not_le.mp hu, rfl⟩
  · rintro ((hNeck | ⟨_, ⟨p, ⟨hp_half, hp_w1⟩, rfl⟩, rfl⟩) | ⟨u, _, rfl⟩)
    · exact Or.inl (Or.inl hNeck)
    · exact Or.inl (Or.inr ⟨p, ⟨hp_half, hp_w1⟩, hMB_collar p hp_half⟩)
    · exact Or.inr ⟨u, rfl⟩

/-- Exact characterization of disjointness from `swarmRound2ExactDualCore Qv k M_B`:
disjoint from fixed `swarmRound2ModelExactNeckAndSlab Qv k` AND from inner 2D core `{‖u‖ < 1/2}`. -/
lemma swarmP1AF3R2_disj_exactDualCore_iff
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ)
    (M_B : SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (swarmP1AF3R2_capBIdx Qv k)))
    (hMB_collar : ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      M_B.disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p))
    {S : Set M} :
    Disjoint S (SwarmV5.swarmRound2ExactDualCore Qv k M_B) ↔
      Disjoint S (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) ∧
      Disjoint S (M_B.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2}) := by
  rw [swarmP1AF3R2_exactDualCore_decomp Qv k M_B hMB_collar, disjoint_union_right]

/-- `v6attack_capBOuterSlab Qv k` is literally the second component of
`SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k`. -/
lemma swarmP1AF3R2_modelExactNeckAndSlab_eq_union_v6Slab
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k =
      ((fun u : SphereS2 => (Qv.Q.cornerChart k).chart.scaledEmbed
        (swarmBlendNeckShifted (1 / 16) (u.1, 0))) '' swarmContractionNeck) ∪
      v6attack_capBOuterSlab Qv k := rfl

end ExactDualCoreDecomp

/-! ## Section 2: Four Named 2nd-Level Sublemmas for Stage-4 Sub3 (`AGY_F3_R2`) -/

section R2NamedSublemmas

/-- **2nd-Level Sublemma R2.1 (`SwarmP1AF3R2Sub1_SlabRetraction`)** — *Claude Msg 09 §2.3 compliant*:
Simultaneous 5-face cup retraction clearing ANY continuous filling disc `D : C(ClosedD2, M)`
(zero smooth/Lipschitz regularity assumption!) off every `swarmRound2ModelExactNeckAndSlab Qv k`
(contraction neck + 3D outer `w 1 = 0` slab `v6attack_capBOuterSlab Qv k`), while:
1. fixing `BoundaryS1` verbatim,
2. preserving `Disjoint (Set.range D') Z_obs` for any closed `Z_obs ⊇ Qv.Q.bodyObstacle_v4`, and
3. preserving `HasControlDiameter` with at most one `chainControlRadius _ 3` step. -/
def SwarmP1AF3R2Sub1_SlabRetraction : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    V6AttackFrontier2Extra Qv →
    ∀ {Z_obs : Set M} (_hZ_cl : IsClosed Z_obs) (_hBody_sub : Qv.Q.bodyObstacle_v4 ⊆ Z_obs)
      (_hSlab_obs : ∀ k : Qv.Q.S.κ,
        Disjoint (v6attack_capBOuterSlab Qv k \ (Qv.Q.transverseSurface k).body.thickening) Z_obs)
      {η_in η_out : ControlRadius}
      (_hη_in : ∀ t, η_in t ≤ chainControlRadius η_out 3 (by omega) t)
      (_hη_ball : ∀ t, stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
        chainControlRadius η_out 3 (by omega) t)
      (D : C(ClosedD2, M)),
      Disjoint (Set.range D) Z_obs →
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range (D ∘ boundaryS1ToD2)) (v6attack_capBOuterSlab Qv k)) →
      HasControlDiameter r η_in (Set.range D) →
      ∃ D' : C(ClosedD2, M),
        (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) = D (boundaryS1ToD2 z)) ∧
        (∀ k : Qv.Q.S.κ, Disjoint (Set.range D') (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) ∧
        Disjoint (Set.range D') Z_obs ∧
        HasControlDiameter r η_out (Set.range D')

/-- **2nd-Level Sublemma R2.2 (`SwarmP1AF3R2Sub2_Stage1ExactDualClear`)**:
Produces a valid Round-2 B-cap family `M_B` (e.g. canonical `Qv.capSmooth k B` under
`capB_inner_core_disj_own_body`) whose `swarmRound2ExactDualCore Qv k (M_B k)` avoids every
Stage-1 torus `(S1.t l).torusMap j '' modelPuncturedTorus4D` and every `.localFill` open ball. -/
def SwarmP1AF3R2Sub2_Stage1ExactDualClear (Extra : P1AStage3ExtraPred) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
      SwarmV5.SwarmOblig2BStage1KindClear S1 →
      ∃ M_B : ∀ k : Qv.Q.S.κ,
          SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (swarmP1AF3R2_capBIdx Qv k)),
        SwarmP1AF3R2ValidCapB Qv M_B ∧
        (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
          (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k))) ∧
        (∀ k l (j : Fin (S1.C l).g), match S1.kind l j with
          | .localFill .. =>
              Disjoint ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
                ‖(p.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j ∧ (p.2 : Euc 2) ∈ OpenD2}))
                (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k))
          | .parallelTorus .. => True)

/-- **2nd-Level Sublemma R2.3 (`SwarmP1AF3R2Sub3_S2BodyExactDualClear`)**:
Obstruction-9D-free witness-form clearance for Stage-2 bodies: starting from a valid Stage-1-clear
B-cap family `M_B` and a constructed Round-1 Stage-2 handoff `S2_r1` satisfying `Inv2`, yields a
valid Stage-1-clear B-cap family `M_B'` (either `M_B` itself when `S2_r1` is punctured around `M_B`
hits, or a half-collar-preserving push-off) whose `swarmRound2ExactDualCore Qv k (M_B' k)` avoids
every Stage-2 body `(S2_r1.GA l j).bodyCarrier` and `(S2_r1.GB l j).bodyCarrier`. -/
def SwarmP1AF3R2Sub3_S2BodyExactDualClear
    (Extra : P1AStage3ExtraPred) (Inv2 : P1AStage4Round1InvPred) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
      SwarmV5.SwarmOblig2BStage1KindClear S1 →
      ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
        Inv2 η_fill Qv hLift S1 S2_r1 →
        ∀ (M_B : ∀ k : Qv.Q.S.κ,
            SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (swarmP1AF3R2_capBIdx Qv k))),
          SwarmP1AF3R2ValidCapB Qv M_B →
          (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
            (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k))) →
          ∃ M_B' : ∀ k : Qv.Q.S.κ,
              SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (swarmP1AF3R2_capBIdx Qv k)),
            SwarmP1AF3R2ValidCapB Qv M_B' ∧
            (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
              (SwarmV5.swarmRound2ExactDualCore Qv k (M_B' k))) ∧
            (∀ k l j,
              Disjoint (S2_r1.GA l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B' k)) ∧
              Disjoint (S2_r1.GB l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B' k)))

/-- **2nd-Level Sublemma R2.4 (`SwarmP1AF3R2Sub4_TopCapCoreUpdate`)**:
Given a valid B-cap family `M_B'` already clearing all Stage-1 tori and Stage-2 bodies of `S2_r1`,
constructs updated Stage-2 top caps `AA', AB', BA', BB'` (either unchanged via `ofExistingTopCaps`
or updated via ambient diffeomorphisms / Whitney moves) clearing `swarmRound2ExactDualCore Qv k (M_B' k)`
at the 2D core level and packaging into a literal `SwarmV5.SwarmRound2ExactCoreUpdateData S2_r1`
with `U.M_B = M_B'`. -/
def SwarmP1AF3R2Sub4_TopCapCoreUpdate
    (Extra : P1AStage3ExtraPred) (Inv2 : P1AStage4Round1InvPred) : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
      SwarmV5.SwarmOblig2BStage1KindClear S1 →
      ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
        Inv2 η_fill Qv hLift S1 S2_r1 →
        ∀ (M_B' : ∀ k : Qv.Q.S.κ,
            SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (swarmP1AF3R2_capBIdx Qv k))),
          SwarmP1AF3R2ValidCapB Qv M_B' →
          (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
            (SwarmV5.swarmRound2ExactDualCore Qv k (M_B' k))) →
          (∀ k l j,
            Disjoint (S2_r1.GA l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B' k)) ∧
            Disjoint (S2_r1.GB l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B' k))) →
          ∃ U : SwarmV5.SwarmRound2ExactCoreUpdateData
              (η_branch := SwarmV5.swarmGuidePieceRadius η_fill)
              (η_capB := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
              S2_r1,
            U.M_B = M_B'

/-- Bundled 2nd-level Round-2 sublemma package parametric over `(Extra, Inv2)`. -/
structure SwarmP1AF3R2SublemmasOf
    (Extra : P1AStage3ExtraPred) (Inv2 : P1AStage4Round1InvPred) : Prop where
  sub1_slabRetraction : SwarmP1AF3R2Sub1_SlabRetraction
  sub2_stage1ExactDual : SwarmP1AF3R2Sub2_Stage1ExactDualClear Extra
  sub3_s2BodyExactDual : SwarmP1AF3R2Sub3_S2BodyExactDualClear Extra Inv2
  sub4_topCapCoreUpdate : SwarmP1AF3R2Sub4_TopCapCoreUpdate Extra Inv2

/-- Strengthened Obstruction-9D-free Round-1 witness invariant carrying BOTH post-puncture body
clearance AND top-cap 2D core clearance against canonical `Qv.capSmooth k B`'s exact dual core
(extensible witness-chain invariant matching `SwarmP1AExtra_03`'s `Inv2` slot!). -/
def SwarmP1AF3R2CanonicalExactInv : P1AStage4Round1InvPred :=
  fun _ _ _ _ _ _ _ _ _ _ Qv _ S1 S2_r1 =>
    ∀ (k l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus),
      let dualCore := SwarmV5.swarmRound2ExactDualCore Qv k (swarmP1AF3R2_canonicalCapB Qv k)
      Disjoint (S2_r1.GA l j).bodyCarrier dualCore ∧
      Disjoint (S2_r1.GB l j).bodyCarrier dualCore ∧
      (∀ r', Disjoint (Set.range ((S2_r1.GA l j).childA r').disc.core) dualCore) ∧
      (∀ r', Disjoint (Set.range ((S2_r1.GA l j).childB r').disc.core) dualCore) ∧
      (∀ r', Disjoint (Set.range ((S2_r1.GB l j).childA r').disc.core) dualCore) ∧
      (∀ r', Disjoint (Set.range ((S2_r1.GB l j).childB r').disc.core) dualCore)

/-- `SwarmP1AF3R2CanonicalExactInv` strictly refines `P1AStage4Round1CleanInv`. -/
lemma swarmP1AF3R2_canonicalExactInv_implies_cleanInv
    {η_fill : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    (hInv : SwarmP1AF3R2CanonicalExactInv η_fill Qv hLift S1 S2_r1) :
    P1AStage4Round1CleanInv η_fill Qv hLift S1 S2_r1 := by
  intro k l j
  have hCol := (swarmP1AF3R2_canonicalCapB_valid Qv).hMB_collar k
  have hSub : SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ⊆
      SwarmV5.swarmRound2ExactDualCore Qv k (swarmP1AF3R2_canonicalCapB Qv k) := by
    rw [swarmP1AF3R2_exactDualCore_decomp Qv k _ hCol]
    exact subset_union_left
  exact ⟨(hInv k l j).1.mono_right hSub, (hInv k l j).2.1.mono_right hSub⟩

end R2NamedSublemmas

/-! ## Section 3: 2nd-Level Top-Down Reductions & Modular Sublemma-4 Constructors -/

section R2TopDownReductions

/-- **Explicit Witness-Form Existence Reduction**:
From `SwarmP1AF3R2SublemmasOf Extra Inv2`, produces an explicit `M_B` witness and
`U : SwarmV5.SwarmRound2ExactCoreUpdateData S2_r1` with `U.M_B = M_B`. -/
theorem swarmP1AF3R2_exists_exactCoreUpdate_of_sublemmas
    {Extra : P1AStage3ExtraPred} {Inv2 : P1AStage4Round1InvPred}
    (hR2 : SwarmP1AF3R2SublemmasOf Extra Inv2)
    (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_slab : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (hS1_kind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (hInv2 : Inv2 η_fill Qv hLift S1 S2_r1) :
    ∃ (M_B : ∀ k : Qv.Q.S.κ,
        SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (swarmP1AF3R2_capBIdx Qv k)))
      (U : SwarmV5.SwarmRound2ExactCoreUpdateData
        (η_branch := SwarmV5.swarmGuidePieceRadius η_fill)
        (η_capB := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
        S2_r1),
      U.M_B = M_B := by
  obtain ⟨M_B, hMB_val, hTor, -⟩ :=
    hR2.sub2_stage1ExactDual η_fill Qv hLift hEx S1 hS1_slab hS1_kind
  obtain ⟨M_B', hMB'_val, hTor', hBody'⟩ :=
    hR2.sub3_s2BodyExactDual η_fill Qv hLift hEx S1 hS1_slab hS1_kind S2_r1 hInv2 M_B hMB_val hTor
  obtain ⟨U, hU_eq⟩ :=
    hR2.sub4_topCapCoreUpdate η_fill Qv hLift hEx S1 hS1_slab hS1_kind S2_r1 hInv2 M_B' hMB'_val hTor' hBody'
  exact ⟨M_B', U, hU_eq⟩

/-- **Flagship 2nd-Level Top-Down Reduction for Stage-4 Sub3 (`swarmP1AF3R2_sub3_of_sublemmas`)**:
Discharges literal `P1AStage4Sub3_Round2ExactCoreUpdate Extra Inv2` (from
`SwarmP1AExtra_03_Stage4Reduction4D`) from our 4 named 2nd-level sublemmas! -/
theorem swarmP1AF3R2_sub3_of_sublemmas
    {Extra : P1AStage3ExtraPred} {Inv2 : P1AStage4Round1InvPred}
    (hR2 : SwarmP1AF3R2SublemmasOf Extra Inv2) :
    P1AStage4Sub3_Round2ExactCoreUpdate Extra Inv2 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx S1 hS1_slab hS1_kind S2_r1 hInv2
  obtain ⟨_, U, _⟩ :=
    swarmP1AF3R2_exists_exactCoreUpdate_of_sublemmas hR2 η_fill Qv hLift hEx S1 hS1_slab hS1_kind S2_r1 hInv2
  exact ⟨U⟩

/-- **Modular Sublemma-4 Constructor (Mode A — `ofExistingTopCaps`)**:
Whenever existing Stage-2 top-cap 2D cores already avoid `swarmRound2ExactDualCore Qv k (M_B' k)`,
immediately discharges `SwarmP1AF3R2Sub4_TopCapCoreUpdate` via `ofExistingTopCaps`! -/
theorem swarmP1AF3R2_sub4_of_existingTopCaps
    {Extra : P1AStage3ExtraPred} {Inv2 : P1AStage4Round1InvPred}
    (hTopClear : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv),
      Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
          (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
        SwarmV5.SwarmOblig2BStage1KindClear S1 →
        ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
          Inv2 η_fill Qv hLift S1 S2_r1 →
          ∀ (M_B' : ∀ k : Qv.Q.S.κ,
              SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (swarmP1AF3R2_capBIdx Qv k))),
            SwarmP1AF3R2ValidCapB Qv M_B' →
            (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
              (SwarmV5.swarmRound2ExactDualCore Qv k (M_B' k))) →
            (∀ k l j,
              Disjoint (S2_r1.GA l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B' k)) ∧
              Disjoint (S2_r1.GB l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B' k))) →
            ∀ k l j,
              let dualCore := SwarmV5.swarmRound2ExactDualCore Qv k (M_B' k)
              (∀ r', Disjoint (Set.range ((S2_r1.GA l j).childA r').disc.core) dualCore) ∧
              (∀ r', Disjoint (Set.range ((S2_r1.GA l j).childB r').disc.core) dualCore) ∧
              (∀ r', Disjoint (Set.range ((S2_r1.GB l j).childA r').disc.core) dualCore) ∧
              (∀ r', Disjoint (Set.range ((S2_r1.GB l j).childB r').disc.core) dualCore)) :
    SwarmP1AF3R2Sub4_TopCapCoreUpdate Extra Inv2 := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx S1 hS1_slab hS1_kind S2_r1 hInv2 M_B' hVal hTor hBody
  refine ⟨SwarmV5.SwarmRound2ExactCoreUpdateData.ofExistingTopCaps S2_r1 M_B'
    hVal.hMB_collar hVal.hMB_small hVal.hMB_collar_core hVal.hMB_whitney_core
    hTor hBody
    (hTopClear η_fill Qv hLift hEx S1 hS1_slab hS1_kind S2_r1 hInv2 M_B' hVal hTor hBody), rfl⟩

/-- **Direct Witness-Chain Closure on `SwarmP1AF3R2CanonicalExactInv`**:
As soon as canonical `Qv.capSmooth k B` clears Stage-1 tori (`hTor`), `P1AStage4Sub3_Round2ExactCoreUpdate`
holds immediately on `SwarmP1AF3R2CanonicalExactInv` via `ofExistingTopCaps`! -/
theorem swarmP1AF3R2_sub3_canonicalExactInv_of_stage1Clear
    {Extra : P1AStage3ExtraPred}
    (hStage1 : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv),
      Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
      ∀ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
        (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
          (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
        SwarmV5.SwarmOblig2BStage1KindClear S1 →
        ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
          (SwarmV5.swarmRound2ExactDualCore Qv k (swarmP1AF3R2_canonicalCapB Qv k))) :
    P1AStage4Sub3_Round2ExactCoreUpdate Extra SwarmP1AF3R2CanonicalExactInv := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx S1 hS1_slab hS1_kind S2_r1 hInv2
  have hVal := swarmP1AF3R2_canonicalCapB_valid Qv
  exact ⟨SwarmV5.SwarmRound2ExactCoreUpdateData.ofExistingTopCaps S2_r1
    (swarmP1AF3R2_canonicalCapB Qv)
    hVal.hMB_collar hVal.hMB_small hVal.hMB_collar_core hVal.hMB_whitney_core
    (hStage1 η_fill Qv hLift hEx S1 hS1_slab hS1_kind)
    (fun k l j => ⟨(hInv2 k l j).1, (hInv2 k l j).2.1⟩)
    (fun k l j => ⟨(hInv2 k l j).2.2.1, (hInv2 k l j).2.2.2.1,
      (hInv2 k l j).2.2.2.2.1, (hInv2 k l j).2.2.2.2.2⟩)⟩

/-- **End-to-End Link to Untouched Frozen `Poincare4DModern.Core.hP1A_v3`**:
Wires our 2nd-level Round-2 sublemma package directly into `SwarmP1AExtra_03`'s master reduction. -/
theorem swarmP1AF3R2_hP1A_v3_of_sub2_and_r2Sublemmas
    {Extra : P1AStage3ExtraPred} {Inv2 : P1AStage4Round1InvPred}
    (hW : P1AWhitneyCompletionWithExtraHyp Extra)
    (hSub2 : P1AStage4Sub2_Round1BranchHandoff Extra Inv2)
    (hR2 : SwarmP1AF3R2SublemmasOf Extra Inv2) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AExtra_hP1A_v3_of_extra_and_sub2_sub3 hW hSub2 (swarmP1AF3R2_sub3_of_sublemmas hR2)

end R2TopDownReductions

#print axioms swarmP1AF3R2_canonicalCapB_valid
#print axioms swarmP1AF3R2_exactDualCore_decomp
#print axioms swarmP1AF3R2_exists_exactCoreUpdate_of_sublemmas
#print axioms swarmP1AF3R2_sub3_of_sublemmas
#print axioms swarmP1AF3R2_sub4_of_existingTopCaps
#print axioms swarmP1AF3R2_sub3_canonicalExactInv_of_stage1Clear
#print axioms swarmP1AF3R2_hP1A_v3_of_sub2_and_r2Sublemmas

end Poincare4DModern.Core
