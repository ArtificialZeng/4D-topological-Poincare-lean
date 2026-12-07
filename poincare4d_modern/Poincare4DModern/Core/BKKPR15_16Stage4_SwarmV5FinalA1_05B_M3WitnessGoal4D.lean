import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalA1_05_UncondBaseM1M2AndM4Bridge4D

/-!
# AGY #70 — Witness-Form M3 Goal & Reductions (`SwarmV5FinalA1_05B_M3WitnessGoal4D`)

Implements `coord_lead/W2/CLAUDE_LEAD_MSG_08.md` §3 step 1 (weakening the universal M3 goal
`SwarmV5FinalM3Hyp_A1` to the existential witness-form goal `SwarmV5FinalM3WitnessHyp_A1`, with
ZERO changes to the frozen Amendment **A1** specification `SwarmV5FinalM2_A1` or any base file):

1. `SwarmV5FinalM3WitnessHyp_A1`:
   `∀ η_fill P A, ∃ fb pre (m2 : SwarmV5FinalM2_A1 fb pre), Nonempty (SwarmV5TubedCapsPackage m2.S3')`
2. `swarmV5Final_m4_A1_of_M3Witness : SwarmV5FinalM3WitnessHyp_A1 → P1AWhitneyCompletionHyp_v5_canon`
   (directly via `swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps`).
3. `swarmV5FinalM3Witness_A1_of_M3 : SwarmV5FinalM3Hyp_A1 → SwarmV5FinalM3WitnessHyp_A1`
   (via Claude-gated unconditional `swarmV5Final_exists_base_m1_and_m2_A1`, `visited=60,706`).
4. Witness-form hooks matching §3 steps 2–3 (`SwarmV5FinalM3OfThreeClearHyp_A1`,
   `SwarmV5FinalM3ThinnedWitnessHyp_A1`, `SwarmV5FinalM3SublemmasWitnessHyp_A1`) so M3.1–M3.4 can
   use `SwarmV5FinalM1ThreeClear fb pre` and any extra properties of the constructed `m2` as
   explicit hypotheses without adding fields to `SwarmV5FinalM2_A1`.

All declarations depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
*(Does NOT create `Accept/Swarm_P1A_Stage4_V5.lean` or `Final/Frontier_Swarm_V5.lean`.)*
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section M3WitnessGoalA1

/-- **Witness-form M3 goal on frozen Amendment A1 (`SwarmV5FinalM3WitnessHyp_A1`)**
(`CLAUDE_LEAD_MSG_08.md` §3 step 1): weaker than universal `SwarmV5FinalM3Hyp_A1` because M3 only
needs to hold for the constructed triple `(fb, pre, m2)` rather than every arbitrary `(fb, pre, m2)`. -/
def SwarmV5FinalM3WitnessHyp_A1 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))),
    ∃ (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
      (m2 : SwarmV5FinalM2_A1 fb pre),
      Nonempty (SwarmV5TubedCapsPackage m2.S3')

/-- **Flagship reduction 1 (`swarmV5Final_m4_A1_of_M3Witness`)**:
Direct closure of literal `P1AWhitneyCompletionHyp_v5_canon` from the weaker existential witness
goal `SwarmV5FinalM3WitnessHyp_A1`, via `swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps`. -/
theorem swarmV5Final_m4_A1_of_M3Witness
    (hW : SwarmV5FinalM3WitnessHyp_A1) :
    P1AWhitneyCompletionHyp_v5_canon := by
  apply swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨fb, pre, m2, ⟨caps⟩⟩ := hW η_fill P A
  exact ⟨m2.S3', fb.B.hcoreF, fun i => by change (fb.B.S3.S.G' i).core = _; rw [fb.B.hG_eq], ⟨caps⟩⟩

/-- **Flagship reduction 2 (`swarmV5FinalM3Witness_A1_of_M3`)**:
Universal `SwarmV5FinalM3Hyp_A1` implies witness-form `SwarmV5FinalM3WitnessHyp_A1`, using
unconditional `swarmV5Final_exists_base_m1_and_m2_A1`. -/
theorem swarmV5FinalM3Witness_A1_of_M3
    (hM3 : SwarmV5FinalM3Hyp_A1) :
    SwarmV5FinalM3WitnessHyp_A1 := by
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨fb, pre, ⟨m2⟩⟩ := swarmV5Final_exists_base_m1_and_m2_A1 η_fill P A
  exact ⟨fb, pre, m2, hM3 η_fill P A fb pre m2⟩

/-- `ThreeClear`-guarded M3 goal (`CLAUDE_LEAD_MSG_08.md` §3 step 2): M3 may use
`SwarmV5FinalM1ThreeClear fb pre` explicitly without modifying `SwarmV5FinalM2_A1`. -/
def SwarmV5FinalM3OfThreeClearHyp_A1 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (_hC : SwarmV5FinalM1ThreeClear fb pre)
    (m2 : SwarmV5FinalM2_A1 fb pre),
    Nonempty (SwarmV5TubedCapsPackage m2.S3')

/-- `SwarmV5FinalM3OfThreeClearHyp_A1` discharges `SwarmV5FinalM3WitnessHyp_A1` via
unconditional `swarmV5Final_exists_m1ThreeClear` + `swarmV5FinalM2_A1_of_threeClear`. -/
theorem swarmV5FinalM3Witness_A1_of_threeClear
    (hM3 : SwarmV5FinalM3OfThreeClearHyp_A1) :
    SwarmV5FinalM3WitnessHyp_A1 := by
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨fb, pre, hC⟩ := swarmV5Final_exists_m1ThreeClear η_fill P A
  obtain ⟨m2⟩ := swarmV5FinalM2_A1_of_threeClear fb pre hC
  exact ⟨fb, pre, m2, hM3 η_fill P A fb pre hC m2⟩

/-- Witness-form 30-field M3_A1 sublemmas goal (existential over `(fb, pre, m2)`). -/
def SwarmV5FinalM3SublemmasWitnessHyp_A1 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))),
    ∃ (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
      (m2 : SwarmV5FinalM2_A1 fb pre),
      Nonempty (SwarmV5FinalM3Sublemmas_A1 fb pre m2)

/-- Witness-form thinned (28+2) M3_A1 sublemmas goal (existential over `(fb, pre, m2)`). -/
def SwarmV5FinalM3ThinnedWitnessHyp_A1 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))),
    ∃ (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
      (m2 : SwarmV5FinalM2_A1 fb pre)
      (t28 : SwarmV5FinalM3Thinned28_A1 fb pre m2),
      SwarmV5FinalM3DistinctPairFill fb t28.D_capA t28.D_capB ∧
      SwarmV5FinalM3SelfPairFill fb t28.D_capA t28.D_capB

/-- Reduction: witness-form 30-field M3_A1 sublemmas imply `SwarmV5FinalM3WitnessHyp_A1`. -/
theorem swarmV5FinalM3Witness_A1_of_sublemmasWitness
    (hSub : SwarmV5FinalM3SublemmasWitnessHyp_A1) :
    SwarmV5FinalM3WitnessHyp_A1 := by
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨fb, pre, m2, ⟨sub⟩⟩ := hSub η_fill P A
  exact ⟨fb, pre, m2, ⟨swarmV5FinalM3_A1_build_tubedCapsPackage sub⟩⟩

/-- Reduction: witness-form thinned (28+2) M3_A1 sublemmas imply `SwarmV5FinalM3WitnessHyp_A1`. -/
theorem swarmV5FinalM3Witness_A1_of_thinnedWitness
    (hTh : SwarmV5FinalM3ThinnedWitnessHyp_A1) :
    SwarmV5FinalM3WitnessHyp_A1 := by
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨fb, pre, m2, t28, hDist, hSelf⟩ := hTh η_fill P A
  exact ⟨fb, pre, m2, ⟨swarmV5FinalM3_A1_build_tubedCapsPackage_thinned t28 hDist hSelf⟩⟩

end M3WitnessGoalA1

#print axioms swarmV5Final_m4_A1_of_M3Witness
#print axioms swarmV5FinalM3Witness_A1_of_M3
#print axioms swarmV5FinalM3Witness_A1_of_threeClear
#print axioms swarmV5FinalM3Witness_A1_of_sublemmasWitness
#print axioms swarmV5FinalM3Witness_A1_of_thinnedWitness

end Poincare4DModern.Core
