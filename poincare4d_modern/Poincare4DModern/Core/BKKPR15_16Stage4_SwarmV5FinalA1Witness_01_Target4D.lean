import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalA1_05_UncondBaseM1M2AndM4Bridge4D

/-!
# Witness-Form Frontier #2 Target on Frozen Amendment **A1** (`SwarmV5FinalA1Witness_01_Target4D`)

Implements `coord_lead/W2/CLAUDE_LEAD_MSG_08.md` §3 Step 1 without modifying any frozen file or
adding any field to `SwarmV5FinalM2_A1`:
- `SwarmV5FinalM3WitnessHyp_A1`: existential witness-form M3 target matching our unconditional
  existential `BASE + M1 + M2_A1` theorem `swarmV5Final_exists_base_m1_and_m2_A1` (Claude-gated,
  `visited=60,706`), so M3 lemmas may freely use `SwarmV5FinalM1ThreeClear fb pre` and any extra
  properties exported from strengthened existential `m2` constructions (without changing `M2_A1`).
- `swarmV5Final_p1a_of_m3Witness_A1 : SwarmV5FinalM3WitnessHyp_A1 → P1AWhitneyCompletionHyp_v5_canon`
- `swarmV5Final_m3Witness_A1_of_univ : SwarmV5FinalM3Hyp_A1 → SwarmV5FinalM3WitnessHyp_A1`
- `swarmV5Final_m3Witness_A1_of_extra`: generic helper allowing M3 proofs to assume any extra
  predicate `Extra fb pre m2` discharged by a strengthened existential M2 theorem.

All declarations depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- **Witness-Form M3 Target on Frozen Amendment A1 (`SwarmV5FinalM3WitnessHyp_A1`)**:
Strictly weaker than universal `SwarmV5FinalM3Hyp_A1`; requires constructing `SwarmV5TubedCapsPackage m2.S3'`
only for an exhibited `(fb, pre, m2)` triple rather than all triples. -/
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

/-- Direct bridge from witness-form `SwarmV5FinalM3WitnessHyp_A1` to literal
`P1AWhitneyCompletionHyp_v5_canon` via `swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps`. -/
theorem swarmV5Final_p1a_of_m3Witness_A1
    (hW : SwarmV5FinalM3WitnessHyp_A1) :
    P1AWhitneyCompletionHyp_v5_canon := by
  apply swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨fb, pre, m2, ⟨caps⟩⟩ := hW η_fill P A
  exact ⟨m2.S3', fb.B.hcoreF, fun i => by
    change (fb.B.S3.S.G' i).core = _
    rw [fb.B.hG_eq], ⟨caps⟩⟩

/-- Universal `SwarmV5FinalM3Hyp_A1` implies witness-form `SwarmV5FinalM3WitnessHyp_A1`,
via the unconditional Claude-gated theorem `swarmV5Final_exists_base_m1_and_m2_A1`. -/
theorem swarmV5Final_m3Witness_A1_of_univ
    (hM3 : SwarmV5FinalM3Hyp_A1) :
    SwarmV5FinalM3WitnessHyp_A1 := by
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨fb, pre, ⟨m2⟩⟩ := swarmV5Final_exists_base_m1_and_m2_A1 η_fill P A
  exact ⟨fb, pre, m2, hM3 η_fill P A fb pre m2⟩

/-- Witness-form builder parameterized by any extra property `Extra fb pre m2` exported
by a strengthened existential M2 theorem (leaving `SwarmV5FinalM2_A1` frozen and untouched). -/
theorem swarmV5Final_m3Witness_A1_of_extra
    (Extra : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
      {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
      (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb),
      SwarmV5FinalM2_A1 fb pre → Prop)
    (hEx : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
      (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))),
      ∃ (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
        (m2 : SwarmV5FinalM2_A1 fb pre), Extra η_fill fb pre m2)
    (hM3 : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
      (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
      (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
      (m2 : SwarmV5FinalM2_A1 fb pre),
      Extra η_fill fb pre m2 → Nonempty (SwarmV5TubedCapsPackage m2.S3')) :
    SwarmV5FinalM3WitnessHyp_A1 := by
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨fb, pre, m2, hE⟩ := hEx η_fill P A
  exact ⟨fb, pre, m2, hM3 η_fill P A fb pre m2 hE⟩

#print axioms swarmV5Final_p1a_of_m3Witness_A1
#print axioms swarmV5Final_m3Witness_A1_of_univ
#print axioms swarmV5Final_m3Witness_A1_of_extra

end Poincare4DModern.Core
