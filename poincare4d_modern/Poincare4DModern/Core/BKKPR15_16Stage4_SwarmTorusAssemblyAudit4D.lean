import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusInterfaceAudit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusParallelLift4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusPreparation4D

/-!
# Scope of the canonical lift bridge

The reparametrized v4 packet refutes universal availability of the
*particular* lift witness consumed by the parallel torus and contraction
constructors, whenever a nonempty-index packet exists. The statement
does not refute the final torus-attachment proposition.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- The B-basis component of the lift witness is actually redundant:
the literal v4 cap-B collar already fixes its entire attaching map. -/
theorem P1APreparedStage3Output_v4.swarm_basisB_canonical
    (Qv : P1APreparedStage3Output_v4 η P)
    (k : Qv.Q.S.κ) (p : attachingRegion) :
    (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).map p =
      (Qv.Q.cornerChart k).chart.scaledEmbed
        ((swarmModelStage.toThickened.basisB swarmModelIdx0).map p) := by
  let j : PreparedCapIndex (Qv.Q.transverseSurface k) :=
    Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
  change (preparedCapBoundary (Qv.Q.transverseSurface k) j).map p = _
  rw [← (Qv.capSmooth k j).disc.agrees_boundary p, Qv.capSmooth_eq k j]
  have hp : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := by
    rw [mem_sphere_zero_iff_norm.mp p.2]
    norm_num
  rw [Qv.capB_matches_model_collar k p.1 hp, swarmModelMeridianB.agrees_boundary p]

/-- A precise counterexample to the bridge required by both
`swarmLiftParTorus` and `exists_swarm_contraction_on_v4`. -/
theorem swarm_exists_v4_without_canonical_lift
    (Qv : P1APreparedStage3Output_v4 η P) (k : Qv.Q.S.κ) :
    ∃ Qw : P1APreparedStage3Output_v4 η P,
      ¬ Nonempty (SwarmCliffordModelLiftEq Qw) := by
  obtain ⟨Qw, l, p, hp⟩ := Qv.swarm_exists_noncanonical_puncture k
  exact ⟨Qw, fun ⟨h⟩ => hp (h.puncture_framing_eq l p)⟩

/-- No unconditional witness-producing bridge on the full v4 receiver
can exist if it admits a packet with a Whitney label. -/
theorem swarm_not_universal_canonical_lift
    (Qv : P1APreparedStage3Output_v4 η P) (k : Qv.Q.S.κ) :
    ¬ (∀ Qw : P1APreparedStage3Output_v4 η P,
      Nonempty (SwarmCliffordModelLiftEq Qw)) := by
  obtain ⟨Qw, hw⟩ := swarm_exists_v4_without_canonical_lift Qv k
  exact fun h => hw (h Qw)

/-- The empty-label case of the exact torus receiver is fully discharged.
This covers only that degenerate case, not the existence of geometric pieces
for a nonempty prepared packet. -/
theorem swarm_v4_torus_empty_index
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
    (hEmpty : IsEmpty Qv.Q.S.κ) :
    let C (k : Qv.Q.S.κ) := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k
    ∃ (δ : ∀ k : Qv.Q.S.κ, (C k).Sizes)
      (B : P1ASeparatedBaseFamilies_piece Qv.Q C δ)
      (ρ : ∀ k : Qv.Q.S.κ, (B.base k).Thinning)
      (t : ∀ k : Qv.Q.S.κ, P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k))),
      let T (k : Qv.Q.S.κ) := P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)
      ∃ (A : ∀ k : Qv.Q.S.κ, Stage2BasisAttachments (T k).stage),
        Nonempty (Prop16_2GropePieceControl Qv.Q.toOG_twoRound T A) ∧
        Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound
          (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints)) := by
  obtain ⟨δ, B, ⟨ρ⟩⟩ := swarmV4_exists_separated_thinned_bases Qv
  refine ⟨δ, B, ρ, fun k => False.elim (hEmpty.false k), fun k => False.elim (hEmpty.false k), ⟨?_⟩, ⟨?_⟩⟩
  · constructor <;> intro k <;> exact False.elim (hEmpty.false k)
  · constructor <;> intro k <;> exact False.elim (hEmpty.false k)

#print axioms P1APreparedStage3Output_v4.swarm_basisB_canonical
#print axioms swarm_v4_torus_empty_index
#print axioms swarm_exists_v4_without_canonical_lift
#print axioms swarm_not_universal_canonical_lift

end Poincare4DModern.Core
