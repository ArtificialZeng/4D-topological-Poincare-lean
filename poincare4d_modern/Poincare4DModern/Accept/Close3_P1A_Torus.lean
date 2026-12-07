import Poincare4DModern.Core.BKKPR15_16_Close3_BaseCriterion
import Poincare4DModern.Core.BKKPR15_16_Close3_LocalBandExample

/-!
# Close3: fixed-profile obstruction audit (target remains open)

The requested universal `P1AStage4TorusAttachments_piece` is NOT proved
in this module. These are acceptance statements for the exact obstruction
and the base-only separation criterion, not substitutes for the requested
positive theorem.

For each complete prepared input Q and its canonical puncture choice C,
the minimal carrier at index k consists of original framed points (u,v)
outside the maximum-radius holes and satisfying

  ‖v‖ ≤ thinNormalScale 0 (2 * Q.bandStart k) (2 * ‖u‖).

It lies in every allowed positive-width base and hence in every resulting
grope body. Pairwise disjointness of these minimal carriers is equivalent
to the existence of pairwise-disjoint *retained bases* on the literal
fixed profile (choosing maximum punctures and sufficiently small widths).
Any collision in them on a complete Q would disprove the frozen target.

The local model proves that per-chart regularity/injectivity, disjoint
cores, and clearance of full foreign collars do not by themselves
prevent a fixed-band collision. It does NOT construct a complete Q,
so the universal proposition has not been refuted either.

A documented repair already exists in the stable
`P1AStage4TorusAttachments_crossPrepared` interface: the producer can
choose a new effective band threshold above Q.bandStart and below 1/2.
This resolves the fixed-base issue, not the remaining torus, upper-stage,
and dual construction. No frozen contract is modified here.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Accept

open Set Metric Topology Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- A literal-input witness of unavoidable overlap is a refutation
certificate for the exact requested proposition. -/
theorem close3_p1a_stage4TorusAttachments_obstruction
    (Q : P1APreparedStage3Output_piece η_fill P)
    (hCross : Q.CrossGeneric) (hAway : Q.BadCentral)
    {k l : Q.S.κ} (hkl : k ≠ l)
    (hcollision : ((Q.choosePunctures hCross hAway k).close3ForcedBase ∩
      (Q.choosePunctures hCross hAway l).close3ForcedBase).Nonempty) :
    ¬ P1AStage4TorusAttachments_piece :=
  close3_not_piece_of_forcedBase_collision Q hCross hAway hkl hcollision

/-- The exact fixed-profile retained-base existence criterion. This does
not establish the torus or upper-stage existence clauses. -/
theorem close3_p1a_fixedBase_separation_iff
    (Q : P1APreparedStage3Output_piece η_fill P)
    (C : ∀ k : Q.S.κ, P1APunctureChoice_piece Q k) :
    (∃ (δ : ∀ k, (C k).Sizes)
      (ρ : ∀ k, ((C k).baseFamily (δ k)).Thinning),
      Pairwise (fun k l => Disjoint
        (((C k).baseFamily (δ k)).F (ρ k) '' (handleToEuc4 '' {p : StandardHandle |
          ∀ j, (δ k).1 j ≤ ‖(p.1:Euc2)-(C k).u j‖}))
        (((C l).baseFamily (δ l)).F (ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ∀ j, (δ l).1 j ≤ ‖(p.1:Euc2)-(C l).u j‖})))) ↔
    Pairwise (fun k l => Disjoint (C k).close3ForcedBase (C l).close3ForcedBase) :=
  close3_fixedBase_pairwise_iff Q C

/-- Exact local model: regular injective charts, disjoint cores, clear
foreign collars, but an unavoidable overlap at the fixed band.
The puncture parameters here are local model parameters, not the
classical puncture choice of a complete prepared input. -/
theorem close3_p1a_local_band_obstruction :
    (∀ c, Injective (close3LocalChart c) ∧ ContDiff ℝ ∞ (close3LocalChart c) ∧
      ∀ z, Bijective (fderiv ℝ (close3LocalChart c) z)) ∧
    Disjoint (close3LocalChart 0 '' close3LocalCore)
      (close3LocalChart close3LocalShift '' close3LocalCore) ∧
    (Disjoint (close3LocalChart 0 '' close3LocalHandle)
      (close3LocalChart close3LocalShift '' close3LocalCollar) ∧
    Disjoint (close3LocalChart close3LocalShift '' close3LocalHandle)
      (close3LocalChart 0 '' close3LocalCollar)) ∧
    (∃ p q : StandardHandle,
      (1/16:ℝ) < ‖(p.1:Euc2)‖ ∧ (1/16:ℝ) < ‖(q.1:Euc2)‖ ∧
      (∀ ρ, preparedThinMap ρ (1/4) (handleToEuc4 p) = handleToEuc4 p) ∧
      (∀ ρ, preparedThinMap ρ (1/4) (handleToEuc4 q) = handleToEuc4 q) ∧
      close3LocalChart 0 (p.1.1,p.2.1) =
        close3LocalChart close3LocalShift (q.1.1,q.2.1)) :=
  ⟨fun c => ⟨close3LocalChart_injective c, close3LocalChart_smooth c,
    close3LocalChart_regular c⟩, close3Local_core_disjoint,
    close3Local_both_foreign_clear, close3Local_fixed_overlap⟩

#print axioms close3_p1a_stage4TorusAttachments_obstruction
#print axioms close3_p1a_fixedBase_separation_iff
#print axioms close3_p1a_local_band_obstruction

end Poincare4DModern.Accept
