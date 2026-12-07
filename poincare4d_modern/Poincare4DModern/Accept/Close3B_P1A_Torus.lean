import Poincare4DModern.Core.BKKPR15_16_Close3B_NormalizedPatch
import Poincare4DModern.Core.BKKPR15_16_Close3B_EmbeddedCaps
import Poincare4DModern.Core.BKKPR15_16_Close3B_LocalControl
import Poincare4DModern.Core.BKKPR15_16_Close3B_FullHandleAudit

/-!
# Close3B: checked local geometry and remaining obligations

The universal crossPrepared statement is still open. This module does
not declare the requested unconditional acceptance theorem.

Completed:
* Literal private-hit room, then the actual normalization used in the
  selected first stage; the whole normalized product patch is in its
  separated neighborhood and avoids every prescribed full collar.
* Actual height-two attachments from separated embedded basis caps,
  retaining the full framed seams and with empty top-cap double-point
  sets.
* Exact Prop16_2 piece control for replacements supported in disjoint
  full Whitney handle images with open caps in the handle interiors.
* All existential clauses of the actual receiver when the Whitney index
  type is empty.

The full-handle local replacement method does not extend to general Q:
positive thinning fixes the zero section on deleted points as well.
If simultaneous full-handle injectivity and separation hold, then
every Q.whitneyBad is empty (see close3b_no_bad_of_separated_full_handles).
This is an exact obstruction to that method, not a counterexample to
crossPrepared, which requires only separated retained bases and permits
the torus pieces to leave the deleted cylinders.

Remaining geometric obligations for nonempty, general Q:
1. Construct regular punctured-torus maps for every deleted Whitney
   point with the prescribed full seam, the exact base intersection,
   and an open seam neighborhood. The available separated base theorem
   does not supply any such extension across an intersecting hole.
   In particular, Q.CrossGeneric is only a cross-label condition;
   self-point finiteness does not assert self-transversality.
2. Choose actual upper-stage attachments on those new A/B seams and
   separate their bodies and open caps across the whole family. The
   original Q.transverse_cap_smooth witnesses do not assert injective
   full cap framings; Q.final_cap_whitney_clear only avoids old Whitney
   cores, not the future body carriers. The embedded-cap upgrade here
   cannot be applied by dropping its explicit geometric hypotheses.
3. Close a regular, exactly product-framed dual sphere on the selected
   final grope with all offpatch, higher-stage, cap, foreign-body and
   full-collar clearances and the union size bound. Q.contraction_unique_hit
   gives a unique transverse core hit, but does not itself identify the
   contraction framing with the normalized product patch or guarantee
   closure clearance from the new grope.

These are missing geometric constructions, not a proof that the
contract is false. No change to the prepared receiver or to hP1A_v3
is made. No implication closing the first pillar is claimed.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Accept

open Set Metric Topology Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

/-- The actual crossPrepared receiver, restricted only to inputs with
an empty Whitney index type. This is not the universal target. -/
theorem close3b_crossPrepared_empty_index
    (Q : P1APreparedStage3Output_piece η P)
    (hCross : Q.CrossGeneric) (hAway : Q.BadCentral)
    (hEmpty : IsEmpty Q.S.κ) :
    let C (k : Q.S.κ) := Q.choosePunctures hCross hAway k
    ∃ (δ : ∀ k : Q.S.κ, (C k).Sizes)
      (B : P1ASeparatedBaseFamilies_piece Q C δ)
      (ρ : ∀ k : Q.S.κ, (B.base k).Thinning)
      (t : ∀ k : Q.S.κ, P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k))),
      let T (k : Q.S.κ) := P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)
      ∃ (A : ∀ k : Q.S.κ, Stage2BasisAttachments (T k).stage),
        Nonempty (Prop16_2GropePieceControl Q.toOG T A) ∧
        Nonempty (P1AStage4FreshDualData Q.toOG
          (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints)) := by
  classical
  let C (k : Q.S.κ) := Q.choosePunctures hCross hAway k
  let δ (k : Q.S.κ) : (C k).Sizes := False.elim (hEmpty.false k)
  obtain ⟨B⟩ := Q.nonempty_separatedBaseFamilies hCross hAway δ
  let ρ (k : Q.S.κ) : (B.base k).Thinning := False.elim (hEmpty.false k)
  refine ⟨δ,B,ρ,fun k => False.elim (hEmpty.false k),fun k => False.elim (hEmpty.false k),⟨?_⟩,⟨?_⟩⟩
  · constructor <;> intro k <;> exact False.elim (hEmpty.false k)
  · constructor <;> intro k <;> exact False.elim (hEmpty.false k)

#print axioms close3b_crossPrepared_empty_index
#print axioms close3b_normalized_private_patch
#print axioms close3b_stage2_of_embedded_basis_caps
#print axioms close3b_pieceControl_of_local_support
#print axioms close3b_no_bad_of_separated_full_handles

end Poincare4DModern.Accept
