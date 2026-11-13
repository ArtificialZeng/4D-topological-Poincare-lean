# One-parent / one-child edge calibration

LEAD-CX-EDGE-CALIBRATION, 2026-11-12. Author: Codex under Claude's lead.
The original Poincare theorem remains INCOMPLETE. This scope decides or isolates one topological finite calibration; it makes no smooth or infinite-tower claim.

Let H = CoreCassonTarget.StandardCompactHandle 1 and let B_s = FiniteKinkPlumbing.Space s for s : Fin 1 → Bool. The source is literally B_s ⊕ H. For σ : Fin 1 → Bool put

p(a) = FiniteKinkActualChildren.attachMap s (fun _ => 1) 0 (FiniteCorrectedOuterMark.markingTwist σ a),
b(a) = (⟨a.1.val, sphere_subset_closedBall a.1.property⟩, a.2).

The generating relation relates Sum.inl(p(a)) and Sum.inr(b(a)), in both directions, for every a : OuterTorus 1. The space is Quot of that generating relation, with its quotient topology. No relation is defined as the kernel of a desired recognition map. The required statement is

∀ s σ, ∃ e : OneOneFilled s σ ≃ₜ H,
  ∀ a : OuterTorus 1,
    e (Quot.mk _ (Sum.inl (correctedMark s a))) = b(a).

This is pointwise on the entire CLOSED outer solid torus, including its normal rim. The source does not contain a kinky child: it contains the standard handle used to test the framing induced by replacing that child.

## Literal specialization

The tree contract uses a sigma of child handles, whereas the displayed source uses one handle. EdgeData retains the exact node arity, parent sign, child counts and child signs. Its NativeRelation is the tree relation verbatim. For OneData s σ the sigma has index Fin 1. Eliminating that singleton index gives the source B_s ⊕ H and the displayed relation. A proved quotient homeomorphism must preserve the parent pointwise. The specialization theorem will transport the calibration supplied by ZeroFramingCalibration through this homeomorphism. An equality of EdgeData includes all dependent sign/count identifications; a normalization lemma will show every node of arity one with child count one has such data. No equality of arbitrary trees is required.

## Nearest existing proved statements and exact differences

ArbitraryFinite.finitePair, finitePair_outer, exists_actual_finite_marked_pair (integration/research/parallel_codex/casson_design_realization/arbitrary_finite/FiniteMarkedPair.lean:286,309,321; also promoted under Poincare4D.Freedman.Casson.FiniteCancellation) give a marked homeomorphism of Filled s to H. Filled uses CoreFramedTubeBridge.CorrectedNext: the parent's explicit periodic tube and the child's corrected outer mark, with zero-kink children. They do not state the raw one-one quotient above. A comparison must account for both the raw-versus-explicit parent tube and the nonzero child marking twist. Replacing only the child by a standard handle is not a definitional cast of finitePair.

CoreCassonTarget.raw_attachment_on_corrected_mark (CandidateTargets.lean:111–126) proves the full equation

childInclusion (correctedMark σ a)
  = parentInclusion (attachMap s count 0 (markingTwist σ a)).

It identifies the actual raw seam. It does not identify attachMap with explicitAttachMap, supply any homeomorphism of a standard child handle, or assert that the marking twist extends over that handle.

## Twist calculation / guidance correction

The existing definition is correction σ = -2 * Σ k, (if σ k then -1 else 1). For one kink this is +2 if σ 0=true and -2 if σ 0=false. markingTwist preserves the base circle, preserves normal norms, fixes normal zero, and multiplies the normal coordinate by phase(θ)^(correction σ). Thus it is not a zero twist despite agreeing on the central circle. A proof that it extends over D²×D² must respect the attaching solid torus and the complementary boundary torus; a formal obstruction to a fibre-preserving extension is weaker than a no-go for every handle homeomorphism. Neither is silently treated as a refutation of the original calibration.

Decision and exact residual goal are appended after the frozen target and proof work. No desired recognition is an input of the target.

## Decision C: proved corrected alternative and restricted twist obstruction

The raw proposition remains frozen and unresolved in all four sign cases. No theorem of type edgeCalibrationOneOneTarget or its negation is delivered. The literal-specialization theorem is proved, including all dependent node data; a unary tree realizes each pair of signs, and target_of_all_calibrations proves that a universal ZeroFramingCalibration supplier would imply the frozen target.

The corrected statement replaces the parent leg by the actual explicit periodic tube:

p_corrected(a) = CoreFramedTubeBridge.explicitAttachMap s (fun _ => 1) 0 a.

It retains the same parent Block s, the same standard child Handle 1, the same full closed trace and the same parent corrected outer marking. In this corrected replacement test the child's corrected mark is identified with the standard child mark, so no child markingTwist remains in the parent leg. Merely deleting the twist while retaining the under-specified raw tube is NOT the proved corrected statement. At the pre-replacement kinky-child level this is the corrected explicit attachment correctedMark σ a ~ explicitAttachMap s count 0 a, not the old raw seam. If expressed using raw child marks, the corrected explicit parent leg is explicitAttachMap composed with (markingTwist σ).symm, as in the existing inverseTwistedAttachMap.

edgeCalibrationOneOneCorrected_holds proves the whole corrected quotient homeomorphism and pointwise outer-mark equation for every parent sign; quantifying the unused child sign records all four cases. The proof uses the actual previously constructed block and cap embeddings, their exact mixed intersections, coverage and full cap traces. No desired homeomorphism is supplied as a field.

oneKinkCorrection_holds and normalLoopObstruction_holds prove the exponent ±2 and its nonzero winding. diskExtensionObstruction_holds proves there is no continuous map from the base disk into the punctured normal disk with the prescribed twisted positive parallel as boundary. This obstructs the simple normal-component/no-normal-zero extension route. It does not exclude a general homeomorphism of the whole standard handle, nor an ambient change on the parent, and therefore is NOT a proof of (B).

The exact remaining main goal is edgeCalibrationOneOneTarget, unchanged. A sufficient, stronger comparison goal for any fixed s,σ is RawCorrectedComparison s σ (defined in EdgeCalibrationPartialTarget): a homeomorphism from the raw quotient to the corrected quotient fixing the entire parent pointwise. rawFromComparison_holds proves this would imply Calibrated s σ. Existence of that comparison is unproved. A refutation instead needs an invariant of the actual raw filled marked pair, not only the child twist's winding.

For row 8 the raw carrier is not certified or refuted by this packet. The corrected explicit carrier passes this finite one-one test, so it is a proved finite baseline for a revised contract. General model correspondence, smoothness, arbitrary-node calibrations and infinite geometry remain separate work.
