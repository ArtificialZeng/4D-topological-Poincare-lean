# Explicit conditional recognition reduction

**Author fresh FINAL PASS; root independent FINAL PASS is separate.** This result is a conditional reduction and is not a completed proof of the original four-dimensional topological Poincaré statement.

## Exact result

`RecognitionReduction.lean` has four public declarations in namespace `Poincare4D.RecognitionReduction`:

1. `punctureChartedSpace`: a definition producing the actual charted-space structure on the open puncture. It is instance-reducible but is not a globally registered instance. The consumer installs the value locally.
2. `CofinalConnectedComplements`: the exact explicit predicate `∀K, IsCompact K → ∃L, IsCompact L ∧ K⊆L ∧ IsConnected Lᶜ`. No abstract end-space identification is claimed by its definition.
3. `cofinalConnectedComplements_puncture`: this condition is proved under the original M hypotheses, directly from canonical `exists_compact_superset_simplyConnected_compl` and `hsc.isPathConnected.isConnected`.
4. `poincare_4d_topological_of_recognition`: a genuinely proved implication whose **recognition theorem is an explicit function argument**. This argument applies to Hausdorff, second-countable, charted, contractible four-manifolds with canonical simple connectivity at infinity and the exact cofinal connected-complement predicate. The application to the puncture derives every one of these facts from the original M hypotheses, then uses the existing one-point compactification endpoint.

For M itself the hypotheses remain exactly `TopologicalSpace M`, `T2Space M`, `ChartedSpace Euclidean4 M`, and `h:M≃ₕSphere4`. Compactness, second countability, the local puncture atlas, contractibility, SCI, and the cofinal complement condition are derived; none is added as an original-M field. The recognition function is plainly an additional antecedent of the conditional theorem, not an asserted new theorem or logical primitive.

## Provenance and validation

The Claude advisory files `research/claude_guidance/CriticalPath.lean` and `GUIDANCE.md` were read and their hashes recorded. Neither file is imported. The advisory file's deliberately incomplete recognition/Brown/engulfing declarations are not proof dependencies of this batch. No historical advisory source was modified.

Frozen source SHA256: `922373f932d63a1edeb5268ae0c4046c3deee0e84b54ab230f3e574c521f625f`.

Official Lean 4.35.0 author validation: one fresh complete source has empty diagnostics; all four public declarations are checked by `#print axioms`; only `propext`, `Classical.choice`, and `Quot.sound` occur. The exact author header/configuration counts and before/after equality are recorded in `evidence/verification.json`. Forbidden source tokens and unresolved imports are zero; the source freeze matches. The checker removes the old object directory before compiling. Reproduce with `python3 research/recognition_reduction/verify.py`.

The root separately reports independent fresh FINAL PASS for the same frozen source and all four queries; see `research/recognition_reduction_peer_review/REPORT.md` and its own evidence. Author objects are not described as peer objects.

## Handoff state

No canonical, controlled reference, configuration, previous frozen proof, or existing ZIP was changed. The canonical mainline remains the parent's unchanged 527-module baseline; this batch is a separately verified research result. No author compiler remains live. The supplied recognition theorem itself is still unproved and is the explicit outstanding input. This batch does not implement Brown monotone union, nested engulfing, proper recognition, or a complete Casson-handle/4D conclusion.
