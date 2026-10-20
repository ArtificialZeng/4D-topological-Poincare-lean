# CX-ACTUAL-OPPOSITE-PHYSICAL-PAIR-ATLAS

Owner: internal Codex proof author, formerly the independent reviewer of the earlier finite-collaring milestone. The new mathematics requires a different independent reviewer; the author will not self-accept it.

Write scope: this directory only. Existing sources and reports are read-only. No Git, Engine, UI, dependency rebuild, or changes to DS158 are authorized by this task.

## Exact target

For ANY already selected `F : CofinalFamily R` and original `n : ℕ`, define the opposite side by the existing DS158 `oppositePhysicalTail F n = closure ((physicalTail F (n+1))ᶜ)`. Produce a complete relative frontier pair atlas with the SAME model types as `ActualFullPhysicalFrontierAtlas.exists_actual_physical_frontier_pair_atlas`:

- away from both physical ends, model `ℝ × (Fin 4 → ℝ)`, opposite-side membership iff first normal ≤ 0, both end ranges avoided;
- at the bottom, model `((ℝ × (Fin 3 → ℝ)) × Ici (0:ℝ))`, opposite-side membership iff first normal ≤ 0, literal bottom iff the UNCHANGED physical halfline coordinate is zero, top avoided;
- at the top, the same model, literal top zero-clock iff, bottom avoided.

The atlas covers all points of the actual opposite frontier. The actual supplier is instantiated with exactly `D=F.stage(n+1)` and `Q=physicalRefinement D`; it does not choose a new F/Q/exhaustion or change the tail. DS158 alone supplies the equality of actual frontiers and its compact/regular-closed facts; this scope will not duplicate those proofs.

## Proof and validation checkpoints

1. Generic local CP: from an actual `φ : OpenPartialHomeomorph (ℝ×Y) W` whose original side is normal≤0 on its whole source, use the already proved `LocalCutFrontierSlices.mem_interior_iff` and `closure_compl` to identify the closure of the complement as normal≥0. Precompose by a genuine homeomorphism negating only the first real normal. Prove the boundary-parenthesized version while preserving all other coordinates.
2. Actual CP: transport DS158 opposite-frontier membership to the original physical frontier, invoke the compiled original complete atlas on the SAME D/Q, and use the generic sign-reversed charts in each of the three branches.
3. Official Lean4.35.0 author compilation of each actual source and ONE final all-owned transitive axiom/safety audit; freeze exact source/receipt/provenance evidence in this scope. Existing tested dependency objects are reused.

## Nonclaims

This packet constructs relative charts for the actual opposite closed side. It does not yet construct its global outside collar, a two-sided ambient collar, ambient extension, smoothing/rounding, relative exchange, Whitney/DET, a proper product, or the original Freedman/Poincaré theorem.
