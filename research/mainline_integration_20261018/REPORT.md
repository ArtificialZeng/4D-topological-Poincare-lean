# Formal mainline integration: actual proper equivalence, cobordism, smoothing reduction

Completed: 29 previously independently reviewed mathematical modules (3,267 source lines) now live under `stable435/formal/Poincare4D/Freedman/Proper/` and `Smoothing/`. The existing main entry `Poincare4D.lean` imports `Poincare4D.Freedman.ConditionalReduction`. The canonical mathematical file count is 557 including the new aggregator; this is integration, not 30 new mathematical results.

All proof bodies, declarations and hypotheses are byte-identical to the independently reviewed originals after reversing import-path substitution. The 24 proper-recognition/cobordism sources and five smoothing sources have the same 319 compiled declarations. All 527 pre-existing mathematical sources are unchanged. Only the main umbrella acquired one import line. Originals and prior review evidence are untouched. `promotion.json` maps every original path and hash to its promoted path and hash.

The integrated endpoint remains `PunctureSmoothing.poincare_of_actual_tangent_inputs_and_bare_proper_product`. It requires three explicit deep inputs: tangent-germ triviality, noncompact rank-four smoothing from that triviality, and the proper-product theorem for the actual capped cobordism. No unconditional Poincare claim is present.

## Verification

1. A separate empty object overlay freshly compiled all 29 complete promoted sources, the new aggregator and the actual main entry under official Lean 4.35.0. All 31 source logs were empty. No short research module or research object was available as fallback.
2. The resulting main import closure was checked for all 13,150 constants defined in canonical modules, including private/generated constants. Only `propext`, `Classical.choice`, and `Quot.sound` occur. This is a complete declaration audit of the imported canonical library, not a fresh rebuild of all older dependencies.
3. The ordinary default `lake build` from `stable435/formal`, with no research LEAN_PATH, completed successfully (5,362 jobs). Existing dependency caches were reused. Lake emitted legacy-to-module-system import advisories for the promoted legacy-format files; no mathematical error or sorry warning occurred. These advisories are not suppressed or represented as zero diagnostics.

The first promotion script stopped on a byte-equivalence check after its whitespace regex consumed a blank line. The four partial copies and failure record are retained under `failed-promotion-whitespace/`. The regex was corrected and the promotion was rerun from the unchanged originals. No proof repair was needed.

## Consequence for the latest outside audit

The integration-debt criticism was actionable and has been addressed for PHE, the actual W chain, and S's conditional reduction. This does not increase the number of discharged deep theorem inputs.

Two keyword-based conclusions need correction. `research/parallel_codex/countable_sphere_shrinking/CountableSphereShrinking.lean` already proves the finite-large-fiber-countability to flat-cell/shrinking interface; the actual design, beta map and geometric nullity remain unproved. Also Freedman printed p.420 footnote14 explicitly permits avoiding logical dependence on the torus trick. Absence of that named lemma does not establish a mandatory gap on every route.

For S, the actual source is Kirby–Siebenmann Annex C printed p.315 Theorem4.4, expressly including open four-manifolds and attributing that case to Lashof. A claim that this existence theorem necessarily depends on Freedman section8 is not supported by that earlier source. This does not make its Lean formalization easy or completed. Primary text and independent source review remain under `puncture_smoothing_foundation` and its peer-review directory.

External audit percentages are heuristic workload estimates. This integration record does not adopt them as measured completion probabilities.
