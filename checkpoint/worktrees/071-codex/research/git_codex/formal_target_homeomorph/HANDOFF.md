# CX-FORMAL-TARGET-HOMEOMORPH: final target square

Proof commit `e41de281a7912f2af350cce8444983bff6360735`; earlier formal transport proof `4182a97f7381722d39eb51324fc470fd25bd4642`. Author Codex. Actual regular-germ producer DS051 by DeepSeek: `24a8b91e8e12d3fd25c3b1a7cd119d5f1c52f0f2` (consumed unchanged author object).

## Completed original objects

`import TargetDifferential` exposes:

- `LashofRegularTargetHomeomorph.targetIso e X`: actual regular simplicial isomorphism induced by DS051 target postcomposition, with both inverse equalities.
- `LashofRegularTargetHomeomorph.restriction_targetIso e hXK`: exact regular restriction naturality.
- `LashofFormalTargetHomeomorph.targetIso e X`: actual formal simplicial isomorphism, already delivered in the first block.
- `LashofFormalTargetHomeomorph.regularDifferential_targetGerm e f`: actual microbundle differential of the target-transported original regular germ equals target transport of its actual differential.
- `LashofFormalTargetHomeomorph.differential_square e X`:

```lean
differential (E := E) M Q X ≫
  (LashofFormalTargetHomeomorph.targetIso e X).hom =
  (LashofRegularTargetHomeomorph.targetIso e X).hom ≫
    differential (E := E) M Q' X
```

Here E, M, X are literally unchanged; Q and Q' share a universe (all concrete application types are Type 0). Topological/ChartedSpace hypotheses and metrizable original M are those of the original differential. No assumed target equivalence, differential square, smooth derivative, or additional geometric input is present. The original regular-family domain and whole uniform germ witnesses are preserved. The formal physical tangent target is e×e. The differential comparison uses the intersection of the two separately constructed actual sources, then the two original physical-point evaluations.

## Validation and consumer

Only the two new consumers were compiled: official Lean 4.35.0, both exit 0 on first attempt, no warnings. All 5 new public declarations were queried for axioms: only propext, Classical.choice, Quot.sound. First-stage 15-query evidence is preserved separately; total task is 20 public declarations. Exact commands, source digests, logs and producer commit are in `target-square-author-verification.json`. This is author evidence, not independent mathematical review.

The assigned task is complete. Root's separate `chart_handle_comparison` can now consume these actual isomorphisms together with separately owned model independence and source-chart transport. No further shared task is claimed or modified. This packet does not prove global smoothing, Casson standardness, DET, or the final Poincaré theorem.
