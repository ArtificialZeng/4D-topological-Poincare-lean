# CX-EMPTY-SPATIAL-FORMAL-INITIALIZATION

Proof commit: `3bfc2392` on `agent/codex`. Author: Codex `claude_next_geometry`.

## Exact delivered interface

Import `EmptySpatialInitialization`. Invoke
`LashofEmptySpatialInitialization.exists_empty_spatial_initialization φ`
for the original global `φ : FormalRepresentative (E := Euclidean4) (Parameter ⦋0⦌) M Euclidean4 univ`.

The result is `∃ f₀ H₀, f₀.domain = ⊥ ∧ H₀.domain = ⊥ ∧ h₀ ∧ h₁`, with exactly the point-parameter start/end germ equations of the original finite extension:

- `h₀`: `germ (H₀.reparam (const _ 0)) = germ (regularDifferentialRepresentative f₀)`;
- `h₁`: `germ (H₀.reparam (const _ 1)) = germ (restrictRepresentative (empty_subset univ) φ)`.

`H₀` is a genuine ambient tangent bundle-map representative on all of `unitInterval`. Its spatial domain is empty. No parameter space is replaced by an empty space; no global regular family is assumed.

## Consumer and evidence

Actual original E4 application is compiled in `ActualConsumer.lean`. Both invocations exit 0 with no warning/error. Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Six owned declarations queried; all use only `propext`, `Classical.choice`, `Quot.sound`. Exact commands, source hashes and outputs: `verification.json`, `evidence/1792414740730487000-EmptySpatialInitialization.*`, `evidence/1792414799687609000-ActualConsumer.*`.

Usable object: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/empty_spatial_formal_initialization/objects/EmptySpatialInitialization.olean`. Prepend this objects directory to the existing finite-extension/outer-iteration environment. Producer dependencies were reused without rebuilding or changing them.

## Remaining

Root supplies the actual shifted compact exhaustion and continues its nonempty finite extension and controlled infinite iteration. This elementary zero-stage result does not close S2, smoothing, Casson/DET, or the original Poincaré theorem. No other agent's source, task state, or worktree was changed.
