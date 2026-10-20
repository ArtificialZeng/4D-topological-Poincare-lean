# Author-compiled controlled paths in the original physical ends

Status: AUTHOR_VERIFIED; frozen mathematics, no independent acceptance claimed. Scope is only `research/git_codex/actual_controlled_end_component_paths/`. No Git/index/Engine or outside-source writes; no unchanged dependency builds.

## Exact result

`Poincare4D.ActualControlledEndComponentPaths.exists_original_controlled_end_component_paths` takes only the SAME `R : OriginalRealization U`, under the original ambient assumptions `[TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]`, and internally produces `j : ℕ → ℕ` with `j 0 = 0`, `StrictMono j`, and `∀m, ∃n, m < j n`.

For every n, if `bottom U p ∈ retainedSet R (j (n+1))` and `bottom U q` belongs to that SAME next ambient retained component, it produces

```lean
JoinedIn {z:P | bottom (U:Set P) z ∈ retainedSet R (j n)} p q
```

The terminal simultaneously gives the identical genuine top-end statement on the original subtype `U`. A `JoinedIn` is an actual continuous path with its entire image in the displayed literal physical-end preimage.

Two intermediate theorems `original_controlled_bottom_joinedIn` and `original_controlled_top_joinedIn` accept an explicit original `StepControl K L` and a retained-tail subset of `Lᶜ`. These are intermediate consumers, not additional inputs to the terminal. No desired path or retraction-preservation assumption occurs in the terminal.

## Construction and semantic boundary

The proof calls `exists_original_controlled_closed_tail_exhaustion R` once and retains its SAME j,F,T. Its ALL FIVE original controls are provided internally; this consumer uses the bottom/top whole-time avoidance clauses at time 1. The literal identities `T n = retainedSet R (j n) = (interior (F n))ᶜ` turn next-stage membership into actual exclusion from `interior (F (n+1))`, and the actual time-one deformation identities turn avoidance into previous-stage physical-end membership.

`original_retained_component_joinedIn` provides an actual path inside the SAME ambient retained component. `JoinedIn.map` applies the original continuous `R.bottom_retraction` / `R.top_retraction`. The exact original `R.bottom_retracts` / `R.top_retracts` identities preserve both endpoints. The whole component maps into the previous physical end using the original control; the proof does not assume same-stage retraction preservation or replace the retained tail by an unrelated open tail.

This closes the paper printed441 `r₁(γ)` / `r₂(γ)` protected-path supplier. It proves no embedded or regular arc, disjointness of paths, normal tube, relative (5,4) handle exchange, same-stage π₀ injectivity, frontier collar replacement, DET, cancellation or product theorem. The next genuine geometry remains producing suitable regular embedded boundary arcs/handle neighborhoods and exact relative pair exchange, owned separately by root.

## Exact provenance

- Root actual component-path commit: `149b55cafac1d00c713d17c481731062cb804b28`, source `../instant_push_path_components/source/ActualRetainedComponentPaths.lean`, with inherited `InstantPushPathComponents`.
- Original controlled CLOSED-tail exhaustion: `f05fec679c182b0bad7c9620b3b82d37abcc032b`, source `../actual_controlled_closed_tail_exhaustion/ActualControlledClosedTailExhaustion.lean`.
- Environment starts with own objects and that controlled-exhaustion object bank, then the current root actual path environment, adding only missing inherited paths from the controlled-exhaustion environment. No dependency was rebuilt.
- Current mathematical source SHA256: `8dbf787c5457d64768cfa2e8d1707c50f535846b73310fedd6e42d6ca7be7428`.

## Actual kernel and all-owned audit

Official tool: `Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`.

`python3 build.py ActualControlledEndComponentPaths Audit` completed with:

- `build/ActualControlledEndComponentPaths-002.json`: exit 0; UTC 2026-10-20T13:23:09.739387+00:00 to 2026-10-20T13:23:17.824359+00:00; **empty** log; current source stable.
- `build/Audit-001.json`: exit 0; UTC 2026-10-20T13:23:17.825293+00:00 to 2026-10-20T13:23:25.437019+00:00; all **3** module-owned declarations discovered automatically, including private/generated if any; each transitive axiom set exactly `propext`, `Classical.choice`, `Quot.sound`. The audit rejects owned axioms, unsafe, partial and implementedBy declarations. There were no owned generated/private declarations.

The earlier `ActualControlledEndComponentPaths-001` is retained as a truthful historical failed attempt: two local `simpa` endpoint rewrites did not fire. The only mathematical source repair used the actual typed `map_one_left` equality with `congrArg`, matching the existing original-control proof. That failed receipt binds its own historical source hash and is not represented as a successful/current-source verification.

All successful receipt source/environment/log/object hashes are checked against the frozen files. Source manifest separately lists exact directly imported source/object bindings. Objects are local caches excluded from the host file list; `.gitignore` is also excluded from the host list.
