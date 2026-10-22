# Independent review: actual boundary-section extension obstruction

**Scoped PASS.** The current proof establishes the exact previously frozen `boundaryExtensionObstructionTarget`: an independently prescribed nonzero continuous section of the actual normal quotient along the supplied disk boundary extends nonvanishingly over the original source **if and only if** its coordinates in the supplied global real-linear trivialization are nullhomotopic in the punctured complex plane. No material defect was found. This accepts an obstruction criterion; it does not construct the canonical Whitney section or prove that its obstruction vanishes.

The mathematical author is root. This independent review writes only `REPORT.md` and `REVIEW.json` in `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_boundary_extension_milestone_review`. It performs no Lean compilation, dependency rebuild, Git operation, new model/agent launch, or edit to the mathematical author's scope.

## Exact frozen input and topology

The original [frozen specification](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_whitney_boundary_framing_spec/source/WhitneyBoundaryFrameTarget.lean:104), SHA256 `962ef69f62c8ce5ed401f71178fea7bb05b1b195c5646df72645a6e56a90a465`, is unchanged. The new [raw target](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_whitney_boundary_extension_obstruction/source/BoundaryExtensionTarget.lean:12) references that same definition under the original ambient records; its current frozen hash is `75675e3cadd3fb1b86985bc9afc90106065469a86c2b1e9fc4d44ab4fcfb120c`. The exact and expanded consumers compile against this definition. The final unused-T2 omission removes a harmless unnecessary section assumption; it does not insert an immersion or smoothness premise for `d`.

The actual fibre is literally `TangentSpace JFour (d z) / range(mfderiv IPlane JFour d z)`. `NormalTotal d K` is the actual dependent total space over the original `K`; its inherited topology is **coinduced from the native quotient of the actual pullback tangent bundle**, fixed before local atlas construction. The proof neither installs a convenient product topology nor replaces the fibre by an unrelated copy of the plane.

The supplied `e` is a genuine `Bundle.Trivialization` for that total-space topology, with `e.baseSet=univ` and `e.IsLinear ℝ`. It is explicitly an input in the original frozen criterion. `ActualBoundarySection` is separately prescribed and carries its original values, continuity into the actual total space, and nonzero law. It is never selected from a free global frame. No nullhomotopy, winding-zero statement, relative frame, or desired extension is added as a raw premise.

The algebraic lemma needs no additional smoothness or injective-derivative assumption on `d`: once the given true linear trivialization exists, the extension argument uses its algebra and topology. This is a legitimate scope generality, rather than a new proof of the existence of that trivialization for arbitrary maps.

## Nonzero coordinates and absence of a hidden bundle assumption

[The nonzero-coordinate helper](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_whitney_boundary_extension_obstruction/source/BoundaryExtension.lean:19) uses `e.linearEquivAt ℝ z hz`, which is a genuine real-linear equivalence constructed from the trivialization and its `IsLinear` mixin. It detects zero by linear zero preservation and injectivity. The mathlib definition and inverse formula inspected for this review require no separate `FiberBundle` or `VectorBundle` instance.

[Coordinate continuity](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_whitney_boundary_extension_obstruction/source/BoundaryExtension.lean:28) follows from the continuity of the actual section and `e.continuousOn`, since the global base-set equality puts every value in `e.source`. Conversely `e.continuousOn_symm` is inverse continuity in that same actual total topology. The proof correctly uses this ordinary trivialization inverse, rather than invoking a continuous-linear-equivalence API with an unproved ambient fibre-bundle instance.

## Necessity and sufficiency

In the [necessity direction](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_whitney_boundary_extension_obstruction/source/BoundaryExtension.lean:52), an actual extension `τ` supplies coordinates over all of `K`. Composition with `E.symm : ClosedDisk→K` produces a continuous map from the genuine unit closed disk into `{z:ℂ // z≠0}`. The boundary equation for `τ` identifies its restriction with the coordinates of the originally prescribed `σ`. The actual proved supplier `nullhomotopic_of_exists_continuous_closedBall`, with radius `1≥0`, yields the required nullhomotopy. The proof does not use contractibility of the unpunctured plane to bypass nonvanishing.

In the [sufficiency direction](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_whitney_boundary_extension_obstruction/source/BoundaryExtension.lean:65), the RHS nullhomotopy is passed to the genuine supplier `exists_continuous_closedBall_of_nullhomotopic`. This produces a continuous disk map `u` into the punctured plane; it is not a supplied normal-section extension. The constructed section is

```text
τ(z) = (e.linearEquivAt ℝ z hz).symm ((u (E z)).val).
```

The proof identifies its coordinates exactly with `(u(E z)).val`. Continuity follows by composing `z↦(z,u(E z))` with `e.continuousOn_symm`; nonzero follows because a linear equivalence sends zero to zero while `u(E z)` is nonzero. The boundary equality follows by applying the same fibre-linear equivalence, using the disk restriction equation and the RHS coordinate equality to the original `σ`. No nonzero extension is assumed in this direction, and no supplier imports this new theorem back into itself.

The real sphere-to-closed-ball supplier was inspected: it constructs an extension from an actual nullhomotopy, and its converse uses the actual contractibility of the closed ball. Its target is arbitrary, so it applies directly to the punctured complex plane. Its imports and proof do not refer to the present Whitney-extension conclusion. Existing supplier gates are reused; no library was recompiled.

## Original boundary parameter and source

`ClosedDisk` is the actual complex `closedBall 0 1`, and the existing `Circle` is definitionally the corresponding unit sphere. The original definition is `boundaryBase E w = E.symm(inclusion w)`. Necessity correctly uses `E.symm` to pass from disk coordinates to the original source, while sufficiency uses `E` to pull the disk extension back onto the original `K`. The identity `E(boundaryBase E w)=inclusion w` is used explicitly at the final boundary comparison.

Thus both directions concern the same original source and the same boundary parameter. The result uses the boundary specified by the given `E`; it does not separately prove a new identification with an ambient-set frontier. Such an identification, when needed by the geometric Whitney input, belongs to that source parameterization and is not silently substituted here.

## Existing kernel evidence and final gate

The four final accepted builds are `BoundaryExtensionTarget002`, `BoundaryExtension004`, `BoundaryExtensionConsumer003`, and **AuditBoundaryExtension002**. I verified their current source, source snapshot, object, log, environment snapshot, and wrapper snapshot hashes, as well as before/after source/environment/wrapper equality and zero exit status. Their local build chronology is correct. The official Lean 4.35.0 binary SHA256 is `d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf`.

Final Audit002 started at `2026-10-22T04:10:16.044064+00:00` and finished at `2026-10-22T04:11:32.125702+00:00`, after current Consumer003 completed. It checks **ALL7** across the three mathematical modules, including one internal/generated declaration and zero private declarations. Its nonexporting module-origin loop includes all owned declarations, collects their transitive axioms, and rejects owned axioms, unsafe/partial declarations, and `implementedBy` overrides. Only `propext`, `Classical.choice`, and `Quot.sound` occur. All accepted logs have zero warnings/errors.

Audit001 is correctly retained as a historical earlier ALL7 run. It predates the final consumer lint repair and is not used here as the final gate, even though its source and output hashes happen to agree with Audit002. All 12 historical attempts have matching preserved source snapshots, logs and environments; five failed development attempts remain recorded. `Probe.lean` contains only API checks, is not imported by the final mathematical modules, and is not counted as a new mathematical supplier.

Exact current gate anchors:

| Artifact | SHA256 |
|---|---|
| Final gate receipt | `15cf8c603ca670690d79baab90df7c582a07e3b3ecdd9fed321b31f532209385` |
| Final gate source | `55eb86c42428c1a4594642934a9111e7fbc0caefd1847e632fde9ddce3a9ac99` |
| Final gate log | `6ecbd453c3e0ae8b75ea6d2a5ed692f83b20f0211e2423db491e1ff89a9cff7a` |
| Final gate object | `603a229d5723a789c468a165d36461c9bc3a4a690ee5062a3b373ec86ee4a8bd` |
| Main proof source | `58ad7e0ed5c7fd3329e6470d9b054959e3037f18c258d33dfbc7a10e61b5a40b` |
| Exact consumer source | `a8f11926bfc9fb9020d4725b209c577888eed94e5e9bcf890671706394cedaf6` |

`REVIEW.json` contains complete current source/object/log/environment/wrapper receipt bindings and seven narrow inherited source/API pins. The previous frozen specification source/object/receipt is verified unchanged, and the existing normal-quotient supplier gate metadata is reused. The parent authorized finishing this bounded source-and-gate review without waiting for its author report/manifest. Those final artifacts arrived during the review: the author verification agrees with all four accepted receipt bindings, and MANIFEST SHA256 `68080fc7d519fed6f7148aeeec1a909d1364955fb29feb40b5fb69bd07ef6468` has all 49 noncache files verified by exact membership, byte count and hash. Its cache-object policy matches the separately verified object hashes in the accepted receipts. Only artifacts actually present are certified.

## Acceptance boundary

This PASS accepts the frozen **extension-obstruction equivalence** for an independently prescribed section under a supplied genuinely linear global trivialization of the actual normal quotient. Construction/gluing of the canonical whole Whitney boundary section, vanishing of its obstruction, an integer winding/Euler computation, prescribed relative framing, Whitney moves, embedded disks, DET, and the full original Freedman theorem are not proved by this packet. Human full-original-theorem semantic acceptance remains **NOT_REVIEWED**.
