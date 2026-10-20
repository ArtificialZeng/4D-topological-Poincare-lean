# Regular embedded arcs avoiding finite smooth curve images

Status **AUTHOR_COMPILED_ALL15_STD3**. The full requested avoidance producer
is proved, including the complement-path-connectivity obligation. It is
usable for development; independent assembled semantic acceptance is separate.

The terminal theorem is
`Poincare4D.FourDimensionalArcAvoidance.exists_regular_embedded_arc_avoiding`.
For the same genuine boundaryless smooth four-manifold `M,I4`, it takes a
finite family `c : Fin m → ℝ → M` with each `c i` C∞, open `D`, distinct
`p,q ∈ D \ obstacles c`, and **the original** `JoinedIn D p q`. Here

```lean
obstacles c = ⋃ i : Fin m, c i '' Set.Icc (0 : ℝ) 1
```

It produces an actual full-real C∞ curve `γ`, with `γ 0 = p`, `γ 1 = q`,
closed-unit-interval image in `D \ obstacles c`, `InjOn` on that interval,
and nonzero derivative on `1` at every interval parameter, including both
endpoints. No smoothness/regularity/embedding is required of a connecting
input curve; the obstacle curves may themselves be constant, nonimmersed
or noninjective. The complete terminal signature is in `build/Audit-001.log`.

## Discharged connectivity, not an extra premise

The new `joinedIn_complement` is a genuine producer. The proof constructs
the required `JoinedIn (D \ obstacles c) p q` from the original path:

1. Actual closed-interval images of finitely many continuous curves are
   compact. Their literal finite union is compact and, in the given
   Hausdorff manifold, closed. Thus `D \ obstacles c` is actually open.
2. At every point of `D`, use its genuine boundaryless extended chart and
   an arbitrarily small chart ball inside the specified open neighborhood
   and `D`. In this chart, obstacle images are covered by the actual smooth
   one-dimensional parameter maps `u ↦ chart(c i(u 0))`. Their parameter
   domains are the open preimages of the actual chart source. This cover is
   constructed from the supplied C∞ curves, without a thinness certificate.
3. The exact reference `isPathConnected_ball_diff_thin` applies with
   `d=1`, `m=4`, since `1+2≤4`. It gives a nonempty path-connected ball
   complement; the chart inverse gives a genuine arbitrarily small
   `(O \ obstacles c)` path-connected neighborhood. No Morse strip,
   gradient data, regular-level connectedness assumption, n≥6 hypothesis
   or replacement ambient manifold is used.
4. Define open reachable and unreachable neighborhood classes, as in the
   reference local-to-global argument. They cover `D` and cannot intersect
   on `D`, because every local obstacle complement is nonempty and path
   connected. The reachable class contains `p`. If `q` were unreachable,
   the connected range of the **original actual path**, which is contained
   in `D`, would meet both classes and hence their intersection. This is
   impossible. Global connectedness of all of `D` is neither needed nor
   assumed; the original path may pass through the obstacles.
5. The resulting complement `JoinedIn` and actual complement openness are
   then passed to the frozen complete
   `ActualFourDimensionalEmbeddedArc.exists_regular_embedded_arc` producer.
   This supplies the requested regular embedded arc on the same `M,I4`.

In particular, neither complement `JoinedIn` nor complement/thin-connectivity
is a terminal input. The new proof is actual finite-curve geometry rather
than a wrapper around an unproved avoidance hypothesis.

## Reference attribution and actual receipts

`ReferenceBallThinAvoidance.lean` contains the exact original theorem and
proof from GeneralPosition.lean:1337–1404, with only local imports/scoping
and a heartbeat allowance. `REFERENCE_PROVENANCE.json` binds the unchanged
reference file, source line segment and extracted source by SHA-256.
The borrowed proof remains attributed to the DG reference library. Codex
authored the actual finite smooth chart-cover, original-path local-to-global
connectivity proof, and original-four-dimensional arc consumer.

Actual official Lean 4.35.0 successful receipts:

| Module | Successful receipt | All-owned declarations |
|---|---|---:|
| `ReferenceBallThinAvoidance` | `ReferenceBallThinAvoidance-001` | 5 |
| `FourDimensionalArcAvoidance` | `FourDimensionalArcAvoidance-003` | 10 |
| all-owned audit | `Audit-001` | **15 total** |

Each has actual exit code `0` and stable source. The reference log is empty.
The main mathematical log contains only one unused-section-variable warning
for `T2Space M` in the intermediate `joinedIn_complement`; it is not an
error, and this log is not advertised as empty. The final terminal has the
original expected Hausdorff/manifold assumptions.

The audit iterates every module-owned declaration, including generated
proof/match/simp constants, checks each transitive axiom set, and rejects
owned axioms, unsafe/partial and `implementedBy`. All 15 use only the allowed
subset of `propext`, `Classical.choice`, `Quot.sound`. The terminal's separate
`#print axioms` reports the standard three.

`COMPILATION_BINDINGS.json` verifies final current source, environment,
object and log hashes against these successful receipts, records direct
object resolution, and verifies the frozen prior arc source/object against
its existing successful receipt. No previous arc, loop, engine or library
dependency was recompiled. Failed local receipts remain truthful history.
`READY_FOR_COMMIT.json` binds the final sources, provenance and evidence.

## Scope and next consumer

This closes the actual obstacle-avoidance arc node. It supports sequential
construction of mutually disjoint attaching arcs. Since constant curves are
allowed, still-unused endpoint feet can also be included as genuine finite
obstacles when the subsequent finite-family producer needs to keep them
available. That finite-family construction is a separate next consumer.

Neat level feet, endpoint tangent/normal constraints, framed tubes and the
actual relative handle exchange remain open. No π₀ injection, Whitney/DET,
cancellation, proper product or original Poincare completion is asserted.
Only the exclusive new task scope was written; no Git/index, Engine,
frozen source, reference/synced source or other writer's source was changed.
