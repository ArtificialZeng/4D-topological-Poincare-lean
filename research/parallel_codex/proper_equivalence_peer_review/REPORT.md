# Independent review: actual puncture proper homotopy equivalence

**FINAL PASS.** All six frozen round-two sources have been read in full and independently recompiled with official Lean 4.35.0. Their 39 public declarations have individually passed the axiom check. No mathematical correction is requested.

## Precise endpoint

`Poincare4D.ProperRecognition.exists_proper_homotopy_equivalence_puncture` constructs, from only the stated ambient topological/charted-space instances, `h : M ≃ₕ Sphere4`, and `p : M`, continuous maps

`F : ({p}ᶜ : Set M) → Euclidean4`, `G : Euclidean4 → ({p}ᶜ : Set M)`,

with **both maps proper**, a homotopy `G ∘ F ~ id` proper as a map `I × ({p}ᶜ) → ({p}ᶜ)`, and a homotopy `F ∘ G ~ id` proper as a map `I × Euclidean4 → Euclidean4`. These are the actual original puncture, its actual subtype topology, and the full closed time cylinders. The theorem does not merely prove properness of each time slice.

There is no extra collar, relative inverse, recognition, smoothing, or proper-equivalence certificate premise in this terminal. The conditional theorem in `ProperEquivalence.lean` visibly takes a relative core inverse; the terminal discharges it using the already proved actual `exists_actual_core_equivUnder h p`. The disk-center equation is substituted to recover exactly `{p}ᶜ`.

## Frozen source scope

| New source in `../proper_recognition/round2/` | SHA-256 | Public |
|---|---|---:|
| `TailInversion.lean` | `cd9f11a7ffb4eb3c375fa189bb4167d560e18ff145c25440d3cf070fe5d4f658` | 23 |
| `CrossSpaceMaps.lean` | `4b34d9045d12e1a21d1a06ff179db7faefcd4172ed8256a95ba4d4a78edd8261` | 9 |
| `CrossCompositions.lean` | `8a304dde409a9a2dab195aa00012f52a967dd30120a449d82e6998c01b87ce6b` | 2 |
| `EuclideanHomotopyExtension.lean` | `b03f21e0faa9e60a9bd7ca2254d5bd401672f9867689c87d0be82e1178fe1a68` | 2 |
| `ProperEquivalence.lean` | `f120a0ec8d3a72912f49ed3da1cb636b63eef78b106010739cebe9353d7df9b9` | 2 |
| `ActualProperEquivalence.lean` | `d8958c4cec6d0307f7fc2321596773ad052266194aaf5bc3974636e46cfdf90c` | 1 |

The earlier five sources are independently reviewed prerequisites, not counted as six-source new review scope. Their source hashes and the provenance of their independently compiled output objects are checked against `../proper_recognition_peer_review/` and `../core_relative_peer_review/`.

## Mathematical audit

All 613 lines of the six complete proof bodies, the author's `HANDOFF.md`, `PROGRESS.json`, freeze and verification records were read. The exact earlier whole-cylinder extension proof was rechecked as used here.

**Tail coordinates.** `Tail d` is the literal closed chart-disk range inside the actual puncture, including its boundary sphere. `tailCoord` uses the inverse of the actual chart-disk range homeomorphism. Its coordinate is nonzero by puncture membership and injectivity of `d`. Native inversion has the full formula

`inv4 v = (‖v‖⁻¹)^2 • v`, `‖inv4 v‖ = 1 / ‖v‖`, and `inv4 (inv4 v) = v`.

The resulting `tailEquiv d hd` is a homeomorphism only of this already known tail onto `{x | 1 ≤ ‖x‖}`. Its inverse lands at the actual point `d (inv4 x)`. Continuity of inversion is used only where the input is proved nonzero. No homeomorphism of the entire puncture is presumed.

**Two continuous maps.** The forward map is pasted over the actual closed core and closed tail; the reverse map is pasted over the closed Euclidean unit ball and closed exterior. The covers include every point. Their overlaps are exactly norm-one chart coordinates, and the complete pointwise boundary formulas for `f` and `g`, together with inversion fixing the sphere, prove agreement there. The closed-cover pasting lemma is genuinely proved with a finite two-piece closed cover.

**Two proper maps.** For the forward map, the preimage of a compact Euclidean set lies in the union of the actual compact core **inside the puncture** and a compact tail preimage under the tail homeomorphism. For the reverse map, the preimage of a compact subset of the actual puncture lies in the union of the compact unit ball and a compact exterior preimage under the inverse tail homeomorphism. Closed tail/exterior inclusions are the proper subtype maps used in these arguments; the inclusion of a noncompact puncture into its compactification is never declared proper. Closedness of each inverse image and the relevant locally compact puncture instance are supplied.

**Exact compositions.** The four formulas cover all core/tail and ball/exterior points, including their shared sphere. In particular, `G ∘ F` is exactly the identity on the entire tail, and `F ∘ G` is exactly the identity on the entire exterior. These statements follow from the actual inverse tail homeomorphism and inversion involutivity, rather than from approximate or unspecified collar coordinates.

**Two proper inverse homotopies.** The disk-side relative homotopy extends by the identity over the full Euclidean exterior. For compact `K`, its full-cylinder preimage is a closed subset of the single compact set `I × (K ∪ closedBall 0 1)`. The core-side relative homotopy extends by the identity over the full actual tail, using the previously reviewed theorem whose full-cylinder preimage is contained in `I × (K ∪ actualCore)`. Endpoint equalities are checked separately on the covers using the four composition formulas. Thus the assembled homotopies start at the exact composites and end at the exact identities.

**Original-hypothesis consumer and absence of circularity.** The final 38-line module consumes the actual relative core equivalence built in the earlier independently reviewed chain. That earlier chain does not import any of these six new modules or assume a puncture proper equivalence. The terminal uses its strict boundary map formulas and its core-side relative inverse. The new conditional assembly supplies the disk-side inverse and both proper extensions. There is no hidden geometric premise left at this endpoint.

## Independent compilation and provenance

Reproduction: `python3 research/parallel_codex/proper_equivalence_peer_review/verify.py` from the repository root, with a new empty `evidence/objects` directory. The checker refuses to overwrite completed independent objects. The observed run was session **23687**, exit `0`.

- Freshly compiled all six complete new sources into that empty independent prefix, in dependency order. All returned exit `0`, **zero diagnostic bytes**, and zero warnings.
- Queried every one of the **39 public declarations**, including same-line `@[simp]` declarations. Each reports exactly `Classical.choice`, `Quot.sound`, and `propext`.
- No private declarations or additional named instances occur in the new six-source scope. Comment-stripped sources contain no `sorry`, `admit`, `axiom`, `sorryAx`, `implemented_by`, or `unsafe` token.
- Resolved **5427 actual recursive import-source headers**, with no unresolved imports or missing reused objects.
- Reused **5421 selected dependency objects** read-only: exactly five are outputs of the two preceding independent reviews; the other 5416 are package/reference/canonical/toolchain objects. These transitive dependencies were not freshly rebuilt in this review.
- Removed all author research-object search paths. The only permitted research caches are the two independent-review object directories. None of the six new module objects has a fallback in the dependency paths.
- **10901** actual source, selected reused-object, configuration, toolchain and review-control hashes are unchanged before/after. All eleven source hashes match the author freeze; the six new hashes are the table above.

Machine evidence is in `evidence/verification.json`, with the exact public inventory, per-declaration axioms, resolved headers, cache selections, predecessor output hashes, environment, freeze input, before/after hashes, and seven compile/query logs. The new six output objects are independent of the author's round-two objects.

## Scope and disposition

The claimed **proper homotopy equivalence of the actual puncture with Euclidean4 is proved at this checkpoint**, conditional only on the terminal's original `h,p` manifold hypotheses and the already verified dependencies. This is a substantive proper-equivalence endpoint, not merely a generic definition or a conditional relative-core statement.

It proves neither a homeomorphism of the puncture nor a proper h-cobordism, recognition theorem, or the original Poincaré endpoint. No such claim is counted here.

No author, canonical, reference, package, or project-configuration source was modified. Only this review directory was written. No extra agent was spawned. Review complete; no further work initiated.
