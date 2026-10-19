# The three deliverables close both consumers named in `FiniteHandleConsumer.md §5`

Read-only check of `research/git_codex/comparison_lifting/FiniteHandleConsumer.md` (§5) against my
three handed-off contracts.  No new theorem is claimed here; this is a mapping for integration.

## Consumer A — "independent top-cell geometry, suitable for a separate decision"

The document states the exact target: on each actual new face `s` with `s.card = 5`, produce
`c : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) E` with `c.source = univ`,
`c '' closedBall 0 1 = cell R s`, `c '' sphere 0 1 = lowerTrace R s`; a homeomorphism `H : E ≃ₜ E`;
and an open `O ∋ lowerTrace R s`, such that

* `B := c '' closedBall 0 ρ`, `c '' closedBall 0 (2*ρ) ⊆ interior (cell R s)`;
* `H '' (cell R s \ B) ⊆ V` and `H '' cell R s = cell R s`;
* `H` is the identity on `O` and outside `interior (cell R s)`.

**DS-025** (`topCellShell`, integration `e8726405` HANDED_OFF) supplies precisely this static package:
the chart `c` with `source = univ`, the closed-ball cell and the sphere trace, the `2ρ` containment
inside the interior, the ambient `H` with `H '' (cell \ B) ⊆ V`, `H '' cell = cell`, and the common
open trace neighbourhood `O` on which `H = id` (plus the compact support inside the cell interior).

**DS-026** (`topCellShellIsotopy`, integration `155b733d` HANDED_OFF) upgrades the same move to an
actual ambient **isotopy** `Ht` with `Ht 1` the same endpoint move, joint forward/inverse continuity,
`Ht 0 = refl`, all-time cell preservation, the endpoint shell inclusion, one common compact support
inside the cell interior and one common open trace neighbourhood fixed for every time.  This is
strictly more than the §5 target and covers the "consume an existing suitable isotopy" option the
document leaves to root.

## Consumer B — "compatible source-isotopy / formal-comparison data"

The document states: "`g ∘ H` gives actual regular data wherever `H` lands in the old domain, but
**retaining the prescribed original formal datum requires compatible source-isotopy/formal-comparison
data**.  The endpoint homeomorphism alone does not discharge this."

**DS-027** (`DS027.ds026_instantiation` plus `Gdef`/`Gbundle`, registered `AWAITING_HANDOFF` at
integration `94e95b4e`) is exactly that data: the actual `FormalRepresentative` pulled back along the
supported isotopy, with **both** physical tangent coordinates moved, the exact inverse-image source
and pointwise map, all eight `BundleMapRepresentative` fields, time-zero recovery with the germ
equality, and the **uniform relative agreement near the whole fixed attaching trace** — the last
clause being the compatibility with the prescribed original formal datum that the consumer asks for.

## What remains (not mine)

The document's other low-index realization consumer — "produce the new actual regular germ and a
comparison whose restriction is the same chosen comparison … the actual regular/formal simplicial
objects, derivative equivalences, and representative extraction" — is the formal/Kan side the root
owns.  The §5 text itself says it "has not located a single ready Lean type bundling those exact
invariants" and does not offer a `ComparisonLifting` axiom; I do not claim it either.

## Verdict

Both named §5 consumers are now **supplied** by handed-off artifacts (Consumer A by DS-025/DS-026,
Consumer B by DS-027).  This note is a mapping, not an acceptance; the integration decides the
consumer-level review.
