# CX-ORIGINAL-TWO-HANDLE-COMPARISON semantic milestone

**Verdict: PASS for the actual original index-two simplicial germ comparison.**
No hidden inverse, fibration, comparison, or unproved geometry input was found
in the reviewed terminal. This is not acceptance of global S2/smoothing or the
Freedman/Poincare endpoint.

Proof: `cdfc07715995a071c4c901ef17425b1da56173f6`.
Handoff: `66700720410981436b91d6ccb021b4b4536c9601`.
Reviewer: Codex `/root/claude_next_geometry`, 2026-10-19.
The four newly assembled sources named below have no worktree diff against
the proof commit. No mathematical source, shared task state, or Git history
was modified; no compilation or whole-library hashing was repeated.

## Exact objects and terminal

The original `TwoHandleGeometry.lean` defines:

- `Plane := EuclideanSpace ℝ (Fin 2)` and `Space := Plane × Plane`;
- `core := {x | ‖x.1‖ ≤ 1 ∧ ‖x.2‖ ≤ 1}`;
- `attaching := {x | ‖x.1‖ = 1 ∧ ‖x.2‖ ≤ 1}`.

Thus the carrier in the theorem is the whole `S¹ × D²` attaching trace of the
literal `D² × D²` core in the original ordinary product space. It is not a
single attaching component, a collar surrogate, or a newly transported set.
`attaching_subset_core` proves the inclusion directly from these inequalities.

`OriginalTwoHandleComparison.exists_original_relative_comparison` has exactly
an arbitrary simplicial parameter `K`, regular attaching map `f₂`, formal core
map `φ₁`, and the prescribed full attaching homotopy `h₂`. Both source and
target remain `Space`; every formal object explicitly has `(E := Space)`.
The conclusion constructs a regular core map `f₁` with literal restriction
`f₁ ≫ regular.restriction = f₂`, and a formal homotopy `h₁` with the whole-map
equality `h₁.h ≫ formal.restriction = h₂.h`.

The compatibility homotopy `h₂` is legitimate prescribed problem data, not a
hidden core extension or inverse. The conclusion preserves it exactly, rather
than merely agreeing at vertices, on a selected face, or up to another homotopy.

## Whole-attaching comparison has actual geometric producers

`TwoAttachingDifferential.twoAttaching_differential_homotopy_equivalence`
returns both inverse homotopies for the original attaching differential with
no theorem parameters or residual geometric premises.

The consumer supplies each generic pullback premise concretely:

| Required premise | Actual supplying result |
|---|---|
| Original negative/positive halves and equator | `Targets.lean`: sign/zero of coordinate `x.1 0` within original `attaching` |
| Closed halves, closed equator, union = attaching, intersection = equator, literal inclusions | DS049 `HigherHalfCover.lean`, proof `51a613e7534bf453df6b5fcec3459bb4bf9e8ce3` |
| Differential inverse on each curved half | `LashofOriginalHigherHalves.two_negative_differential_homotopy_equivalence` / `two_positive_differential_homotopy_equivalence` |
| Differential inverse on actual equator | `twoEquator_differential_homotopy_equivalence` |
| Original negative-half → equator regular fibration | `LashofOriginalHalfRestrictionFibration.two_negative_restriction_fibration Space` |
| Same formal fibration | `formal_restriction_fibration` plus the proved equator closedness |
| Six Kan complexes | Existing actual `regular_kan` and `formal_kan` instances |
| Original commuting differential squares | `differential_restriction` on the original subset inclusions |
| Named original regular/formal pullbacks | `LashofNamedCoverPullback.regular_isPullback` / `formal_isPullback` with the proved cover equations |

For the equator, `TwoEquatorSlices.lean` proves that its original carrier is
exactly the disjoint union of `{(0,-1)} × D²` and `{(0,1)} × D²`. The converse
uses the original Euclidean norm equation and `x.1 0 = 0`, so the two slices
exhaust the whole equator. Compactness, convexity, membership of their centres,
and disjointness are proved. The compact-convex comparison is applied to each
slice and then actual regular/formal germ homotopies are glued across that
proved disjoint closed cover. No connectedness of the equator is assumed.

The curved-half producers use an actual ambient stereographic chart with
proved carrier images/source/target membership, then source-chart isomorphisms
and differential naturality. Their terminal signatures keep the original
ordinary product `Space` and formal model. The normed compact-convex adapter
internally uses a Hilbert renorming, but explicitly preserves the original
topology/module and the original formal object/differential; it does not change
the original carrier predicate. That existing adapter was read at its actual
implementation/interface, not re-proved during this review.

The regular half-fibration producer supplies its thin-pair horn lifting from
the proved lower one-handle lifting and positive normal thickening. Its final
statement has no additional thin-pair/filler premise. Its original negative
seam is identified with the actual equator before applying the standard-face
fibration adapter. The detailed earlier thickening proof is an inherited
producer, not a new unverified hypothesis of this assembly.

## Strict pullback identification and inverse transport

`NamedCoverPullback` substitutes the proved union/intersection equalities into
named corner sets before applying existing regular/formal closed-cover
pullbacks. The four arrows in its conclusion are the restrictions for the
original supplied inclusions; no extra `eqToIso`-compatibility premise is left
for a caller to provide.

`IsPullbackComparison.exists_original_pullback_homotopy_equivalence` checks
that the original total differential commutes with the canonical
`IsPullback.isoPullback` isomorphisms. It proves the square with both actual
projections using `pullback.hom_ext`. The already separately reviewed generic
Kan pullback theorem supplies inverse data for the literal strict pullback map.
`DS030.nonempty_transport` conjugates that inverse and both interval homotopies
back along the two actual cone isomorphisms. Its explicit inverse is
`b.hom ≫ r' ≫ a.inv`; it does not assume an inverse to the original total map.

The generic Kan proof was not reviewed a second time; its previous bounded
semantic report is `CX-KAN-PULLBACK-COMPARISON-SEMANTIC-MILESTONE.md`.

## Final core-to-whole-attaching application

The final theorem sets `p` and `q` to the actual regular/formal restriction
maps for `attaching_subset_core`. Their fibrations are supplied by:

1. `LashofRegularGermSSet.index_two_restriction_fibration Space`, whose exact
   source and target are this original core/attaching pair;
2. `LashofFormalGermSSet.formal_restriction_fibration` and the independently
   proved compactness/closedness of the original attaching carrier.

The core differential inverse is supplied by
`two_core_differential_homotopy_equivalence`: original core compactness,
product convexity, centre zero and dimension four are all proved inputs.
The attaching inverse is the just-assembled theorem above. The square is
actual differential restriction naturality. Applying `GeneralComparison`
therefore supplies the stated original `f₁` and exact `h₁.h` restriction with
no remaining comparison/fibration instance inferred from an assumed answer.
The dependency direction does not use this new relative comparison to prove
its own half or core inputs.

## Verification evidence and limits of independence

Read the four new assembly sources, the original definitions, the directly
consumed half/core/equator/fibration interfaces and necessary producer bodies,
the actual germ object/restriction definitions, and the existing isomorphism
homotopy transport. The producer records and final stage-two receipts report
official Lean 4.35 exit 0. The final theorem's recorded axiom query and stage-two
35-terminal audit contain only `propext`, `Classical.choice`, `Quot.sound`.
Those are existing author build records, not a new independent kernel run.
The same commit's index-three additions were not semantically accepted by this
index-two review simply because they share the 35-query audit file.

The reviewer did not author these assembly modules. It shares the model/team
and inherited project context with the proof author, and previously reviewed
the generic Kan comparison. Therefore this is an independent subagent semantic
check, not independent human-expert certification or a different-model test.
The earlier germ/compact-convex/thin-thickening libraries were inspected at the
needed interfaces; no full historical dependency-library reconstruction or
independent full textual audit of Lashof is claimed.

## Exact milestone boundary

Accept the original index-two **simplicial germ** comparison described above.
Equality of whole homotopies here is equality of actual morphisms of these
germ simplicial sets. It is stronger than equality only at vertices, but it
must not be re-described as an already chosen single global representative
on one open neighborhood for every simplex of an arbitrary infinite `K`.
The established definition of each germ retains its own intended uniform
spatial-neighborhood relation.

The terminal fixes the self-target `Space`. Extension to arbitrary target
four-manifolds, extraction/assembly of global representatives, the index-three
whole comparison, global open-immersion/S2 realization, smoothing, Casson/DET,
and the final topological Poincare theorem are separate downstream obligations.
No residual premise within this exact index-two contract was found; these
larger claims must not be conflated with the closed local milestone.
