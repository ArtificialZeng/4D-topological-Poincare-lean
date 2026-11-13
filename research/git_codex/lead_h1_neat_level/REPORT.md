# LEAD-CX-H1-NEAT report

Status: AUTHOR_VERIFIED, exact frozen leaf proved. Independent statement/proof review remains the lead's responsibility. The original `poincare_4d_topological` theorem is INCOMPLETE.

## Exact result

`source/H1NeatLevel.lean` proves:

```lean
Poincare4D.H1.neatLevelTarget_holds
  {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  (U : TopologicalSpace.Opens P) : Poincare4D.H1.neatLevelTarget U
```

This is exactly `∀ (A : Set (W U)) (N : NeatFrontier U A), frontier A = {x | N.ρ x = N.c}`. No extra hypotheses were added. The frozen definition itself has no T2Space or IsManifold parameters, and the endpoint retains precisely its parameters.

The second mathematical declaration, `Poincare4D.H1.H1Neat_isCriticalPointAt_of_isLocalMin`, proves Fermat's conclusion in an extended chart at an interior point of any real model with corners. It reduces the within derivative to the unrestricted derivative using the interior condition. If a manifold derivative does not exist, its definition is zero; otherwise Fermat gives the same result. No unproved derivative or direction assumption is supplied.

## Proof and fields consumed

The forward inclusion is the frozen `NeatFrontier.frontier_subset`, using `.smooth` and `.eq`. For the reverse inclusion, `.eq` makes every level point a member of A. If it were not in `frontier A`, it would lie in `interior A`, hence give a local minimum of `.ρ`.

- Interior: the chart Fermat lemma contradicts `.regular x hx`.
- Bottom boundary: `CappedBoundary.boundary_eq_ends` identifies `x = bottom U p`; pulling the minimum back by the continuous bottom map contradicts `.bottom_regular p hx`.
- Top boundary: the corresponding pullback contradicts `.top_regular u hx`.

The boundary fields give noncriticality of the restrictions to the strata: the relevant directions are tangential. This proof uses the equivalent local-minimum contradiction in place of constructing explicit negative-direction paths. It proves the same neighbourhood/closure conclusion. No Freedman-specific claim, exchange, or additional H1 improvement is proved.

## Official validation

Only the supplied `python3 environment/build.py <Module>` entry point was used for official builds; Lean executable and environment are those of the prepared 4.35.0 scope. Each attempt used the unchanged 240 s / 8 GiB / 8M-heartbeat guards.

| Module | Official exit | Peak RSS KiB | Receipt |
|---|---:|---:|---|
| `H1NeatLevel` | 0 | 4262320 | `build/H1NeatLevel-001.json` |
| `H1NeatAudit` | 0 | 4629136 | `build/H1NeatAudit-001.json` |

Commands, from this scope:

```sh
python3 environment/build.py H1NeatLevel
python3 environment/build.py H1NeatAudit
```

Both official logs are warning-free. Source-before/source-after, snapshots, logs, environment and output object hashes were checked against the receipts. No dependency rebuild was performed.

The throwing `H1NeatAudit` checks:

- The endpoint's full type and universe parameters equal an explicitly typed witness using the frozen target. Target provenance must be `H1NeatPiece`, and the target must remain a definition.
- All constants of the owned proof module, including private/generated constants, plus the current audit witness are enumerated. There are 3 owned constants (2 proof declarations and 1 audit type witness). Each is checked against new axioms, unsafe/partial declarations and implemented-by overrides.
- `collectAxioms` is checked for every owned constant. An independent explicit closure walk follows types, values (including opaque values), constructors and recursor rule bodies, throwing immediately on unknown constants or nonstandard axioms.
- Endpoint closure: 21,731 constants. All-owned closure: 21,732 constants. Both use exactly `propext`, `Quot.sound`, `Classical.choice`; no unknown constants occur.

This is author verification against the prepared dependency objects, not an independent rebuild or whole-project acceptance.

## Supplier provenance

`build/H1NeatSupplierBinding.json` records source/object SHA256 values and successful upstream receipts for `H1Target` and `H1NeatPiece`. Both sources and objects match those receipts. `TARGET_FREEZE.sha256` actually lists only `H1Target`; its digest matches. `H1NeatPiece` is separately source/object-bound to its successful official receipt. Neither frozen file was edited.

## Attempts and boundaries

Prepared probe run 001 was supplied by the lead. New runs: 002 (one failed exploratory name-discovery probe); 003 (proof passed with unused-section-variable warning); 004 (final proof passed warning-free); 005 (audit passed). Failed proof probes: 0. Failed audit probes: 0. Failed official builds: 0. Guard kills: 0. Every attempt remains archived. No strike threshold was reached.

All writes were confined to this scope. No subagents, network, Git mutations, installations, configuration edits, or environment edits were used. No external message was sent. Work stops with the requested leaf and audit complete.

## Artifact SHA256

- `source/H1NeatLevel.lean`: `a7380fec3d55fa585980a0fa6ae6fbbad649e187b3e0453d39cbe8810f0eaecb`
- `objects/H1NeatLevel.olean`: `30821a056fdf9ed6bd142dce701a0fffd868db503b2a9d15aa72afe2d8f67b12`
- `source/H1NeatAudit.lean`: `b165117de2c61a8f0019f4181693b61652e30040f2659fe57a01dbedd9610aa5`
- `objects/H1NeatAudit.olean`: `fd6789af2cbef06223b2c06b162785e668a63196e77ad2b3c4a27fe3ef9340a2`
