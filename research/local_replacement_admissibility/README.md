# Replacement singular-part regularity and actual common-part gluing

Source: `formal435/Poincare4D/LocalReplacementAdmissibility.lean`.

Write `E = A ∪ C`, `F = Beta ∪ C`, and
`Pout = (i ⁻¹' E) \ U`. The main theorem
`replacement_parts_regular_and_separated` proves sigma-compactness, actual
flat cell neighborhoods, nowhere density, and pairwise mutual closure
separation for all three explicit new parts:

```
A \ U
Beta ∪ Pout
C ∪ (A ∩ U).
```

These are the three sets in the already proved exact singular-partition
formula. No regularity or admissibility of these new sets is assumed.

## Exact input and separation argument

The ambient base is metric. Each old part `A`, `Beta`, `C` is sigma-compact,
has `HasFlatCellNeighborhoods`, and is nowhere dense. The three old parts
are pairwise mutually separated. The geometric inputs are:

* `B` and `U` are closed;
* `frontier U` is disjoint from **`E`**, without a hypothesis involving
  `closure E` here;
* `B` is disjoint from `closure F`;
* `closure E ⊆ interior (i '' B)` for the actual ambient homeomorphism `i`;
* `E \ U` and `Pout` are mutually separated by the actual perturbation.

The expanded-cell containment proves `Pout ⊆ B`. Since `B` is closed and
avoids `closure F`, `Pout` is mutually separated from `Beta` and `C`.
Avoidance of `frontier U` proves `A ∩ U ⊆ interior U`. Thus closure of any
outside-`U` part misses this core, and closedness of `U` gives the reverse
closure-separation direction. Together with the old separation and the
perturbation separation, this proves all six directed closure-disjointness
conditions for the new parts.

Sigma-compactness follows from actual compact decompositions under finite
union, closed intersection, open complement intersection, and an actual
homeomorphism's preimage. Flat neighborhoods are transported by the actual
homeomorphism, inherited by subsets, and combined only across proved mutually
separated unions. Nowhere density follows by subsets, homeomorphism
transport, and finite unions.

For this set-level result, `i` fixing `U` and `U ⊆ interior B` are not needed.
Those conditions remain separate inputs to the existing theorem identifying
these explicit sets with the actual singular parts of the replacement map.

## Actual gluing

`relative_isClopen` proves that two mutually separated sets are clopen in
their union. `separatedUnionHomeomorph` constructs their actual topological
disjoint-sum homeomorphism, proving its continuity and inverse continuity
through relative open embeddings. `gluePreimageHomeomorph` then glues two
actual inverse-image homeomorphisms on separated base pieces; its two
pointwise restriction formulas are also proved.

`localReplacementCommonHomeomorph` applies this construction to the old
protected homeomorphism over `C` and the actual new core homeomorphism over
`A ∩ U`. It constructs the whole homeomorphism over `C ∪ (A ∩ U)` using
the actual cell map `j`, the old protected homeomorphism, and continuity of
the old source map and constructed new base map. No new whole-region
homeomorphism or relative-clopen condition is assumed. The graph statement
for the entire glued relation is not asserted here; the module supplies
the actual homeomorphism and exact restriction formulas, while the existing
core/protected graph results are separate inputs for that remaining join.

## Verification

`lake build Poincare4D.LocalReplacementAdmissibility` succeeded on Lean
4.35.0-rc3, 3397 jobs, without warnings or errors. All 24 declarations,
including names with namespace dots, were checked with `#print axioms`.
Only `propext`, `Classical.choice`, and `Quot.sound` occur. No `sorry`,
`admit`, new axiom, `opaque`, or `unsafe` declaration occurs in this module.

Exact command, version, and source/dependency hashes are in `build.json`.
`build.log`, `AxiomAudit.lean`, `axioms.log`, and `axioms.json` retain the
actual verification inputs and outputs. No existing module or main aggregate
was edited by this worker.

## Subsequent completed joins

`LocalReplacementCommonGraph.lean` subsequently proves the exact graph
identity on the entire glued common region. `AdmissibleDiagram.lean`
constructs the primitive initial diagram, and `AdmissibleLocalReplacement.lean`
uses the actual geometric cell map to construct a new diagram preserving all
of its primitive properties. Their independent evidence is in
`research/admissible_diagram/` and `research/admissible_local_replacement/`.
