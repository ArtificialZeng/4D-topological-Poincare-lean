# Actual local replacement preserving the full primitive diagram

Source: `formal435/Poincare4D/AdmissibleLocalReplacement.lean`.

`AdmissibleDiagram.localReplacement` constructs a new actual
`AdmissibleDiagram` from the old diagram and concrete cell geometry. It does
not assume a replacement step, a new admissible diagram, an inverse-image-cell
map `j`, a boundary extension identity, or a new common-part homeomorphism.

## Exact geometric inputs

Let `Er = SingularValues d.r`, `Es = SingularValues d.s`, and let
`B = φ '' closedBall 0 1` for the supplied actual whole-space Euclidean
four-chart `φ`. The theorem takes:

* an actual ambient homeomorphism `i`;
* a closed `U ⊆ interior B`, fixed pointwise by `i`;
* `frontier U` disjoint from `Er ∪ Es`;
* `B` disjoint from `closure Es`;
* `closure (Er ∪ Es) ⊆ interior (i '' B)`;
* mutual closure separation of `Er \ U` and `(i ⁻¹' Er) \ U`;
* containment of the old relation and the actual `B` fiber rectangle in `N`.

There is no global fiber-diameter hypothesis on this local operation.

## Constructed outputs and proof

The actual chart sphere misses the interior of its closed chart cell. Applying
this to `i ∘ φ` and the strict expanded-cell containment proves that the new
boundary misses `closure Er`. The entire small cell is regular for `d.s` by
the displayed `B`/`closure Es` condition. `FlatReplacementCellMap` therefore
constructs an actual cell homeomorphism `j` and the exact inverse boundary
identity. The proof then uses the explicit formulas for the new base map and
new relation.

Closedness, continuity, surjectivity, both full projections, and base
compatibility of these actual new maps are proved by the existing explicit
replacement results. The proved singular-partition identities identify the
three intrinsic new parts with

```
(Er \ Es) \ U
(Es \ Er) ∪ ((i ⁻¹' Er) \ U)
(Er ∩ Es) ∪ ((Er \ Es) ∩ U).
```

Their sigma-compactness, flat neighborhoods, nowhere density, and all mutual
closure-separation conditions follow from the proved part-preservation
theorem. The actual protected and core homeomorphisms are glued using proved
relative clopen decompositions; the exact graph theorem identifies their
entire glued graph with the actual new relation. Set-congruence
homeomorphisms transport this to the intrinsic new common-singular set.
These constructions fill every primitive field of the new diagram.

The returned new diagram has exactly the old `r`, relation contained in `N`,
and all three exact singular-part formulas. For every base set `P` disjoint
from `B`, the theorem also proves pointwise preservation of the old target
base map over `P`, equality of its inverse image, and equality of the old/new
relations restricted to the source preimage of `P`.

The actual stretching homeomorphism remains a geometric input to this
interface. The theorem by itself does not construct that input, perform a
finite sequence of replacements, or produce a global shrinking limit.

## Verification

`lake build Poincare4D.AdmissibleLocalReplacement` succeeded on Lean
4.35.0-rc3, 3411 jobs, without warnings or errors. Both declarations were
queried with `#print axioms`; only `propext`, `Classical.choice`, and
`Quot.sound` occur. The source contains no `sorry`, `admit`, new axiom,
`opaque`, or `unsafe` declaration.

`build.json` records exact command, version, and source/dependency hashes.
Actual build and audit evidence is in `build.log`, `AxiomAudit.lean`,
`axioms.log`, and `axioms.json`. No existing module or aggregate was edited.
