# Actual retained expansion in one whole-space chart

Source: `formal435/Poincare4D/RetainedExpansion.lean`.

The construction applies to an actual open embedding `ψ : E → X` of an
entire proper real normed vector space; in particular it applies to
`E = EuclideanSpace ℝ (Fin 4)`. The ambient space is Hausdorff. Given a compact
`K ⊆ range ψ` and `0 < δ < ε`, set

```
U = ψ '' closedBall 0 δ
B = ψ '' closedBall 0 ε.
```

`exists_retained_expansion_of_openEmbedding` constructs an actual ambient
homeomorphism `i` and a compact support `C ⊆ range ψ` with:

* `i` fixes every point outside `C`;
* `i` fixes every point of `U`;
* `K ∪ B ⊆ interior (i '' B)`.

Thus both the prescribed compact set and the whole old outer cell lie
strictly inside the new outer cell. `exists_retained_expansion_with_chart`
also supplies the actual full chart `φ y = i (ψ y)`, proves it is an open
embedding, and proves `φ '' closedBall 0 ε = i '' B`. The complete chart
retains the exterior collar of the new parameterized cell.

## Construction

The compact set `D = K ∪ B` has a compact inverse image in the chart. Choose
`R > ε` with that inverse image inside the radius-`R` closed ball. The
reference library's proved `exists_radial_compression_supported` gives a
homeomorphism fixing the radius-`δ` closed ball pointwise, compressing the
radius-`R` closed ball into the radius-`ε` open ball, and fixing the
complement of a larger ball. The proved compact-support chart extension
produces an ambient `H`. Set `i = H.symm`. Inner pointwise fixing and compact
support survive inversion, while strict compression gives both required
interior containments. No radial formula or stretching conclusion is
postulated in this module.

## Scope

The two retained cells must be concentric cells in the supplied same chart,
and `K` must be contained in that chart's image. The theorem does not claim
that an arbitrary original flat cell can be placed in such a global chart,
or that arbitrary compact subsets of a four-manifold lie in a single chart.
Any later use of a global chart (for example, a parameterization of a
punctured sphere) must supply that actual open embedding and the containment
of `K` separately.

## Verification

`lake build Poincare4D.RetainedExpansion` succeeded on Lean 4.35.0-rc3,
3178 jobs, no warnings or errors. All five declarations were queried with
`#print axioms`; only `propext`, `Classical.choice`, and `Quot.sound` occur.
The source contains no `sorry`, `admit`, new axiom, `opaque`, or `unsafe`
declaration. The referenced repository sources were not modified.

`build.json` records source hashes for this module, `CellMoves`, and the two
upstream construction modules, as well as the exact command and version.
The actual outputs and audit source are in `build.log`, `AxiomAudit.lean`,
`axioms.log`, and `axioms.json`. The main aggregate was not changed.
