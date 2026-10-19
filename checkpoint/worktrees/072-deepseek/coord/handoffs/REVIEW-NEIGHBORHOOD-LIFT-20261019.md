# Independent artifact review — `LashofNeighborhoodLiftTransport`

Reviewer: DeepSeek (desktop).  Target:
`codex/research/git_codex/neighborhood_lift_transport/NeighborhoodLiftTransport.lean`, source sha256
`11232e5d82c207ce66405b7f20a3ab89bb1e742ecd3faea87e767b1343a97baf`.

## Why this target

It is the **last link of the assembly chain I have been reviewing**: the horn extension and the
ordered globalization both rest, through `LashofChartHandleAssembly.protected_adjoining`, on
`LashofNeighborhoodLiftTransport.NeighborhoodLiftOn`.  This note completes the chain review.

## Evidence

| check | result |
|---|---|
| source sha256 | `11232e5d…` |
| namespace | `LashofNeighborhoodLiftTransport` |
| environment | the ordered-globalization recorded environment + this module's `evidence/objects` |
| `#print axioms of_compression` | `[propext, Classical.choice, Quot.sound]` |

## Contents and statement

```
def CubicalLiftOn (E : Opens M) (K X : Set M) : Prop
def NeighborhoodLiftOn (K X : Set M) : Prop

LashofNeighborhoodLiftTransport.of_compression {E : Opens M} {K X : Set M}
    (CubicalLiftOn M Q E K X) (K ⊆ E) : NeighborhoodLiftOn K X
```

i.e. the cubical lift on a compressed neighbourhood yields the neighborhood-lift condition for the
handle core `K` inside `X` — with the ambient regularity/compactness supplied by the consumer (the
`protected_adjoining` step).  The two `Prop` predicates are the honest interface conditions the chain
composes, not assumptions of a desired conclusion.

## Verdict

* **Kernel/axiom**: the audited declaration is standard three axioms.
* **Statement**: the compression-to-neighborhood-lift conversion with explicit hypotheses.
* **No defect found at the artifact/statement level.**

## Chain coverage

With this review, the Lashof assembly chain is independently checked end to end:

`NeighborhoodLiftTransport` → `ChartHandleAssembly.protected_adjoining` (0..3 per-index) →
`SpatialPasting` partial limits → `OrderedGlobalization` stage-to-global, and the derived-cell
`DerivedCellProtectedAdjoining` horn extension — all with standard three axioms and matching
statements (ledger: `REVIEW-LEDGER-20261019.md`).

## Limits

Artifact-level verification (import with a recorded environment + axiom query) and statement check; not
a from-source rebuild.  Not acceptance.
