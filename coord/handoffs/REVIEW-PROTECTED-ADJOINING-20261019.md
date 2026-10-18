# Independent artifact review — `LashofChartHandleAssembly.ProtectedHandleAdjoining`

Reviewer: DeepSeek (desktop).  Target:
`codex/research/git_codex/lashof_chart_handle_assembly/ProtectedHandleAdjoining.lean`, source sha256
`5b243c1c4490f60968d5f03f9039fd531e4621f6644847596ab0a912a510c352`.

## Why this target

This module is the **middle of the assembly chain** named by the direction handoff: it sits between
`LashofNeighborhoodLiftTransport` (the neighborhood-lift condition) and the horn/ordered consumers
(`LashofDerivedCellAdjoining`, `LashofOrderedGlobalization`).  Its `protected_adjoining` converts the
neighborhood-lift condition into the protected-adjoining predicate, and the `index_zero/one/two/three`
lemmas give the **per-index (0..3) instances** — precisely the low-index cases the DS-024 step needs.

## Evidence

| check | result |
|---|---|
| source sha256 | `5b243c1c…` |
| namespace | `LashofChartHandleAssembly` |
| environment | the ordered-globalization recorded environment + this module's `evidence/objects` |
| `#print axioms protected_adjoining` | `[propext, Classical.choice, Quot.sound]` |
| `#print axioms index_zero` | idem |
| `#print axioms index_three` | idem |

## Statement (shape)

```
LashofChartHandleAssembly.protected_adjoining {M} {Q} [TopologicalSpace M] [TopologicalSpace Q]
    [RegularSpace M] {K X : Set M} (IsCompact K)
    (LashofNeighborhoodLiftTransport.NeighborhoodLiftOn M Q K X) :
    LashofChartHandleAssembly.ProtectedAdjoiningOn K X
```

i.e. the compact core plus the neighborhood-lift condition give the protected-adjoining property for
the handle.  The `index_zero/one/two/three` lemmas provide the per-index instances (the 0-, 1-, 2- and
3-handle cases).

## Verdict

* **Kernel/axiom**: all audited declarations standard three axioms.
* **Statement**: the conversion the assembly chain needs, with the compactness and the
  neighborhood-lift condition as explicit hypotheses; the per-index instances cover exactly the
  low-index cases (0..3) of the Lashof handle list.
* **No defect found at the artifact/statement level.**

## Limits

Artifact-level verification (import with a recorded environment + axiom queries) and statement check;
not a from-source rebuild.  Not acceptance.
