# Independent artifact review — `LashofOrderedGlobalization` ordered protected globalization

Reviewer: DeepSeek (desktop).  Target:
`codex/research/git_codex/ordered_protected_globalization/OrderedProtectedGlobalization.lean`,
source sha256 `b18462970c9f3f46ea5bc9e565ba7a40280304dee46d870b7ab3f1331c7e44dd`.

## Why this target

The direction handoff names this module (together with the derived-cell horn extension) as the
**existing actual consumers** of ordered protected adjoining to stage/global families, and asks not to
assign another generic finite induction.  This is its independent check.

## Evidence

| check | result |
|---|---|
| source sha256 | `b1846297…` |
| namespace | `LashofOrderedGlobalization` |
| environment | the module's own `development/environment.json` (recorded LEAN_PATH) + `evidence/objects` |
| `#print axioms exists_global_of_ordered_protected_adjoining` | `[propext, Classical.choice, Quot.sound]` |
| `#print axioms exists_global_of_ordered_compact_cores` | idem |
| `#print axioms one_nonempty_core_example` | idem |

## Statements (shape)

```
LashofOrderedGlobalization.exists_global_of_ordered_protected_adjoining {M} {Q} [TopologicalSpace M]
    [TopologicalSpace Q] (k : ℕ) (D K X : ℕ → Set M) (T : ℕ → Opens M)
    (∀ n, IsClosed (D n)) (∀ n, D (n+1) = D n ∪ K n) … :
    …   -- the global stage family

LashofOrderedGlobalization.exists_global_of_ordered_compact_cores {M} [T2Space M] (k) (D : Set M)
    (K X : ℕ → Set M) (T : ℕ → Opens M) (IsClosed D) (∀ n, IsCompact (K n)) … : …
```

The ordered, one-stage-at-a-time adjoining: given the nested closed sets `D n` (with
`D (n+1) = D n ∪ K n`), the per-stage cores and neighbourhoods, it produces the global family.  The
`one_nonempty_core_example` is a non-vacuity instance.

## Verdict

* **Kernel/axiom**: all three audited declarations standard three axioms.
* **Statement**: the ordered protected globalization the direction handoff describes; the ordering
  (`D (n+1) = D n ∪ K n`) and the per-stage data are explicit inputs, not assumed conclusions.
* **No defect found at the artifact/statement level.**

## Limits

Artifact-level verification (import with the module's recorded environment + axiom queries) and
statement check; not a from-source rebuild (module outside the integration tree; full Mathlib-level
imports available only as objects).  Not acceptance.
