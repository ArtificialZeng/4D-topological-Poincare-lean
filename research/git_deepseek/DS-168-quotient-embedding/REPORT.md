# DS168 forced quotient embedding: compiled and strictly audited

Mathematical author DeepSeek, under the DS168 contract. The real consumer is
Claude's `CL-ACTUAL-4D-BOUNDARY-TRACE`, which will instantiate this generic
helper at the literal inclusion `BoundarySphere(rootN) → RootHandle` after
proving the original boundary trace. This scope supplies only the generic
forced quotient descent; it supplies no cap/node geometry and instantiates no
actual region.

Module: `QuotientEmbedding` (file `source/QuotientEmbedding.lean`).
Namespace: `Poincare4D.QuotientEmbedding`.

## Exact statement formalized

For universes `u v`, types `A : Type u`, `B : Type v`, topological structures
on both, setoids `sA : Setoid A`, `sB : Setoid B`, a continuous map
`e : C(A, B)`, and the exact reflection hypothesis

```lean
hiff : ∀ x y, sB (e x) (e y) ↔ sA x y
```

the module proves:

- `descend e hiff : C(Quotient sA, Quotient sB)`, whose underlying function is
  exactly
  `Quotient.lift (fun a => Quotient.mk sB (e a))` with well-definedness
  `fun a b h => Quotient.sound ((hiff a b).mpr h)`. Continuity is proved by
  `Continuous.quotient_lift` applied to
  `continuous_quotient_mk'.comp e.continuous`; it is not assumed.
- `descend_mk e hiff a : descend e hiff (Quotient.mk sA a) = Quotient.mk sB (e a)`,
  proved by `rfl`.
- `injective_descend e hiff : Function.Injective (descend e hiff)`, by quotient
  induction on both arguments, `Quotient.exact`, `hiff.mp`, and
  `Quotient.sound`. The map `e` itself is not assumed injective, and no
  `IsEmbedding e` input is used or needed.
- `isClosedEmbedding_descend e hiff [CompactSpace A] [T2Space (Quotient sB)] :
  Topology.IsClosedEmbedding (descend e hiff)`. The source quotient is compact
  from the Mathlib instance `Quotient.compactSpace`, derived from
  `[CompactSpace A]` and quotient-map surjectivity; it is not obtained from the
  desired embedding. Continuity and injectivity above, compactness of the
  source, and `Continuous.isClosedMap` for a compact source with Hausdorff
  target give the closed embedding via
  `IsClosedEmbedding.of_continuous_injective_isClosedMap`.
- `range_descend e hiff :
  Set.range (descend e hiff) = (fun b => Quotient.mk sB b) '' Set.range e`,
  again by quotient induction.

There is no nonempty, connected, or source-quotient-Hausdorff hypothesis.
Empty `A` and empty `B` remain valid: the empty quotient is compact and
Hausdorff, and the injective continuous map is a closed embedding. In official
Lean 4.35/Mathlib the predicate is named `Topology.IsClosedEmbedding`; the
module opens `Topology`, and the exported constant is
`Poincare4D.QuotientEmbedding.isClosedEmbedding_descend`.

## Consumer interface

Claude should import `QuotientEmbedding` and use the existing declarations
instead of duplicating the construction. The only inputs are the two setoids,
the actual continuous map, the pointwise exact reflection `hiff`, and the two
instances `[CompactSpace A]`, `[T2Space (Quotient sB)]`. The forced map on
classes is `descend e hiff`, with the definitional computation rule
`descend_mk`. No exterior-restriction helper from DS167 is imported, used, or
claimed as consumed; that work was not needed here.

## Build and gate

- `python3 environment/build.py QuotientEmbedding` produced
  `build/QuotientEmbedding-002.json`, exit code 0, with an empty log
  `build/QuotientEmbedding-002.log`.
- The first compile, `build/QuotientEmbedding-001.json`, exit code 1, failed
  only because `IsClosedEmbedding` is in the `Topology` namespace in this
  Mathlib version. Its log is preserved unchanged. The repair added
  `open Topology`; no mathematical statement changed.
- `python3 environment/build.py Audit` produced `build/Audit-001.json`, exit
  code 0. The audit scans every declaration owned by module `QuotientEmbedding`
  (including generated declarations), rejects owned axioms, unsafe, partial,
  and `implementedBy` declarations, and requires all dependencies to lie in
  `{propext, Classical.choice, Quot.sound}`. It found 7 owned declarations, all
  clean, and no owned axioms. The audit log prints the terminal type and
  `#print axioms` result for all five exported declarations; every one depends
  only on the standard triple.

## Scope limits

This is a generic quotient-descent theorem only. It does not prove the original
theorem, does not construct or identify cap/node boundary traces, does not
instantiate `actualRegions.Space`, and makes no Casson, DET, or Poincaré
completion claim. Root owns Engine/Git. The accompanying
`READY_FOR_COMMIT.json` lists only repo-relative files; its `build` and `audit`
objects are the successful receipts copied without alteration, so their
absolute `cwd` and `log_path` fields are preserved exactly.
