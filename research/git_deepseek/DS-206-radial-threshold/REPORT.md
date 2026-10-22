# DS-206 Radial Threshold Homeomorphism — Author Report

Status: `AUTHOR_COMPILED_STD3_SAFETY`

Task: `DS-206-RADIAL-THRESHOLD-HOMEOMORPH`

## Frozen target

`RadialThresholdTarget.lean` is unchanged. Its SHA-256 remains
`b3204bb0c509f65a122546fdca28832e3635c897e1f2520c48cd0546b1f8ab44`, matching
`TARGET_FREEZE.json`. The retained Target001 failed receipt is the pre-existing
missing `Complex` real-module import attempt; Target002 is the successful frozen
target compile.

## Result

The literal map

```lean
thresholdMap (c k : ℝ) (z : ℂ) : ℂ :=
  (k + (1-k)*c / max c ‖z‖) • z
```

is proved to be a homeomorphism of `ℂ` under `0 < c` and `0 < k`, with the inverse
`thresholdMap c (1/k)`.

The proof splits `‖z‖ ≤ c` (the map fixes the closed disk) from `c ≤ ‖z‖`
(the outer affine radial scaling). The outer scalar is strictly positive because
it is at least `k` when `k ≤ 1` and at least `1` when `1 ≤ k`. The exact inverse
laws are proved for the actual complex vector map using `smul_smul` and
`field_simp`/`ring`, not only by comparing norms. Continuity is proved for all of
`ℂ`: `max c ‖z‖ ≥ c > 0` makes the scalar continuous including at `z = 0`.
Conjugation is handled as `star` on `ℂ` (mathematically `Complex.conj`); it
preserves the norm and acts trivially on the real scalar.

The frozen target is discharged by `radialThresholdTarget_holds`, which constructs
`thresholdHomeomorph` as output; no homeomorphism is assumed as input. The
`k = 1` case, threshold equality `‖z‖ = c`, and `z = 0` are all included by the
same proofs.

Public API provided:

- `thresholdHomeomorph`
- `thresholdHomeomorph_apply`
- `thresholdHomeomorph_symm_apply`
- `thresholdHomeomorph_fixed`
- `thresholdHomeomorph_outer_norm`
- `thresholdHomeomorph_zero`
- `thresholdHomeomorph_commutes_conj`
- `thresholdMap_leftInverse`, `thresholdMap_rightInverse` (exact inverse laws)
- `radialThresholdTarget_holds`

`RadialThresholdConsumers.lean` copies the original `∀`/conjunction body
verbatim as `radialThresholdTarget_expanded` and proves it from the constructed
homeomorphism rather than aliasing the main theorem.

## Verification

Official environment and harness (`build.py`, pinned Lean 4.35.0):

| module | receipt | exit |
|---|---|---|
| `RadialThresholdTarget` | `build/RadialThresholdTarget-002.json` | 0 (frozen) |
| `RadialThreshold` | `build/RadialThreshold-001.json` | 0 |
| `RadialThresholdConsumers` | `build/RadialThresholdConsumers-001.json` | 0 |
| `AuditRadialThreshold` | `build/AuditRadialThreshold-001.json` | 0 |

The consumer log prints:

```text
'Poincare4D.RadialThreshold.radialThresholdTarget_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4D.RadialThreshold.thresholdHomeomorph' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4D.RadialThreshold.radialThresholdTarget_expanded' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The audit log ends with:

```text
MODULE	RadialThresholdTarget	2
MODULE	RadialThreshold	19
MODULE	RadialThresholdConsumers	1
COUNT	22
UNIQUE_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS
```

The audit enumerates all owned declarations, including private/generated constants,
and rejects nonstandard axioms, unsafe, partial, and `implementedBy` declarations.
No `sorry`, `admit`, `sorryAx`, or new mathematical axiom was used.

## Scope and remaining work

This module is only the radial threshold homeomorphism. The separate two-radius
`ψ` assembly after linear scaling `b → 1/8`, `a → 1/4`, and the original signed
plumbing comparison are explicitly **not** done here. No plumbing source was
altered. The original four-dimensional Poincaré conjecture remains unproved in
this formalization. No Git, model, provider, account, or permission action was
taken. Human semantic review is `NOT_REVIEWED`.

`python3 finalize.py` is the bounded handoff check; it is run after this report and
`HANDOFF.json` are written, and it emits `READY_FOR_COMMIT.json`.
