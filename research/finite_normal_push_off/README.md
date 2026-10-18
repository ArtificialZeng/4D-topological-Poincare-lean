# Actual bounded normal push-off for every finite kink count

This batch constructs actual maps into `FiniteKinkPlumbing.Space sign`, for
every `n : ℕ` and `sign : Fin n → Bool`. Its source is the literal closed disk
`FiniteKinkCore.SourceDisk n`, of radius `FiniteKinkPorts.outerRadius n`.
It includes `n = 0`; no nonempty kink index is assumed.

## Sources and stable interfaces

All declarations are in `Poincare4D.FiniteNormalPushOff`.

| Source | Public declarations | Actual result |
| --- | ---: | --- |
| `FiniteNormalPushOff.lean` | 21 | `jointPush`, `pushOff`, and `sectionPush` on the whole closed source disk, with their literal closed-piece, zero-section, and entire outer-circle formulas. |
| `FinitePushOffFibers.lean` | 13 | Complete source-pair classification for nonzero constant displacement; all `2*n` crossings are distinct. |
| `FiniteVariablePushOff.lean` | 9 | Complete variable-section classification, separation of zero-image and crossing points, finite cardinality, and an independent zero-kink formula. |
| `GeneralFiniteNormalSection.lean` | 20 | Literal continuous bounded plane-field input, actual section, zero-source/image maps, full classification, locations derived from boundary/hole values, and finite cardinality. |

`jointPush sign : C(SourceDisk n × NormalDisk, Space sign)` is constructed by
closed-cover pasting on the same `Option (Fin n × Bool)` pieces used by the
actual core. Its local pieces are the already proved `localSheet`, with the
actual finite quotient inclusions. The seam equalities are proved for every
normal value. A variable section is the continuous composition
`x ↦ jointPush sign (x, σ x)`.

`pushOff_zero` identifies its zero section with the literal `coreDisk sign`.
`pushOff_outerCircle` and `sectionPush_outerCircle` retain the full normal
parameter in `FiniteKinkPlumbing.outerMark`; they are not only center-circle
statements. `sectionPush_on_holePiece` gives the actual whole-hole formula.

## Exact intersections

For `w : NormalDisk`, with nonzero underlying plane value, define
`crossing sign w a := pushOff sign w (sourceCenter a)` for
`a : Fin n × Bool`. The opposite-sheet core source is
`displacedCorePoint sign (a.1, !a.2) w`; its hole coordinate is the literal
`planeTwist (sign a.1) w`.

`pushOff_eq_core_iff` proves that these are every source-pair intersection
of the constant push-off and core, including all outside/local and seam
cases. Distinct kink indices are separated using the actual sigma quotient
inclusion. `crossing_injective` proves that the `2*n` image points are all
different.

For a bounded continuous section `σ`, the minimal crossing-value assumption
`∀ a, σ (sourceCenter a) = w` gives the exact classification

```
sectionPush sign σ x = coreDisk sign y ↔
  (x = y ∧ (σ x : Plane) = 0) ∨
    ∃ a, x = sourceCenter a ∧ y = displacedCorePoint sign (a.1, !a.2) w.
```

The stronger literal assumption that `σ` equals `w` on every complete closed
hole gives `disjoint_zero_image_crossings`. Together with finite section
zeros, `ncard_intersections` proves the actual image-intersection cardinality
is `number of zeros + 2*n`. Core injectivity on the zero set is also proved.
These desired intersection/separation/cardinality conclusions are not inputs.

For zero kinks, `sectionPush_eq_core_iff_zero` proves the diagonal-zero formula
directly from the actual outside inclusion, without selecting any nonzero
reference normal.

The plane-field interface only assumes continuity on the source closed disk,
the actual norm bound, and the stated whole-hole constant values. Nonzero
outer-boundary values imply `zero_norm_lt`; hole values imply
`zero_far_holes` and `zero_mem_outsideBase`. Thus these locations are derived.

## Scope and checks

This is an unsigned geometric classification and cardinality theorem. It
does not compute derivative signs, a signed intersection sum, normal-index
invariance, a preferred longitude, or a framing. A future signed-count
consumer still needs actual chart germs and the signs at every kink.

`source-freeze.json` records all four final proof hashes. `verify.py` rebuilds
fresh objects with official Lean 4.35.0 and checks all 63 public declarations,
the complete import-header dependency hashes, configs and freeze consistency.
The author gate passed: all four complete sources have empty diagnostics,
the 63 queries use only `Classical.choice`, `Quot.sound`, and `propext`, all
4,074 actual import-header sources and 4,111 tracked hashes remain unchanged,
and there are no forbidden tokens or unresolved imports.
The actual terminal result is recorded in `evidence/verification.json`.
An independent peer review is required before integration.
