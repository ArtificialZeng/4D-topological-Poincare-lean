# Independent review: finite marked normal section

**PASS.** I independently read the complete final proof text of all four
sources, checked their changes from the provisional copies, and ran official
Lean 4.35.0 on every complete source into fresh peer-owned objects. All 81
public declarations were independently scanned and queried. There are no
mathematical or implementation repair requests. No author or canonical proof
source was modified.

## Exact reviewed sources

| Source under `research/finite_marked_section/` | Public declarations | Frozen SHA-256 |
| --- | ---: | --- |
| `FiniteMarkedField.lean` | 40 | `4861d78b829d0c57ceac7c23aa17ac59c05f1e35327834c6631aa49e1001e91e` |
| `FiniteMarkedRegularity.lean` | 14 | `27f53229db9006bfc55a25016346d3b34fb7212906110227532c1eb104885d5d` |
| `FiniteMarkedBoundary.lean` | 16 | `315dd142a441f203ba8976f312279820bbfdddd506235e839661d0ac07bd7909` |
| `FiniteMarkedPushOff.lean` | 11 | `1fa145dacbc20651c0ea41960d3566aeda56d21e2ac5c408afa075abf4f2027b` |

The authors are `root` and `supported_avoidance`. The reviewed sources use
the already verified canonical corrected-section, physical-chart, normal-index,
and signed-count results as dependencies. Those dependencies are hashed, not
claimed as new independent review results here. My own standard Kirby
reference is not included as a new peer-reviewed result in this batch.

## Mathematical audit

### Field and protected region

The cutoff is the actual continuous function

```
λ(z) = min 1 (max 0 ((outerRadius n - ‖z‖)/2)).
```

It equals one on the closed ball of radius `4*n+2` and zero on the entire
outer sphere of radius `4*(n+1)`. The two roots of the k-th factor are the
explicit points `4*k ± (3/2)*I`, multiplied by this cutoff. All these points
and every radius-3/8 hole neighborhood are strictly inside the protected
ball. Consequently `normalField_inner` is equality with the complete old
field, including its blending and normalization, rather than equality of
only zero sets or signs. `normalField_hole` gives the same complex value
`w` throughout every full hole neighborhood.

Outside the protected ball the old hole weight is proved zero. Every moving
root has norm strictly less than the inner radius, so neither factor can
vanish there. Combining this with the exact inner equality proves the
complete all-plane zero classification for every nonzero complex `w`.
There is no assumed target zero set or target index.

The positive denominator is `max 1 ‖productField‖`, so division is genuinely
continuous and the actual normal field has norm at most `‖w‖`. Its bounded
subtype section and its joint dependence on the source point and the full
closed normal disk are established. `w=0` is handled by the exact zero-field
formula; it is not passed to a theorem requiring a finite regular zero set.

### Complete zeros, germs, and index

For `w≠0`, the closed-ball zero subtype is actually equivalent to the finite
label type `Fin n × Bool`; the source positions are distinct and lie in the
interior. Thus there are exactly `2*n` normal zeros. Their actual field
germs agree with the old field on neighborhoods, and
`HasFDerivAt.congr_of_eventuallyEq` transfers the derivatives, not merely
their prescribed signs. Nonzero derivative determinants and the signs are
inherited from those actual derivative formulas.

The native finite sum is transported along the actual zero-subtype
equivalence. It gives

```
normalIndex (outerRadius n) (normalField sign w)
  = -2 * ∑ k, (if sign k then -1 else 1).
```

No `finsum` value for an infinite zero set is used. The construction is only
claimed globally continuous: min/max transitions are not silently asserted
globally smooth. Differentiability and regularity are proved at all the
relevant zeros.

### Entire boundary, including zero and the closed disk edge

On the actual outer sphere, every quadratic is exactly `z²/9` and the old
blend weight is zero. The proof then calculates each factor as its positive
radial factor times the actual positive complex phase to exponent `+2` or
`-2`. It proves the finite product exponent algebra, computes the product
norm, and cancels the positive radial factor using the actual denominator.
The inequality `outerRadial n≥1` covers the empty product as well.

The resulting equality is pointwise for **all** complex `w`; it is not just
a winding equality or a nonzero-normal statement. For the bounded section,
the subsequent actual `sectionPush_outerCircle` formula and
`markingTwist_normal` give

```
push sign w (outerSource n z) = correctedMark sign (z,w).
```

The function-level `push_boundaryMap_eq_correctedMark` covers the entire
closed outer solid-torus parameter space. In particular, zero normals and
the closed normal-disk boundary have not been omitted.

### Actual push-off intersections and general fixed-boundary comparison

The constructed push is the actual `FiniteNormalPushOff.sectionPush`, and
it is identified with the actual `fieldPush`. The actual intersection
classification gives `2*n` zero-image points and `2*n` cross-sheet points,
without duplicates. Therefore `ncard_intersections` is exactly `4*n` for
nonzero `w`; it is not a count of parameters with unproved injectivity.
The native actual-image signed count is zero because the computed normal
index cancels the cross-sheet contribution. The chart-read theorem uses
the actual inverse-coordinate derivative frames in any containing chart
of the previously proved physical interior atlas. It does not assert
invariance under arbitrary unproved ambient chart changes.

The final theorem for another field `f` keeps its natural continuity,
boundedness, full-hole constancy, finite regular zeros and literal outer
normal-coordinate boundary hypotheses. Its zero count is a conclusion. It
does not assume an index equality. The comparison reference is the actual
constructed field with boundary parameter `v`; its finite regularity and
nonzero boundary are derived. The hole parameter `w` and boundary parameter
`v` may indeed differ: fixed-boundary normal-index invariance compares
`f` with the `v` reference, while the cross-sheet count depends on the
signs and has the same value for every nonzero hole parameter `w`.

### Empty and degenerate cases

There is no `n>0` assumption. At `n=0`, the product is one, the field is the
constant `w`, the normal zero set for `w≠0` is empty, the index and actual
intersection count vanish, and the correction exponent is zero. All
boundary formulas still hold. At `w=0`, joint continuity and `push_zero`
hold, but the regular finite-intersection conclusions are correctly not
claimed.

## Scope

This batch constructs a genuine continuous family of child-core normal
displacements with the specified **entire** corrected outer marking and
proved zero signed count. It does not prove a globally smooth family, an
ambient isotopy, or a four-dimensional embedding of the joint parameter
space. In particular, different normal parameters can coincide over a
zero of the field. It does not identify the parent's Kirby-zero framing,
prove the independent actual-parent marked-pair comparison, or establish
the complete Casson-handle or original four-dimensional theorem.

## Reproduction and independent gate

Run from the workspace root:

```
python3 research/finite_marked_section_peer_review/verify.py
```

The script first requires the author gate to be an actual PASS with matching
frozen source hashes. It independently recomputes the import-header closure,
checks canonical provenance and all package configurations, verifies the
final semantic-read hashes, scans every public declaration including leading
whitespace and same-line attributes, and builds Field → Regularity → Boundary
→ PushOff into `objects/`. `LEAN_PATH` contains those peer objects before
the canonical environment and contains no author object directory. It then
queries every scanned declaration in `evidence/AxiomAudit.lean`.

- Four complete fresh-source logs: empty; exit codes zero.
- All 81 public queries: only `propext`, `Classical.choice`, `Quot.sound`.
- Actual transitive import-header source count: 5,516.
- Tracked source/configuration/provenance/checker hashes: 5,555, all stable.
- Frozen source hashes: exact matches before and after.
- Forbidden proof tokens: zero. Unresolved imports: zero.

The full result is `evidence/verification.json`; commands, environment,
all-public query list and log, before/after hashes and fresh-object hashes
are preserved beside it. The earlier candidate copies are explicitly
provisional records and were rechecked against the final frozen proofs.
