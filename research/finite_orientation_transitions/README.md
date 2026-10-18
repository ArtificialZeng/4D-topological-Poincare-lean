# Finite physical orientation transitions

Namespace: `Poincare4D.FiniteOrientationTransitions`.
All four complete proof sources are frozen; exact hashes are in
`source-freeze.json`. The development applies to every `sign : Fin n → Bool`,
including `n = 0`, without an orientation-compatibility hypothesis.

| Source, in build order | Public queries | Frozen SHA-256 |
| --- | ---: | --- |
| `FiniteSeamCharts.lean` | 15 | `733666aa1a12a1221ef8a8bb8f435cf86feb1716010cb27e664fba5a66fd6259` |
| `FiniteOrientationTransitions.lean` | 20 | `2892ccbe643aced8ad01dc0b3f4a2fdf1673815c85eee04b08c5110a50fb8aef` |
| `FinitePhysicalInteriorCover.lean` | 10 | `9f8ad68deb21a2f9a704a6fcd907e0abc223df3b10a159fbde6cbb42953107dd` |
| `FiniteFrameTransport.lean` | 5 | `2ca03d54f18e8b5d5319d5772b38781e61d63df1fe8d7481c4423f113613b242` |

The 50 queries include all 47 explicitly named source declarations (including
the `ChartIndex` inductive type) and its three constructors. Private/local
declarations and generated recursors are not counted as new public theorems.

## Actual seam maps

The existing `FiniteNormalGerms.localChart` and `outsideChart` supply the two
strict physical chart families. A complete interior cover additionally needs
the genuine seam charts, which are constructed here.

The **entire** original seam source is used:

```text
portRadius - 1/32 < norm z < portRadius + 1/32,
norm w < normalRadius.
```

For every finite label `(k,b)`, `finiteSeamMap` transports the original actual
one-kink seam map through `FiniteKinkGeneratorTubes.oldMap` and `actualMap`,
both previously proved open embeddings from the actual common quotient.
The whole local patch is present in the common model. On the high side,
the old base `center b + z` lies in the common corridor: its real absolute
coordinate is less than `11/8` and imaginary absolute coordinate less than
`1/2`. This is proved from the actual seam bounds, for both port sides.
The map is thus defined on the **whole source**, including `norm z = R`.

`isOpenEmbedding_finiteSeamMap` follows from the actual common coordinates;
no desired openness or chart data are supplied as fields. The low and high
formulas are exact:

* Low: the labelled actual local inclusion of `tubeMap (sign k) b (z,w)`.
* High: the actual outside inclusion with physical coordinates
  `(FiniteKinkPorts.center (k,b) + z, w)`.

The exact source point at every port is also constructed; full angular and
normal parameters are preserved. This proves coverage of the actual seams,
rather than treating strict local/outside regions as a cover.

## Exhaustive affine transitions

`ChartIndex n` consists of `localPiece k`, `outside`, and `seam (k,b)`.
Each source is an actual open subset of the real four-dimensional space
`Ambient = ℂ × ℂ`; `chartMap` is proved an open embedding for every index.

`chartMap_overlap_transition` proves the actual coordinate equation for
**every pair** of these chart indices, not just selected centers:

```text
chartMap sign i p = chartMap sign j q
  → q.val = transition sign i j p.val.
```

The transition's linear part is the actual signed swap (or identity) for
local/seam overlaps and identity otherwise. The outside/seam offsets are
exactly `±(FiniteKinkPorts.center (k,b), 0)`. Translations affect no derivative.
Different local indices cannot collide by the actual local inclusions.
Different seam labels cannot collide: injectivity of `actualMap`, followed
by `oldMap`, gives equality in the actual disjoint sum of one-kink spaces,
then the original seam-label theorem. Local/outside images are disjoint by
the full adjunction collision criterion and the proved trace avoidance.
These facts account for all nine index-family combinations.

The actual signed swap has real determinant `+1` for either sign, as already
proved in `PlumbingPushOffLocalSigns`. Therefore `hasFDerivAt_transition`,
`det_fderiv_transition` and `positive_actual_overlap` prove that each complete
overlap has the displayed affine coordinate formula and determinant **1**.

## Coverage and actual derivative frames

`union_chartMap_ranges` proves

```text
(⋃ i, range (chartMap sign i)) = (FiniteKinkBoundary.boundarySet sign)ᶜ.
```

It uses every quotient representative. An interior local representative is
in the strict cross or one of the two actual port faces; the latter uses the
new seam map. An interior outside representative is strictly away from all
holes or lies on an actual port face. Every new chart image is separately
proved outside the entire literal boundary. No positive-count hypothesis
is used, and the zero-kink instance has only its outside chart family.

`actual_overlap_frames` additionally transports two actual differentiable
coordinate maps meeting at an overlap. It proves their images still meet
at the other coordinate and that the actual ordered derivative frame has
the same real determinant and the same `PlumbingFrameTransport.frameSign`.
The derivative assumptions are on these actual coordinate maps; no index
invariance is postulated.

## Verification

From the workspace root:

```text
python3 research/finite_orientation_transitions/check.py \
  FiniteSeamCharts FiniteOrientationTransitions \
  FinitePhysicalInteriorCover FiniteFrameTransport
python3 research/finite_orientation_transitions/verify.py
```

Official Lean 4.35.0 author gate: **PASS**. All five frozen research
dependencies and all four complete new sources were freshly compiled into
`evidence/objects`, with empty diagnostic logs. All 50 public queries use
only `propext`, `Classical.choice`, and `Quot.sound`. All **5076** actual
header-import source hashes and configuration/freeze/checker hashes remained
unchanged; forbidden-token and unresolved-import checks are empty.
The complete evidence is `evidence/verification.json`, `AxiomAudit.lean`,
per-file logs, environment, declaration list, and before/after manifests.
This is the author gate, distinct from independent review.

Minimal raw research dependencies are the four frozen finite normal-push-off
sources and `FiniteNormalCharts` (five sources total). `FiniteZeroGerms` is
not imported because none of its zero-specific claims is required here.
All exact raw dependency hashes are recorded in the freeze manifest.

## Scope

The certificate concerns the complete **intrinsic interior physical chart
families** of the actual finite quotient, with its existing topology. It
does not assert differentiability or oriented compatibility of arbitrary
previously chosen compact half-space charts at lateral boundaries or
corners. It does not assert preferred framing, ambient isotopy, a global
relative intersection invariant, or the original four-dimensional recognition
theorem. Canonical modules, all frozen references, and configurations were
not modified.
