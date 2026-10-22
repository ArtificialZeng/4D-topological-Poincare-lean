# Original retained-torus transverse meeting

**Status: the frozen complete original target is PROVED.** Official Lean 4.35.0; no `sorry`, new axiom, unsafe/partial implementation, or target-strengthening premise is used.

Import `RetainedMeetingCore`, namespace `Poincare4D.ActualRetainedTorusMeeting`:

`originalRetainedTorusMeetingTarget_holds : originalRetainedTorusMeetingTarget`.

## Exact original consumer

The original data are `T`, `NoTerminalVertices T`, actual level-one vertex `v`, marked-chart index `j`, rotation `β`, and `0 < δ < π`. The target internally selects one rounded native C∞ immersed sphere σ in the **same** `ieSet T v`, together with its original `d, ε, a, b, θ, ell`.

For every `u : Circle` and `2δ < t < 2π−2δ`, it produces an original sphere point p with

- `|CompressionSphere.sh p| < a`, `cylDir p = u`, and `θ(sh p) = t`;
- `σ p = originalTorusMap T hT v j (u, β * Circle.exp t)`;
- uniqueness among sphere points satisfying precisely those three **central-cylinder conditions**.

For any actual native smooth two-dimensional source Y (charted by the existing E2 model), map `f : Y → ieSet T v`, and point s, the only meeting inputs are:

1. the given original torus point equals `f s`;
2. the ranges of the actual original torus derivative and `mfderiv f s` are `IsCompl` at that same ambient point.

The output is the literal same ambient meeting `σ p = f s` and actual native `IsCompl` between the range of `mfderiv σ p` and that same original `mfderiv f s`.

The original torus is the actual given chart map

`originalTorusMap q = (ieMarkedChart T v hT j).toPartialEquiv ((q.1:ℂ),(q.2:ℂ))`.

The already-proved `incoming_marked_chart_unit` identifies these points with the literal original `innerTorPoint`; the chart is not an invented replacement torus.

## Genuine tangent-plane transfer

`RetainedTorusParameter` proves the original torus map is native smooth. Its entire unit torus lies in the actual marked chart source by the existing original annulus theorem; chart-source success is not a new original premise.

The source parameter map is exactly

`R(u,h) = (u, β * Circle.exp (θ h))`.

Its native derivative is surjective. The first factor is the actual identity, and the second uses the already-proved genuine angular local inverse together with the exact derivative of the original open-height inclusion. This does not supply an arbitrary successful native isomorphism or assume a global circle-angle inverse.

`RetainedCylinderRange.cylinder_derivative_range` then proves

`range (mfderiv σ (P q)) = range (mfderiv originalTorusMap (R q))`.

Here P is the exact old sphere cylinder parameter from the sealed C2 native geometry producer. The proof uses **both** actual surjective source derivatives, the full open-cylinder identity `σ ∘ P = originalTorusMap ∘ R`, and two native chain rules. It uses the underlying `LinearMap.range_comp_of_range_eq_top`, which works on the actual native tangent spaces without inventing a normed tangent identification.

`RetainedMeetingCore` obtains all geometry from the genuine rounded-sphere and native-cylinder suppliers, chooses the true unique trimmed height, and specializes this plane equality. The supplied original `IsCompl` condition then transfers directly. No extra iso, germ, cap-avoidance, sign, successful rank or transverse-meeting certificate is inserted into the frozen raw target.

The physical four-dimensional target keeps its original halfspace model. Boundarylessness is used only in the genuine standard source inverse-function suppliers; it is never assumed for the original ieSet.

## Duplicate-work check and fixed suppliers

The narrowly inspected `ba52d2b36422c70367417543f2f09a5307c522e6` / C2 `actual_native_original_sheet_index` proves an actual regular-band two-sphere endpoint/germ and orientation-index comparison. It is a different original-space/surface consumer and contains no incoming-ieSet rounded compression sphere or original torus parameter transfer. It was not re-audited or imported for this proof.

Actual direct suppliers, source/object/success-receipt and first-resolution hashes are in SOURCE_PINS:

- `b9913d11e9b5445e5d5ae9c241e267befb5681f2`: `RetainedMain` and `RetainedPhase`, actual full cylinder and actual circle local inverse.
- `b3f30fd21f631a52dc4ba1bc7a60033318aab777`: `RoundedCompressionMain`, original native smooth immersed sphere and actual clock/profile markings.
- `6dfeefbf4f494e889eca8b64dde42e79a367a1f4`: C2 `NativeRetainedCylinderMain`, literal original sphere P, smooth/rank and height/direction recovery.

No supplier, reference library, or foreign worktree was modified or rebuilt. No model was launched.

## Kernel, safety and exact receipt evidence

- The corrected raw `RetainedMeetingTarget-002` was compiled and source-frozen **before** proof. Its mathematical statement was unchanged afterwards.
- `RetainedTorusParameter-003`, `RetainedCylinderRange-005`, and **`RetainedMeetingCore-002`** are the actual successful intermediate/full producers.
- **`RetainedMeetingConsumer-001`** repeats the entire original frozen telescope and conclusion literally. Its body is byte-checked against the target, and its axioms are exactly `propext`, `Classical.choice`, `Quot.sound`.
- **`RetainedMeetingAudit-001`: ALL14 / 5 mathematical modules**, including **3 generated / 0 private**. Every declaration is enumerated by owned module origin with no private/generated exclusion. All dependencies are within the standard-three allowlist; owned axioms, unsafe, partial and `implementedBy` are rejected.
- **4 accepted style warnings**: two `letI` suggestions in `RetainedTorusParameter` and two in `RetainedMeetingCore`. No warning is hidden or dropped from accounting.
- **14 compiler attempts, 6 successes, 8 failures**, all source snapshots/logs/receipts retained; no watchdog kill. Repairs concerned instance elaboration, a prematurely attempted dependent module, tangent-space normed-instance inference, and explicit unfolding of local function aliases. No mathematical premise was added to fix these errors.
- Live 240-second / 5-GiB watchdog remains enabled.

`environment/finalize.py` validates current accepted source/object/snapshot/log/environment-archive/receipt bytes, first resolution, the frozen target, literal body equality, and actual gate counts. The manifest excludes objects and caches and preserves all attempts.

## Exact limits and real remaining consumer

This proves a given original **central** torus/surface transverse meeting is retained as a native transverse meeting on the same original σ. It does not prove the sphere has only that meeting globally: the other cap may also meet f, cap interiors may coincide, and the two poles may have the same d(0) image. The sphere is immersed, not embedded or self-transverse.

No orientation index is assigned: native coordinate local diffeomorphisms alone do not justify sign +1. Actual cap/surface intersection perturbation and the signs/Whitney-loop ledger in original Lemma 4.2 remain separate. No geometric dual sphere, embedded Whitney disk, DET, Casson standardness or final Poincaré completion is claimed.
