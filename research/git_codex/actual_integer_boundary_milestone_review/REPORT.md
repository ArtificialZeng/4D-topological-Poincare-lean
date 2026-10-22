# All-integer model/native boundary index: scoped semantic review

**Mathematical verdict: PASS in the exact two target scopes; no concrete defect found.** Both final gates now have actual successful receipts. Native verifier002 supersedes the preserved failed first verifier; the latter is never counted as success.

Reviewed declarations:

- `ActualIntegerWholeBoundaryIndex.integerWholeBoundaryIndexTarget_holds` and expanded `original_integer_whole_boundary_consumer` (author `bea7b2575bd797fc79d4372af77643ade75b0d03`).
- `ActualIntegerNativeBoundaryIndex.integerNativeBoundaryIndexTarget_holds` and expanded `original_integer_native_boundary_consumer` (current source-bound root candidate).

## Independence and evidence limits

The reviewer authored the all-integer quotient **specification**, including its explicit Householder/right-inverse/bottom formula, and reviewed earlier unit-Euler assembly. The reviewer did not implement C1's quotient or native transition, root's model/native index proofs, universal readout/winding, source-power/composition or rectangle clock. This is an implementation/assembly-independent review with specification participation disclosed; it is not fully specification-independent and does not reconstruct the whole dependency library.

Twenty selected source/object/successful-receipt/log rows bind the exact targets, consumers, mathematical assemblies and directly used suppliers. No Lean rerun, dependency-bank hash/census, foreign write, Git/index operation or new model call was performed. The final native gate002 is included explicitly. The direct native-transition supplier is sealed at `71db597a7aaf36b9c725c96d8736526684e6dc7a` (ALL67), with its selected proof bytes checked against that Git source.

## Exact interface table

| Interface | Verdict | Code fact / boundary |
|---|---|---|
| Original radial source and all integers | PASS | For every `0<τ<1`, model target chooses ONE `b` with pointwise `b z = boundaryPoint τ z`, before quantifying over **all** `m:ℤ`. |
| Actual disk-normal quotient readout | PASS | `multiReading` is the fixed actual-derivative Householder map; its kernel is `range(fderiv multiPatch)`, with an explicit right inverse. It is not the sheet-normal projection. |
| Entire model boundary, including vertices | PASS | Literal bottom formula equals universal readout on integer phase power; both vertical edges and the top are exactly `−I`, consistently at every corner. |
| Model winding `−m` | PASS | The actual readout loop has winding `−1`; source power multiplies by every integer and the original rectangle clock has winding `+1`. No single-zero/multiple-zero excision shortcut is used. |
| Native physical derivative and source scaling | PASS | `PatchDisk` carries true point/derivative/chart/source identities. Actual range factorization uses the genuine inverse-source derivative and ε-scaled native chart derivative. |
| ANY actual supplied real-linear normal coordinates | PASS | `e` is the given actual total normal trivialization, `baseSet=univ`, `IsLinear ℝ`; no preferred coordinate system or orientation is substituted. |
| Native factor, kernel and continuity | PASS | `actualTransition = nativeLinear ∘ multiRightInverse`, genuinely bijective, jointly continuous over the WHOLE rectangle; the same original point and quotient are used. |
| Fixed orientation reference and native winding | PASS | `originalCorner` is literally `(0,0)`, independent of m. Actual GL contraction gives `−orientationSign(actualTransition at originalCorner)*m`. |
| Frozen/raw types and kernel evidence | PASS | Model ALL8/3, 1 generated, 0 private; native ALL6/3, 2 generated, 0 private. Both accepted gates have zero warning lines and std3/safety, including exact raw types. Failed verifier001 remains retained, never accepted. |
| Original-data global insertion and prescribed relative integer | MISSING in these scopes | Native target still takes genuine `PatchDisk` geometry and actual e. It computes native e1 perimeter index, not the complete original prescribed NEW/OLD quotient/excision formula. |
| Arbitrary framing correction/zero framing/embedded disks/DET | MISSING | No iteration, globally calibrated correction parameter or zero-framed embedded disk is asserted here. |

## Model loop: the quotient is retained, not replaced by an ellipse

C1's frozen `multiReading m q` uses the actual u/v columns of `fderiv (multiPatch m) q`. Its same source/normal object is retained in `actualModelBoundary_value`. On the bottom, `Rcircle_bottomReading` uses the exact identity

```
(Circle.exp(2π*flatTime u))^m = Circle.exp(angle_m m u).
```

The universal readout is the actual complex formula

```
re = -sinθ*cosθ / den,
im = -1 + sin²θ / den,
den = sqrt(1+sin²θ/4) * (sqrt(1+sin²θ/4)-sinθ/2).
```

An ellipse is used only in an explicitly constructed, everywhere nonzero loop homotopy (`readingHomotopy`), then a genuine positive stretch and half turn. It is not asserted to be the actual disk quotient. This correctly differs from treating an auxiliary sheet-normal ellipse as the physical quotient itself.

`actualModelBoundary` is `(Rcircle ∘ sourcePower m) ∘ (rectangleClock ∘ b)`. If a frontier point is bottom, its exact actual bottom value is used. Otherwise actual side classification gives left/right/top; the clock is 1, whose integer powers remain 1, and the readout is `−I`. This covers m=0, negative m and both bottom vertices; no frequency positivity assumption is present.

The clock is continuously pasted from the true bottom phase and three constant edges. `ClockWinding` constructs an actual real argument along the original source circle: fixed on its upper traversal and running from 0 to `2π` on the lower traversal. Thus the clock degree is `+1` for the exact given radial formula. The theorem does not claim the same index for an arbitrary oppositely oriented boundary homeomorphism: the pointwise radial law is used.

Actual winding composition/source-power laws reuse the existing `integerWinding`, with whole real lifts and integer endpoint displacement. They do not define a new desired degree or assume the conclusion. Combining `−1`, integer m and clock `+1` gives `−m` without an argument about how many interior zeros exist.

## Native transfer: same derivative, same base, arbitrary real coordinates

`PatchDisk room τ ε m d` is explicitly geometric: ε positivity, actual source/chart membership, actual model point identity and the **literal actual mfderiv equality** including the original inverse-source derivative. There is no normal-index or successful transition field.

`IntegerNativeKernel.actual_derivative_factor` factors the true derivative through ε-scaled native chart push and the actual multiPatch derivative. Surjectivity of the inverse-source derivative removes that final factor from the range. Native push is bijective by ε>0 and the real local chart differential; these facts give the actual native quotient kernel, rather than a formal copy of the desired model normal space.

`nativeLinear` reads that actual quotient using the caller's `e.linearEquivAt`. Its kernel equals the model `multiReading` kernel. Composing nativeLinear with the explicit model right inverse then gives a genuine real CLE and the all-vector equality

```
nativeValue G e q w = actualTransition G e he hlin q (multiReading m q w).
```

Continuity is derived through the actual tangentMap, native pullback topology, actual point equality, true quotient map and the given continuous trivialization. It is not a coordinatewise replacement topology. The proof requires only real linearity, as it must: a reversing real coordinate change is accounted for by the orientation factor.

The broader C1 transition target retains global `d` smooth/rank/interior assumptions, but its actual helpers do not use them beyond the true local `PatchDisk` data and actual e. The final native-boundary target uses these weaker sufficient local inputs directly. This is not an omitted desired success condition or an extra `Boundaryless` assumption.

## Orientation at the fixed original corner

`boundaryBase b` is the literal `planeOf (b z)` in the original closed rectangle; its membership proof does not alter the point. The native loop is `varyingLinearLoop actualTransition ... (boundaryBase b) modelLoop`, so the pointwise value proof changes neither b nor the native source point.

The continuous GL family extends over the whole convex rectangle. Its explicit contraction to `originalCorner = (0,0)` gives a homotopy through invertible real maps. The generic real-linear winding naturality theorem then gives orientationSign at that exact corner times the model winding. Rewriting `−m` gives the displayed native formula, with no favorable sign selected and no frequency-dependent reference zero substituted.

This is not an assertion that `multiPatch (-1)` equals the old Bool-mirrored positive model, nor that coordinate orientations for independently chosen global inserted disks are already matched. Those are different consumer questions.

## Honest remaining interfaces and verification history

The model milestone is a full all-integer quotient-boundary calculation. The native milestone is conditional only on its explicit actual patch geometry and supplied actual normal coordinates. It is not yet the original physical prescribed section integer comparison: actual arbitrary-m global insertion, old/new coordinate matching, literal prescribed numerator/denominator traces and original source excision must be supplied by their own producers.

No statement here extends the modified disk's old `OpenWholeCollar` package for iteration; no nowhere-zero section of the whole disk, zero framing, embeddedness, Whitney move, DET, Casson standardness or final Poincaré conclusion follows from these two targets.

Model verification has six recorded attempts with two retained failures (initial target dependency path and a core namespace qualification); accepted current target/core/raw/gate logs have zero warning lines. Native Core001's actual compiler failure is retained and superseded by Core002; its first verifier001 target-comparison failure is separately retained. Current-source `AuditIntegerNativeBoundary-002` now genuinely passes the full polymorphic raw-type check, named frozen-target check, ALL6/3 (2 generated, 0 private) std3/safety gate, with zero warning lines. The native packet records six attempts with two retained failures. `REVIEW.json` and `SOURCE_PINS.json` bind this accepted final snapshot.
