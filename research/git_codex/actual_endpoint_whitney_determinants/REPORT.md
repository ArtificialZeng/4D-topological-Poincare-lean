# Actual endpoint Whitney determinants — sealed proof result

PASS for the exact frozen raw endpoint statement in `source/EndpointWhitneyTarget.lean:53`. Official Lean 4.35.0 compiled the final theorem, the expanded raw consumer, the original A-only consumer, and the direct SAME-W gluing consumer. `AuditEndpointWhitney-001` passed all **38 declarations / 8 mathematical modules**, including **0 private and 5 generated/internal declarations**, with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), no warnings, and no owned axiom/unsafe/partial/implementedBy declarations. The exact target-with-parameters check passed. The target bytes remain those frozen before the first proof attempt.

## Exact statement and consumer

Namespace: `Poincare4D.ActualEndpointWhitneyDeterminants`.

`forwardNormalReading E t` is the actual derivative of the second original tube's `ambientNormal Q S`, at `A.arcs.leftExtension t`, applied to that SAME original forward arc velocity. `endpointDelta E t` is the literal E2 determinant of this reading and `canonicalSecondNormalReading E t`. The latter is the actual native pushforward of the SAME selected γL's canonical sphere-cross field, transported only after the proved SAME-point equality.

The final theorem `endpointWhitneyDeterminantsTarget_holds` is in `source/EndpointWhitneyFinal.lean:28`. For η = min(1,F.width/8), it proves:

- η > 0 and δ(0) ≠ 0, δ(1) ≠ 0 at the literal original intersections.
- Genuine native continuity of δ on `[0,η)` and `(1−η,1]`, including the endpoints.
- δ(t)δ(0) > 0 throughout `[0,η)` and δ(t)δ(1) > 0 throughout `(1−η,1]`.
- `SingleSignPositiveCorners W ↔ δ(0) * δ(1) < 0`.

`SingleSignPositiveCorners W` means one actual σ∈{1,−1} multiplies the SAME canonical lower quotient class, and for **every** physical near-zero or near-one time it is a positive real multiple of that corner's original prescribed column 1. Its windows are exactly `t∈(0,1), t<F.width/8` and `t∈(0,1), 1−t<F.width/8`; the midpoint appears only to prove the converse from these nonempty windows, never as the final sign premise.

The concrete gluing interface is `positive_corners_of_opposite_endpoint_determinants` in `source/EndpointWhitneyConsumer.lean:60`. It takes the existing W and the **visible** inequality `endpointDelta E 0 * endpointDelta E 1 < 0`, and returns the single σ and both families of actual positive quotient equations. `expanded_endpoint_whitney_determinants` expands the unchanged raw target; `original_endpoint_whitney_determinants` internally consumes the original A-only open-edge geometry producer and preserves its same selected γL/γR, tubes, A and W, together with both all-real arc identities.

## Actual proof mechanism

1. `EndpointNormalAlgebra.lean` proves the literal E2 determinant of an independent pair is nonzero, and proves injectivity of NS∘L from injectivity of L, injectivity of the paired actual normals (NT,NS), and NT∘L=0.
2. `EndpointDeterminantGeometry.lean:76` supplies those hypotheses at 0 and 1 using the original `TubeArcData.meet₀/₁` and `transverse₀/₁`, `paired_normal_linear_injective`, and the true normal-kernel/slice-range theorem. It maps the SAME native independent pair `[γL′,canonicalNativeNormal γL]` through the actual first-sheet derivative. The source rank input is used only at points of `[0,1]`. There is no new independent-pair, determinant, or sign-success premise.
3. `EndpointNativeContinuity.lean` derives membership in the actual original second tube from the original zero/reflected-one corner chart sources, including t=0 and t=1. Both readings are continuous by genuine tangent maps into the native TangentBundle followed by the fixed E2 model projection. No globally continuous raw E4 tangent-coordinate identification is assumed.
4. `EndpointSignTransport.lean` identifies the zero reading with the already proved root `actualLowerDeterminant`, and the one reading with minus the reflected ONE43 determinant numerator. Actual nonzero corner coefficients and positive denominators imply nonzero interiors. The newly proved endpoint nonzero results close the intervals. The already proved generic preconnected/nonzero sign leaf yields the endpoint products.
5. `EndpointPositiveComparisons.lean` keeps the actual quotient equations and their nonzero corner classes. At zero, positivity after σ multiplication is equivalent to `0 < σ*δ(t)`; at one it is equivalent to `σ*δ(t) < 0`. Endpoint sign transport then proves the exact single-sign equivalence. The reflected derivative minus sign is retained.

## Evidence and provenance

`VERIFICATION.json` binds all 9 accepted owned builds to current source bytes, official compiler invocation, object, log, source snapshot, environment snapshot, wrapper snapshot, and actual exit status. Local import chronology is checked. Four failed elaboration attempts and their source/log/receipt snapshots remain intact. `SUPPLIER_PINS.json` verifies 40 selected supplier builds and 64 inherited selected pins; no library-bank rebuild or full-bank rehash was performed.

Selected pins:

- Frozen target source SHA256: `e1ca0b68bb6903e6711be5e5be14d33f2f9f24812c9bf11d09e87f6679a9f735`.
- Final source SHA256: `926a98df5eb5064d07453c931cf3a60fa2c7e2d03c7ff68a4996714cf3605479`.
- Expanded/original/direct consumer source SHA256: `1aa0a8e2db4ac606d8f89d91b8f63487f89262792e7500340158ac654899c81b`.
- Actual ALL38 gate receipt SHA256: `776deddd238127fcc9bebf979608dea0629bd799f11a92f9744dae90d073d3f1`.

Current direct suppliers include sealed ONE43, root ZERO12 (`ZeroCornerDeterminant-006`), and ZERO sign13 (`ZeroCornerSignConstancy-004`, consumer003, gate002), with canonical77/lower42 and named older geometric suppliers retained. ONE43 and all foreign sources were untouched.

Two historical provenance qualifications are explicit. The old `ActualPairedNormalProjection-011` receipt records stable source and exit 0 but lacks a contemporaneous object/log hash; its current selected source/object bytes are pinned here and consumed by ALL38, without inventing a historical object binding. The inherited canonical-sphere record likewise retains the earlier `CanonicalCellSphere` receipt004 object-hash limitation. These are historical receipt limitations, not new mathematical assumptions. Current owned builds and all 40 selected newer supplier builds have actual source/object/log bindings.

## Scope boundary

The endpoint product inequality is a genuine, visible normalized-tube determinant condition. It is **not** derived from rank or transversality. Its identification with the original globally coherent oriented or group-ring intersection coefficients remains open. The local Freedman text at printed p.437, lines 3322–3354 in the read-only source, motivates keeping this distinction: opposite intersection signs are needed for coherent θ, while extension to a nowhere-zero field is a separate framing issue.

This proof supplies two-corner positive compatibility under the exact endpoint inequality. It does not construct the full Whitney-circle section, establish a zero framing obstruction, construct a framed embedded disk, prove DET, or prove the full Freedman theorem. Independent peer review has not been performed by this author; human original-Freedman semantic certification is **NOT_REVIEWED**. No Git operation, foreign write, or new model/agent was used.
