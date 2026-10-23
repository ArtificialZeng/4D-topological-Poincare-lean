# Original family sheet fibers

Task CX-ACTUAL-ORIGINAL-FAMILY-SHEET-FIBERS. Author: Codex A.

## Exact result

`Poincare4D.ActualOriginalFamilySheetFibers.originalFamilySheetFibersTarget_holds` (import `OriginalFamilyFibersCore`) has the complete original149cf500 telescope. It produces ONE final family of `ProtectedGenericDisk (W i).collar (F i) (N i)` and preserves all prior protected germs/relative replacements, original-circle and actual-frontier avoidance, whole-lens cross-parameter and source-hit finiteness, fixed-original-sheet finite/complementary hits, and whole-lens family mixed exclusion. On that SAME family it adds the literal third clause of `originalInteriorSheetPosition`:

```lean
∀ i, ∀ q ∈ originalInteriorSheetPairs (Bfinal i).beta (normalSlice O T a),
  ∀ z ∈ planeCoordinates⁻¹'lens,
    (Bfinal i).beta z = (Bfinal i).beta q.1 → z = q.1
```

Here q is disk parameter × sphere parameter. The competing source z ranges over the ENTIRE original closed lens. The finite working residual is only an internal transversality/capture device. There is no new successful family, Position, unique-fiber, finite-hit, or avoiding-map assumption. The original RichBoundaryGeometry, arc geometry, and pairwise original-boundary disjointness remain exactly as in149cf500.

## Actual proof

1. The new controlled mixed-triple leaf consumes the existing genuine finite cover, master family, stability ball and finite choice. Its finite union of closed bump supports is compact and lies in the permitted source U. For a closed target obstacle H with d(U) disjoint from H, compact parameter tube continuity gives an actual smaller parameter ball on which the whole support still avoids H. Outside that support the master map is literally unchanged. The selected map therefore satisfies `∀ z y, y∈H → (β z=y ↔ d z=y)`. Neither successful chart packets nor successful avoiding parameters are added to the original task.
2. For disk k in the already proved149 family, H is the finite union of all other disks' WHOLE closed-lens images. It is closed because the source lenses are compact and X is T2. The149 whole-lens mixed exclusion puts both points of every self/sheet mixed triple in the complement of H. Intersecting the original permitted source with the preimage of this complement supplies the controlled leaf. Native mixed transversality is recovered from the149 complementary native tangent ranges; no additional transversality premise is introduced.
3. The resulting step removes every self/sheet mixed triple on the whole lens while preserving every other-disk target fiber pointwise. A finite induction retains all previous unique fibers, all cross conditions, the full family mixed exclusion and the original protected/relative outputs. The full original sheet position is assembled by its literal three clauses.

## Genuine downstream consumer

`originalFamilySheetFibersConsumerTarget_holds` (import `OriginalFamilyFibersConsumer`) retains every primary output. For ANY already specified family α_i having the existing round formula, continuity, corner-complement smoothness and rank properties, it constructs the SAME `δ_i = roundDiskMap (Bfinal i).beta (α i)` and all standard round regular/finite-hit/exception-avoidance fields plus the actual `FamilyPosition` record for `originalSphereMap O T a`, with the literal exit `-Complex.I`. It invokes existing `actual_round_start_data` and `actual_original_round_exit_data` on the SAME β and α; it does not choose another disk or another round map.

## Verification and boundaries

Exact frozen original Target and separately written pre-proof RawType, expanded full raw consumers for all three targets, source-bound official Lean4.35 receipts, and all-owned transitive standard-three/safety audit are recorded in VALIDATION.json. All 11 final modules have exit0 and zero warnings; ALL25/private0/generated13 and all three exact raw checks pass. Every one of the 6 failed attempts is retained. Suppliers were reused, not rebuilt or edited. This is an author proof packet, not an independent semantic review or whole-library fresh build.

Remaining: preserve/assemble the particular upstream α witness and its admissibility when using the conditional consumer; original protected-Q geometry and complete common-cleared native family assembly; embedded Whitney disks, DET, infinite Casson and the original full theorem. No smooth embedded Whitney move or completed DET is asserted.
