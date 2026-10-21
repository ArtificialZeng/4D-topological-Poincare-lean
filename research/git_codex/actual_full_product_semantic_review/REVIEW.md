# Independent semantic review: the original actual FullProductExists

**Verdict: PASS for the ORIGINAL `TargetWindowProduct.FullProductExists s`, for both Boolean sides, with no remaining geometric/product/certificate input.** No concrete mathematical defect or circular dependency was found in the bounded reviewed chain. This is an independent machine semantic review, not human expert certification, integration acceptance, or a proof of arbitrary Casson standardness, DET or Poincare.

Reviewer: Codex nonauthor agent `changed_cut_adjunction_semantics`. The prior changed-cut and conditional Claude MC2 reviews were not repeated.

## Fixed candidates and exact terminal

- Positive-cell source: `592cb14bb4d5538f1506a36d9ee5cdd7be2a1d21`.
- Signed global pasting and actual adapter: `adad090dbf3356714f7e910651fefdab823f92a1`.
- Actual target cube/frontier supplier: `71a234b627b23536e25cc21497cb929b1bab8e33`.
- Actual source prism: `355012679c6eb5f9478ccb333938a5a12a16b3c1`.
- Actual frontier DS163: `9b2b1dab1a6ecbbd6f17e402a56d0cdeb667efa0`.
- Actual cube-boundary extension DS164: `44c036e0fc0e1c5f6fc66f57f438f3786628f082`.

The reviewed terminal is exactly

```lean
Poincare4D.ActualBoundaryPsi.TargetWindowSignedQuadrantPasting.actualFullProductExists
  (s : Bool) : Poincare4D.ActualBoundaryPsi.TargetWindowProduct.FullProductExists s
```

The original definition at `claude_target_window_product/source/ActualTargetWindowEndpoints.lean:205-215` is unchanged against the preexisting prefix `3bcdf3e1516699f0e8376bae1c63b5ec2e299b44` and asks for

```lean
∃ Φ : (torSurf × unitInterval) ≃ₜ targetWindowCoord s,
  (∀ m : torSurf, (Φ (m, 0) : ℝ × ℂ) =
    ((floorSurfHomeo (xor s true)).symm m : ℝ × ℂ)) ∧
  (∀ m : torSurf, (Φ (m, 1) : ℝ × ℂ) = windowR s
    ((floorSurfHomeo (xor s true)).symm (rhoSurf s m) : ℝ × ℂ)) ∧
  (∀ f : floorSurf (xor s true), ‖(f : ℝ × ℂ).2‖ = 8 →
    ∀ t : unitInterval, (Φ (floorSurfHomeo (xor s true) f, t) : ℝ × ℂ) =
      (thF' + (t : ℝ) / 2, (f : ℝ × ℂ).2))
```

`targetWindowCoord` remains the original short window with the OPEN interior of the actual target coface removed and its lateral boundary retained. `rhoSurf` remains the original `qrotTor (xor s true)` restriction; `windowR s (theta,q)=(4*pi-theta,bconj (xor s true) I*q)`. The new code does not change any of those definitions.

## PASS / MISSING / BLOCKED table

Locations without full scope prefixes refer to the fixed new modules or explicitly named pinned suppliers. There is no BLOCKED interface left **inside this FullProductExists contract**.

| Check | Result | Evidence locations | Reason |
|---|---|---|---|
| `original-contract-unchanged` | PASS | ActualTargetWindowEndpoints:205-215; TargetActualFullProduct:29-30 | The terminal has exactly the preexisting TargetWindowProduct.FullProductExists s type. The original contract file is unchanged against prefix3bcdf3e1. Its source torSurf, literal targetWindowCoord, floorSurfHomeo, rhoSurf and outer laws are not replaced or weakened. |
| `literal-cell-and-full-floor` | PASS | ActualTargetWindowCell:16-40; ActualQuarterFloorImage | cell is the original targetWindowCoord intersected with the actual closed spatial quadrant; floorDomain is the inverse original FULL floor chart, not floorQ/page alone or a range of a desired product. The cited actual quarterLift homeomorphism has both page and band cases. |
| `complete-source-quarter-and-seven-faces` | PASS | TargetQuarterBoundaryValue:17-43; TargetQuarterSourceBoundary:23-48 | The closed quarterLift square-with-corner-hole prism has the genuine floor, ceiling, inner-circle outer cylinder, and FOUR coordinate-edge faces. Source prism-to-cube boundary equivalence proves that these seven marked faces cover the required source boundary, rather than declaring them a sphere. |
| `one-real-product-per-split-component` | PASS | TargetQuarterBoundaryValue:80-188; existing outer/inner product terminals | The two real cut products are genuine original-target homeomorphisms with actual floor/ceiling and central/outer edge equations. Opposite imaginary products are built from those SAME maps using source swap, time reversal and literal target mirror. No independently fitted second face map can break a shared edge. |
| `three-actual-central-edge-clocks` | PASS | TargetCentralAxisEdges; TargetCentralEdgeMarkings; imaginary product central equations | All three q=0 intervals retain the real deleted gaps and their original floor/ceiling endpoints. Endpoint order and the mirror/time-reversal identities are proved. In particular the middle central edge runs from axisAInner to axisBInner as prescribed; no false global height-monotonicity requirement is assumed. |
| `single-compatible-boundary-selector` | PASS | TargetQuarterBoundaryValue:35-188 | Every branch of the single selector is proved equal to the actual corresponding face map, including floor/ceiling ends, outer-rim corners and all three central edges. The off-boundary fallback is not asserted continuous or used as an interior product. |
| `joint-boundary-continuity` | PASS | TargetQuarterBoundaryContinuity:16-143 | The seven source faces are genuinely closed. The selector restricted to each is the already proved continuous actual face map. Repeated finite closed-union pasting gives continuity on the whole actual marked boundary; individual face continuity alone is not substituted for joint continuity. |
| `true-ambient-frontier-producer` | PASS | DS163 ActualLiteralCellFrontier; TargetQuarterBoundaryFrontier:16-56 | DS163 proves the literal cell is the GLOBAL preimage of the true quarter cylinder under a genuine ambient two-groove homeomorphism. Cylinder interior/frontier and the original floor/ceiling/ribbon/old-cut label translations produce the actual frontier in R x C. This frontier is not defined as the boundary-map range. |
| `boundary-surjectivity-all-components` | PASS | TargetQuarterBoundarySurjective:17-117 | Every actual ambient-frontier point is covered: full floor, full rho-ceiling, complete radius8 cylinder, and BOTH inner/outer components of each coordinate cut. The split uses the actual squared groove inequality and the true product inverses. No range certificate is an input. |
| `exact-boundary-preimages` | PASS | TargetQuarterBoundaryCutPreimages; TargetQuarterBoundaryEndPreimages; TargetQuarterBoundaryOuterPreimage | Actual source preimages are proved in both directions for the full floor, full ceiling, norm8 outer cylinder, and both coordinate planes. Their proofs include every seven-face case and use the original cut/norm traces plus actual end-preimage producers. |
| `boundary-injectivity-no-extra-identifications` | PASS | TargetQuarterBoundaryInjective:18-117 | The seven-face map is injective by the exact preimage classifications and actual face injections. Inner and outer pieces of a cut are strictly separated by arch radius<=1-r versus>=1+r. Merely compatible seams or model consensus are not used as injection evidence. |
| `actual-boundary-homeomorphism` | PASS | TargetQuarterMarkedBoundary:15-27 | The continuous seven-face map is genuinely bijective onto the actual ambient frontier. Source compactness is supplied through the true cube-boundary sphere; compact-to-T2 yields a real Homeomorph with its inverse. No boundary-homeomorphism or ball-recognition certificate remains as input. |
| `source-cube-and-clock-order` | PASS | TargetQuarterSourceBoundary:12-67; ActualQuarterRectangleBoundary | sourcePrismHomeomorph is the true rectangle-prism homeomorphism, then a real-clock identity J ~= unitInterval. Cube is ((J x J) x J), and the original clock is LAST throughout. Source boundary is exactly its six coordinate faces. |
| `sup-to-complex-norm-and-origin` | PASS | 71a234b6 PortableRadialNormChange + ActualQuarterDiskSquare | Cube/square norms are the existing product SUP norms; QuarterDisk uses the genuine Euclidean complex norm. A continuous-linear-equivalence radial homeomorphism explicitly converts them, has true inverse and exact norm equations. Continuity at zero is proved by epsilon control from norm equality, not division continuity at a zero denominator. |
| `true-target-cube-and-ambient-frontier` | PASS | 71a234b6 ActualQuarterCylinderCube:17-118 | cylinderCube permutes the last clock into the window height theta=thF'+t/2 while the first square maps to the true quarter disk. cellCube is this cube composed with the inverse genuine groove flattening. Its frontier restriction is proved from the global ambient preimage equality and true cylinder boundary, not a relative frontier inside the cell. |
| `DS164-genuine-extension` | PASS | 44c036e0f ActualCubeBoundaryExtension | DS164 constructs affine cube<->closed sup-ball and cube-boundary<->sup-sphere homeomorphisms with both inverse laws. It applies the existing generic closedBallHomeomorphExtension and proves exact agreement on every boundary point. No desired boundary map is manufactured by this generic extension. |
| `actual-extension-consumes-proved-boundary` | PASS | TargetQuarterMarkedBoundary:29-57 | markedCubeBoundary is composed from the genuinely constructed source boundary, actual seven-face homeomorphism and target cube-frontier inverse. quarterCellProduct extends THAT map, then transports back. quarterCellProduct_boundary proves exact agreement with the original selector; no H, image law, sphere certificate or geometric hypothesis is passed in. |
| `interior-cut-iff-after-extension` | PASS | TargetQuarterCellProductMarkings:13-81 | Every original target cut is a subset of the actual ambient frontier. The extended Homeomorph has exactly the proved boundary preimage, so reverse cut implications hold for ALL product points, including interior points. Forward implications use source boundary and the exact boundary laws. No unjustified assumption that a generic extension preserves a nonboundary interior plane occurs. |
| `positive-product-five-laws-discharged` | PASS | TargetPositiveCellProduct:16-72; TargetActualFullProduct:18-23 | The unchanged original quarterLiftHomeomorph reparametrizes the COMPLETE floorDomain. A true positiveCellProduct and all five original laws (floor, rho-ceiling, full outer cylinder, real-cut iff, imaginary-cut iff) are supplied internally from s alone. |
| `four-closed-source-domains` | PASS | TargetSignedQuadrantLemmas:16-86; TargetSignedQuadrantBranches:31-69 | The four sourceSlabs are the full original closed floor quadrants times I, cover every original torSurf point, and are genuinely closed. Their normalization uses actual reflected floor-domain homeomorphisms and retains the original time coordinate. |
| `overlap-representatives-and-one-branch-H` | PASS | TargetSignedQuadrantBranches:98-124 | On any source overlap, differing signs force the corresponding actual floor coordinates to vanish. The normalized positive source representatives are proved EQUAL using original floor-chart injectivity. Forward cut laws then give equal reflected target values. All four branches consume the SAME positive H. |
| `global-continuity-surjectivity-injectivity` | PASS | TargetSignedQuadrantPasting:15-111 | Finite closed-cover pasting gives continuity; signed cell products cover the whole literal target. For injection, equal target values are normalized on a true target overlap, SAME H injection recovers normalized source/time, and REVERSE cut iff laws transfer zero coordinates back to original source signs. This prevents the extra seam identifications that an unmarked quadrant gluing would introduce. |
| `original-full-markings-preserved` | PASS | TargetSignedQuadrantMarkings:14-70; TargetSignedMarkingReflection | The single global Homeomorph has the exact original floor and rho-ceiling for every m and the COMPLETE norm8 cylinder theta=thF'+t/2 with original spatial coordinate. Full band reflection is proved separately from the page case; rho swaps cut labels and windowR swaps them back, so rho is not silently replaced by a free mirror. |
| `unconditional-actual-adapter-and-scoped-kernel` | PASS | TargetActualFullProduct:18-48; both frozen Audit sources/receipts/logs | actualPositiveProductLaws fills all five fields using actual theorems, and actualFullProductExists has only s:Bool. Fixed author official435 final math receipts/logs bind to the frozen sources. The real fail-closed owned audits cover ALL475 in positive scope (340 pinned+135 new) and ALL67 globally, reject nonstandard/owned axioms/unsafe/partial/implementedBy, and print28+18 transitive axiom sets. No new reviewer Lean run or full-library rebuild is claimed. |
| `downstream-Claude-bridge` | MISSING | Beyond this contract | The formerly conditional Claude one-child/multichild result has a matching mathematical input available, but this review does not accept a new uncompiled import/application bridge or silently declare the downstream statements discharged. |
| `controlled-infinite-Casson-design` | MISSING | Beyond this contract | Depth/radial coherence, six-stage controlled reembedding, design/geometric control and arbitrary infinite Casson standardness are not supplied by this target-window product. |
| `Whitney-DET-HC-product` | MISSING | Beyond this contract | Embedded Whitney disks/moves, geometric2/3 cancellation, full DET, proper h-cobordism product and final recognition are outside the result. |
| `original-theorem-submission` | MISSING | Beyond this contract | The complete topological Poincare theorem and its full end-to-end verification/submission are not proved by these commits. |

## Scope of actual reading

All **17 new assembly modules / 1678 lines** from the positive packet and all **5 global/adapter modules / 471 lines** were read in full. The positive packet's other20 modules/340 owned declarations were existing pinned suppliers, not counted again as new work. The author joint gate includes all37 modules/475 declarations; this review does not claim to have freshly recompiled or exhaustively reread the entire existing library.

New assembly modules read:

```text
TargetCutAxisPreimages
TargetCutOuterPreimages
TargetOuterCylinderEndPreimages
TargetPositiveCellProduct
TargetQuarterBoundaryContinuity
TargetQuarterBoundaryCutPreimages
TargetQuarterBoundaryEndPreimages
TargetQuarterBoundaryFrontier
TargetQuarterBoundaryInjective
TargetQuarterBoundaryOuterPreimage
TargetQuarterBoundarySurjective
TargetQuarterBoundaryValue
TargetQuarterCellProductMarkings
TargetQuarterMarkedBoundary
TargetQuarterOuterCylinder
TargetQuarterOuterCylinderImage
TargetQuarterSourceBoundary
```

Global modules read: `TargetSignedQuadrantLemmas`, `TargetSignedQuadrantBranches`, `TargetSignedQuadrantPasting`, `TargetSignedQuadrantMarkings`, `TargetActualFullProduct`.

Necessary direct supplier checks included:

- The original contract/window/cell/floor-domain definitions, the original full-floor quarter image (`7ec9a582a`) with separate page AND band cases, and its unchanged original quotient map.
- Both actual real split-cut product terminals (`outer bcdfa7910ba42e3d99220c7170a00ef1a43fc2a3`, `inner c4cab85521d4af0137efb9c61b4956224f4ed73a`): true Homeomorph types without geometric fields, actual floor/rho-ceiling, outer/corner and complete shared-axis equations.
- The corresponding imaginary products, central edge endpoints and their mirror/time-reversal identities, exact cut end-preimages (`f863cf908ce0828a61680319804cd24e9b9dbb06`), source cut/norm traces and full page/band reflection equations. Existing detailed two-dimensional perimeter/rectangle development was not entirely re-audited.
- Full root cube/norm conversion bodies at `71a234b6`, source prism boundary equations at `355012679`, the full DS163 frontier producer, and the full DS164 cube/affine sphere/extension producer. DS164 invokes the existing generic sphere radial closed-ball extension, whose exact type and sphere agreement theorem were also checked; no new deep extension theorem is being assumed.
- The old actual groove flattening is reused through its genuine global ambient homeomorphisms and exact old-cut/full-floor/full-ceiling label equations. The crucial distinction is retained: a flattened coordinate-plane ribbon is not automatically an original coordinate cut.

The directly read current copies of the two real product terminals, original quarter image and DS163/DS164 producers were checked against their exact fixed Git versions. The candidate source/log bindings were checked only at these candidate scopes; no full-library/source/object census or hash pass was run.

## Kernel and source binding evidence

The immutable source manifests, final successful receipts and logs were inspected:

| Scope | Final mathematics | Owned gate | Explicit axiom queries | Exact terminal type checks |
|---|---:|---:|---:|---:|
| Positive-cell packet | 37 final source-bound official435 successes, empty logs | ALL475 = pinned340 + new135; strong safety PASS | 28 | 6 |
| Signed global + actual adapter | 5 final source-bound official435 successes, empty logs | ALL67; strong safety PASS | 18 | 6 |

For each of the37 positive and5 global mathematical modules, the fixed source bytes agree with the final receipt's before/after hash; the selected final exit code is0, its log is empty, and its log hash agrees. The two Audit sources and actual output logs match their respective recorded source and log bindings. Each script checks all owned declarations including generated/private ones, rejects owned axiom/unsafe/partial/implementedBy declarations and nonstandard transitive axiom sets, and rejects a missing owned module. Only `propext`, `Classical.choice`, `Quot.sound` occur. This is materially stronger than the earlier original MC0/1/2 logging-only scripts; that earlier issue is not present here.

The six final global type outputs explicitly show `actualFullProductExists (s : Bool) :` the original fully-qualified obligation, the genuine Homeomorph domain/codomain, and its original floor/ceiling/outer laws. No H, five-law structure, geometric image certificate, boundary sphere, quadrant product, or unproved equality appears as a terminal input. Historical failed/superseded compile attempts are not treated as final proof evidence. The reviewer ran **no Lean compilation**, proof probe, dependency rebuild or object rehash.

## What this changes, and what it does not

The formerly explicit local `FullProductExists` prerequisite is now actually supplied at both signs. The construction advances from local certificates to a genuine single global marked product: first an exact seven-face boundary homeomorphism, then a boundary-agreeing extension on the actual cell, then coherent four-quadrant pasting with reverse seam control. This is a real closure of the stated local obligation.

Applying it to the earlier conditional Claude one-child/multichild theorem is now mathematically well-typed in principle. A new actual downstream import/application must still be compiled and recorded; this review does not accept an unpublished or uncompiled bridge in advance. No statement about arbitrary Casson handles, controlled infinite designs, DET, Whitney moves, proper product, final recognition or the complete original theorem follows merely from this PASS.

Only this new review directory was written. No existing mathematical source, Claude source, dependency object, task state, Git history, UI, model allocation or progress percentage was changed. Human expert confirmation of the complete original theorem is not claimed.
