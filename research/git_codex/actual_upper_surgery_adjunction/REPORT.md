# Actual whole-upper surgery adjunction

Author result: the genuine original seam quotient is homeomorphic to the ENTIRE original upper full level, with the unchanged closed belt block and SAME incoming closed complement map. Whole-upper coverage, exact boundary-only intersection, cross-piece fibers, quotient topology, Hausdorffness, both copy evaluations and forward/inverse physical-end iff laws are proved. This is a level-surgery adjunction; no full five-dimensional handle/cobordism, cancellation, product or Poincare theorem is claimed.

## Exact source and target

Keep the same original index-two `Dq`, `rho`, `sigma=rho/2`, `tau=2*rho/3`, `gamma=sqrt(tau^2+handleHeight Dq/2)`, `F/Phi`, and literal heights `ell=c-h`, `upper=c+h/2`. The source pieces and seam are

```
L  = incomingSeamComplement Dq
Bγ = {z : EuclideanSpace ℝ (Fin 2) // ||z|| ≤ gamma} × CellBoundary 3
A  = CellBoundary 3 × CellBoundary 2
i(u,v)   = (gamma*v,u) in Bγ
phi(u,v) = attachingSeamPoint hρ hρr u v in L.
```

`surgeryAdjunction hρ hρr` is literally `AdjunctionSpace i phi`, the existing quotient of `Bγ ⊕ L` by the original seam pairs. The block is the actual closed radius-gamma disk, not a replacement disk with a changed parameterization. `phi` is the original `(tau*u,v)` attaching-tube point. Both seam maps are proved continuous, and the target inclusion `i` is injective.

`upperSurgeryHomeomorph D0 J q hq hρ hρr Phi` maps this exact source to `FullLevel U g (g q.val+handleHeight Dq/2)`. The incoming-copy value is the SAME `closedSeamHomeomorph` from seam85. The block-copy value is the unchanged original `beltTubeMap`, with only the point-preserving `upperLevelToBelt` height-proof conversion. Both copy laws hold for every point, including all block interior and boundary points.

## Actual geometry, not a coverage input

`ClosedBeltBlock.lean` proves compactness of the entire block and constructs its map using the original open tube domain. The already derived `gamma < handleRadius Dq` proves every closed block parameter lies in that unchanged original domain. Continuity uses the original tube map; injectivity uses the original tube homeomorphism and its actual inverse.

`closedBeltBlockMap_range` identifies its range EXACTLY as the point-preserving upper-level preimage of the literal original `closedBeltTubeImage Dq gamma`. This preserves every original chart-target and total-norm restriction; no norm-only global region is substituted.

`wholeUpper_cover` proves the outgoing closed complement union this entire block range equals `univ` in the ENTIRE original upper full level. A point outside the complement lies in the literal open belt image, whose original parameter supplies a point of the closed block.

`closedBeltBlockMap_boundary_iff` proves a closed block point lands in the complement iff its normal norm equals `gamma`. `beltBoundaryInclusion_range` proves this norm-equal locus is exactly `range i`, by explicitly normalizing the nonzero normal vector. Thus `wholeUpper_intersection` identifies the exact range intersection with the entire original seam image.

`actual_wholeUpper_range_pair` gives the literal whole-upper range-pair equality using the original incoming piece transported by SAME H. `actual_cross_fiber_iff` proves

```
(H x).val = closedBeltBlockMap b
  iff exists w in A, x = phi w and b = i w.
```

This includes every interior and boundary case and rules out extra cross-piece identifications. The block map is separately injective, and H is the actual homeomorphism with its actual inverse.

## Reused adjunction API and topology

The minimal API inspection found DS080/DS082 already use `DifferentialGeometry.Topology.Attachment.Union.adjunctionHomeomorphUnionImage`. This scope reuses that exact existing API and `adjunctionHomeoOfLowerEquiv` directly, rather than importing the different whole-sublevel conclusions of those DS tasks or introducing a new general gluing framework.

The union API requires compact block, injective continuous block map, exact seam compatibility, boundary-only intersection and a closed lower piece. All are derived from the original objects here or the immutable seam85 closedness theorem. Actual seam compatibility is `closedSeamHomeomorph_seam`, which was derived from the original radial/sqrt and tube formulas; it is not a new premise.

The lower-equivalence API transports L through SAME H to the outgoing closed complement. The union API gives its actual union realization homeomorphism, and the proved `wholeUpper_cover` identifies that union with the whole upper level. The roles are explicit: the block remains the left summand, the incoming complement the right summand, and only the lower/complement piece is transported.

`surgeryAdjunction_isQuotientMap` proves the canonical sum-to-adjunction map is a quotient map in the inherited quotient topology. `surgeryAdjunction_t2Space` derives Hausdorffness from the constructed homeomorphism and the actual upper level's inherited T2 topology. No arbitrary quotient topology, Hausdorff certificate, coverage, map, seam or fiber-equality hypothesis is assumed.

## Physical ends and original consumer boundary

`UpperSurgeryTraces.lean` proves the ENTIRE original closed belt block lies in the SAME rb ball and hence in the original native interior by `J.interior`, using the existing `JointChartBallInterior` theorem. It consequently misses both literal physical ends. There is no desired end-exclusion input.

The general subset trace retains both complete source-piece contributions. The specialized `upperSurgeryHomeomorph_ends` and `upperSurgeryHomeomorph_symm_ends` prove exact iff laws for both original bottom/top sets through the original incoming copies; the block contributes no physical-end points. This uses the already proved physical-end iff for SAME H.

The public construction consumes original `D0/J/q/hq`, the SAME admissible `rho`, and the SAME actual field/complete flow. It assumes no desired gluing, coverage, inverse, regular-band-through-q or alternate atlas. The strongest original `M/h/p` realization/refinement adapter was explicitly reserved to root in the task allocation and is not supplied in this scope. Root can use the existing original selected producer of these actual data and this exact generic original-J consumer.

## Actual checks and provenance

There are three mathematical modules plus `Audit.lean`. Final ordered checks compiled only these owned modules with pinned official Lean 4.35.0 and the existing inherited object banks. No unchanged library was rebuilt.

| Module | Final receipt | Lean result |
| --- | --- | --- |
| ClosedBeltBlock | `build/ClosedBeltBlock-005.json` | empty log, exit 0 |
| UpperSurgeryAdjunction | `build/UpperSurgeryAdjunction-004.json` | empty log, exit 0 |
| UpperSurgeryTraces | `build/UpperSurgeryTraces-002.json` | empty log, exit 0 |
| Audit | `build/Audit-001.json` | all-owned audit/signatures, exit 0 |

All 63 declarations owned by the three mathematical modules pass: 31 + 27 + 5, including generated/private/internal declarations. Every transitive axiom is among `propext`, `Classical.choice`, `Quot.sound`. The audit rejects owned axioms, unsafe, partial and `implementedBy`; all three headline axiom prints report exactly the standard three.

The actual toolchain record reports Lean 4.35.0, arm64 Apple Darwin, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Final receipts include exact argv/cwd, timestamps, elapsed time, stable before/after source SHA-256, environment SHA-256 and log SHA-256. The frozen manifest also hashes sources, tools, output objects, selected dependency sources, existing generic API sources and API-discovery precedent sources.

Immediate immutable dependency: seam85 `b3f612eeffb1fc2ca98acc542ca3ed5306851378`, manifest SHA-256 `603b79644b0af55e93c0c17741d3b68bfda0edbd0e2af72052e5f923bc042d68`. Smooth literal59 and literal42 remain pinned to `56fe61392bfc3b0c7eca6fae24fd6637dec8f3a8` and `9ad1cf5a550361e03bece10089a7fadcda77678b`. The owned environment retains all older proof provenance.

The work trace began with inspection of the exact seam85 types and the DS080/081/082 usage of the existing adjunction API, followed by an early source/target contract to root. The first actual compilation exposed a missing namespace and an underdetermined compactness annotation; bounded local elaboration repairs retained the same source type and route. Actual geometry compiled before the quotient construction, which compiled before physical traces and the final all-owned gate. No failed development receipt is substituted for a final receipt.

No Git/index/state operations, old mathematical source edits, prior frozen/synced edits, root normal-frame edits, other-worker edits or UI operations were performed. This is author kernel/audit evidence; independent semantic acceptance and Git integration remain root tasks.

## Remaining mathematics

Root's strongest original M/h/p adapter remains to be recorded in its assigned scope. Extension from this level-surgery adjunction to the full actual five-dimensional critical cobordism/handle attachment is still open, as are the needed corner, cancellation, Whitney/Casson/DET, proper product and final topological Poincare arguments.
