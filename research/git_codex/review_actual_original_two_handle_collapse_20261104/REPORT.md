# Independent review — actual original two-handle carrier collapse

**Scoped mathematical source-semantics PASS. No concrete defect found.** The two raw targets match frozen commit `16b495a61c32d2e6662a01949c130e1f6b778990`. All five final source bodies, including the repaired final Audit002 source, were fully read. Their exact review identities are the hashes below. No proof source edits, commits, compiler launches or new models were made by this reviewer.

This is **not a fresh independent Lean compilation**, and not acceptance of the full original theorem. Existing author receipts were inspected and matched to the current source, source snapshots, object hashes and log hashes. Final Audit002 is the accepted author gate; failed Audit001 is not counted as accepted.

## Actual geometry checked

Let `L={x | g x≤c-handleHeight D}` and `C=L∪range(closedHandle D)` for the SAME supplied original index2 Morse chart D. The new carrier is exactly C; it is not a renamed or selected full-upper slab.

`carrierOpen` is the relatively open subset `{x∈C | c-handleHeight D<g x}`, using genuine continuity of the SAME g. This is precisely the complement of L inside C. The map from `OpenCore × ClosedCell 3` is literally `(u,v) ↦ closedHandle D (closedCore u,v)` with the original ambient vector u retained. No rescaling/reselection of the source parameters or successful product chart is supplied by the caller.

For every interior u and **every** v in the entire closed cocore3disk, the old `closedHandle_lower_iff` implies that this point lies above L: being at/below L would force `‖u‖=1`, contradicting `u∈OpenCore`. Conversely, a point in the carrier open subset cannot be in the lower alternative of the carrier disjunction. It therefore has an actual full-handle representative `(p.1,p.2)`. The same lower-iff theorem proves `‖p.1‖≠1`; the closed-core norm bound then gives `‖p.1‖<1`. Surjectivity recovers the same first ambient vector and the whole original second parameter, not a smaller cocore patch.

The physical map is an embedding because it is the old full `closedHandle D` embedding composed with the literal inclusion `intD2→D2` times the identity on `ClosedCell3`, followed by actual subtype restrictions. Thus the homeomorphism and inverse continuity follow from that actual embedding and proved surjectivity. The homeomorphism is constructed internally, not passed as a successful geometry input.

## Collapse and complete fibres checked

The existing `openProductCollapse` is an actual point-set map: inside the actual open chart it reads the first coordinate of the genuine inverse; outside it sends the point to infinity. The entire existing `OpenProductCollapseCore.lean` proof was read.

Continuity at infinity is substantive: for a compact set A of finite core values the **complete** physical preimage is the image of `A×univ(ClosedCell3)` under the full open-product embedding. Compactness of the whole closed cocore3disk makes that preimage compact; Hausdorff topology of the physical carrier makes it closed. Taking complements proves the required open preimage for every infinity neighborhood. For open sets avoiding infinity, openness follows from the full open product and its open inclusion. The proof does not assume a favorable boundary limit or a continuity certificate, and does not discard the cocore boundary.

The new `actualCarrierCollapse` specializes this result to the internally constructed actual chart. Its infinity fibre is **exactly** L, using `¬(c-h<g x) ↔ g x≤c-h`. Its value on every actual interior-handle point is exactly the original u. The complete finite fibre over u is exactly

`range (fun v : ClosedCell3 => handlePoint D (closedCore u,v))`.

This is equality of full sets, with all cocore source parameters retained. The central u=0 fibre is the standard cocore; other u are its actual same-handle cocore-factor disks. No properness, deformation-retraction or homotopy-equivalence statement follows merely from this continuous collapse map.

## Original input and success-premise check

Both the generic chart target and the original P/U/capped-cylinder/g/smoothness/c/D target are supplied. The original W type, g, index2 chart and entire handle remain the same. No artificial boundaryless manifold instance on W is introduced. `chartCollapseProperty` existentially states the actual chart/read geometry, and the producer constructs that chart; a successful collapse/homeomorphism is not an original input. No basis, primitive image, cellular coefficient, desired count/sign, zero/unit incidence, prescribed frame, or Whitney success is supplied.

## Exact gate and audit repair boundary

Final author Audit002 reports **ALL45/private0/generated16/closure36382/15suppliers/2exactraw+2literal/std3**. It checks all five owned modules, exact raw producer types and expanded literals, owned declaration safety/axioms, actual producer dependency closure, and required real handle/open-product suppliers. The intrinsic definition inspection now traverses generated proof auxiliaries belonging to the same named definition. This is the appropriate repair for Lean factoring the continuity proof of a continuous-map structure into an auxiliary declaration; it does not replace a required geometric ingredient with a success assumption or weaken a raw target. Mathematical source1–4 were unchanged by that Audit-only repair.

The author gate's successful receipt/source/object/log consistency was inspected read-only. Root's selected-provider binding remains a separate provenance gate; no fresh independent library build or recompilation was performed by this review.

## What remains unproved

This carrier has not been identified here with the full original upper pair or full finite/sigma attachment. A transport that only fixes a deeper cut does not automatically preserve the SAME lower/core pair needed for a cellular dual reading. `OnePoint(OpenCore2)` has not here been given the required canonical sphere/generator/orientation identification. No primitive image, global handle basis, actual3-to2 coefficient normalization, correct zero-or-unit entry/reserved physical unit point/residual ledger has been derived.

The remaining prescribed Whitney applicability and full zero obstruction, embedded/disjoint Whitney/DET, infinite Casson standardness/controlled shrinking, actual marked cancellation, SAME-W proper product and original Poincare theorem are not consequences of this local carrier milestone alone.

## Fixed source identities

| Module | SHA256 | Successful author receipt inspected |
|---|---|---|
| ActualCarrierCollapse | `0e0fac9b657641c841ff43b116914bf3d07a637d4a3d6805b6e44ac280212bd7` | ActualCarrierCollapse-003.json |
| ActualOpenHandleChart | `cc546eaa1f26287fb5a5c1ae3edb87c1b6c3abb576e2baa802325ad11d986e35` | ActualOpenHandleChart-003.json |
| AuditOriginalTwoHandleCollapse | `d9b982a0180069cf29f012a8b4bf9034f3e7c0db7b49c3f7d65281e50a0d0587` | AuditOriginalTwoHandleCollapse-002.json |
| OriginalTwoHandleCollapseMain | `212b6344132b343edee5dd826488d18b797f818aa514eddf582ce773ba58da4a` | OriginalTwoHandleCollapseMain-001.json |
| TwoHandleCollapseTarget | `39a64fcda3b149ef2fc84f6ad233abc36187fc74c31b39c1b37270bd7668c88a` | TwoHandleCollapseTarget-002.json |

REVIEW.json stores supporting source/API hashes, the final Audit002 log/receipt hashes, raw pin, exact nonclaims and the source-only review boundary. Root may commit these fixed reviewed source bytes afterward; this report does not invent an as-yet-unknown proof commit SHA.
