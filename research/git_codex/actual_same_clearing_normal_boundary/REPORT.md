# Same actual cleared map: normal data and complete boundary germ

Assigned target complete as an author-verified candidate. Target001/Core001/Main001/Raw001/Audit001 all compiled successfully on their first attempts under the official Lean 4.35 environment. ALL9/std3/safety, private 0, generated 2, zero warnings. No failed Lean attempts occurred. Independent semantic acceptance remains a separate milestone.

## Exact SAME-g construction

Namespace: `Poincare4D.ActualSameClearingNormalBoundary`.

`nativeSameClearingNormalBoundaryTarget_holds` eliminates the existing `nativeNormalClearingConclusion` once, obtaining its actual g, disk-interior disjointness, relative homotopy, protected points, complete BoundaryAgreement, proper regular step and finite normal data. It applies `boundaryAgreement_ambient_germ f g ... hagree` to that very g and its own BoundaryAgreement, yielding the ambient open Vboundary. It then returns the original g with all original fields, including the unchanged `hnormal`, plus this Vboundary. There is no call to a second clearing existence theorem and no independent choice of another g.

The strengthened conclusion has one outer existential g. The same g has the finite exceptional source set, injectivity away from that set and complete DoubleDifferentialData at its exceptional source points; and for every y in the single open Vboundary and every source point x, g x = y iff f x = y. Range membership is equivalent throughout Vboundary, which contains the entire prepared disk boundary image. The boundary-neighborhood proof is the already proved compactness theorem from adf5f06eeb7b0af760cd4867ef2d02ba80e0af1f, not a newly assumed successful neighborhood.

`originalSameClearingNormalBoundaryTarget_holds` directly invokes `originalSingleDiskNormalClearingTarget_holds` from 4dfca68b7ae786ac29a82b0bf80d7a9cdf69ea20 once. It retains its same Bnew, alpha, delta, replacement neighborhood, all preparation outputs, Position, exceptional set, exit point, protection and regular clearing. It strengthens only the final nativeNormalClearingConclusion using the SAME-g Core theorem.

The raw exports are `actual_native_same_clearing_normal_boundary` and `actual_original_same_clearing_normal_boundary`. Both explicitly expand the strengthened conclusion, including the actual finite source set and DoubleDifferentialData. In the full original raw theorem, one `cleared` map occurs simultaneously in the normal data and every ambient boundary fiber/range statement. The compiled audit verifies both expanded raw types against their named target theorems.

## Preserved inputs and limits

The complete original normal-clearing premise telescope is unchanged. `verify_evidence.py` compares it literally after replacing only the final conclusion name; it also checks that the strengthened native conclusion retains the full original single-g conclusion as its literal prefix before the new Vboundary conjunct. No successful V, collar or embeddedness premise is added.

The result is intended for the separately owned original BoundaryData construction, whose stationary set is range g and whose complement atlas must use the normal data of that same g. This scope does not construct a collar or boundary chart, nor prove embeddedness, geometric duals, ambient isotopy, DET, Casson or the original Freedman/Poincare theorem. No additional original-ambient second countability or boundaryless premise is introduced.

## Evidence and scope control

The target was frozen after a successful initial build and before Core. Current source/snapshot/object/environment/receipt bindings and local dependency build order pass verification. Direct supplier sources match their exact 4dfca68b7 and adf5f06ee proof commits and existing successful source/object receipts. The task contract matches integration commit 33e356532 (full SHA in SOURCE_PINS.json).

The all-owned audit includes both generated declarations, including the boundary-union equation recorded as owned by Core. It permits only propext, Classical.choice and Quot.sound and rejects owned axioms, unsafe/partial declarations and implementedBy substitutions. Original logs remain and tracked `.output.txt` copies are byte-for-byte equal. No dependency rebuild, reference-bank audit, new model, foreign mathematical edit or public push occurred. Git staging waits for an explicit CD index window.
