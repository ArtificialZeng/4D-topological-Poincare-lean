# Actual original normal-tube collapse and geometric incidence map

Task: `CX-ORIGINAL-NORMAL-TUBE-COLLAPSE-20261101`. Root's exclusive author scope. The full original topological four-dimensional Poincare theorem remains unproved. The precise frozen raw is `OriginalNormalCollapseTarget.lean`, commit `3a63ab152cc0c7b5bbca3da3febafb04c5ac261d`.

This package constructs, rather than assumes, the global map needed for a genuine original incidence calculation. For the **same** original open normal tube `S : NormalBall s × CellBoundary 3 ≃ Q`, its map sends a tube point to its actual inverse normal coordinate and every point outside the tube to infinity in `OnePoint (NormalBall s)`.

The actual compact two-sphere fibre supplies compactness of complete preimages of compact normal sets. This proves continuity across the whole physical tube boundary. For every original normal value `b`, the complete finite fibre is precisely the full original parallel sphere. On the original tube the finite coordinate read has the same neighborhood germ, smoothness and derivative as the original `ambientNormal`.

A genuine positive-radius normal-disk/plane/one-point-sphere homeomorphism produces a true continuous map to the actual metric two-sphere. Composition with the same original input sphere retains both its complete source fibre and its complete physical intersection image. The original Morse-band consumer constructs this map for **all** original parallel belt values using one target homeomorphism chosen before those values, and identifies the target fibre with the same original attaching sphere. It keeps the original full telescope, transport and source parametrizations.

## Read order

1. `source/OriginalNormalCollapseTarget.lean`: literal function and frozen complete raw.
2. `source/OpenProductCollapseCore.lean`: compact-fibre argument and global continuity.
3. `source/OriginalNormalCollapseGeometry.lean`: same actual tube, full fibres and native jets.
4. `source/NormalDiskSphereHomeomorph.lean`: actual sphere target.
5. `source/OriginalCollapseSphereConsumer.lean`: actual source/physical intersection identities.
6. `source/OriginalNormalCollapseMain.lean`: complete raw and expanded literal supplier.
7. `source/OriginalBandCollapseConsumer.lean`: actual original Morse-band application.
8. `NEXT_AFTER_COLLAPSE.md`: remaining difficult original geometry and framing obligations.

## Verification

Use the existing official Lean 4.35 environment, unchanged 240-second/8-GiB/8-million-heartbeat single-build guards, and the preserved per-attempt logs, source snapshots and receipts. `environment/build.py MODULE` is the actual compiler driver. `AuditOriginalNormalCollapse` checks all owned declarations, private/generated declarations, the actual dependency closure, the exact frozen raw and its expanded literal, and actual suppliers including the original-band consumer. `environment/verify_receipts.py` binds accepted source/object/log/environment/driver evidence and selected existing providers without rebuilding a library bank. Consult the final `VERIFICATION.json` and `REPORT.md` for actual results.

Author compilation and source integration are immediately usable candidates. A new independent substantive semantic review remains pending; older scoped reviews do not cover this package.

## Honest boundary

No degree is assigned or defined to be the desired signed sum. No local-to-global degree/sign formula, homological handle-incidence comparison, actual vanishing, opposite pair or prescribed Whitney zero has been proved by this package. The target homeomorphism is topological: its orientation or differentiability is not asserted. The finite coordinate read is smooth **on the original tube**; it is not claimed globally continuous at infinity. An arbitrary pair of spheres need not have zero intersection number.

All earlier angular repairs, global orientation and two-sheet index proofs retain their actual scopes and attribution. They are not recounted here as new results. Embedded Whitney disks, DET, infinite Casson standardness/controlled shrinking, actual marked handle cancellation, the same-W proper product, smoothing and the original theorem remain separate unsupplied obligations.
