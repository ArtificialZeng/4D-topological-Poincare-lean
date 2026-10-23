# Exact halfdisk interior/frontier and clearing transport

Author candidate for task CX-ACTUAL-HALFDISK-INTERIOR-FRONTIER (integration 5bb97827b). This scope proves the actual interior and frontier images, not just the entire closed-disk image. It reuses the literal upperHalfDisk, sourceHalfPlane, originalCoordinates, globalHalfDiskMap and WholeWhitneyCollar.lens definitions without changing them.

The same originalCoordinates maps interior upperHalfDisk exactly onto interior lens and frontier upperHalfDisk exactly onto frontier lens. The literal upperHalfDisk is closed and compact, and its whole frontier is contained in the actual sourceHalfPlane. For every beta, without continuity or injectivity assumptions on beta, globalHalfDiskMap beta has interior and frontier images exactly beta '' (planeCoordinates preimage interior/frontier lens).

The proof first establishes lensChart.toOpenPartialHomeomorph.IsImage for the whole existing sets. Mathlib's IsImage.interior and IsImage.frontier then give separate image relations; genuine source/target containment removes the restrictions. Closedness is necessary here to place the whole frontier inside the actual source domain. The existing sigma smooth involution preserves the original lens interior and frontier. Finally, the smooth extension equals the original map on preservedStrip containing the whole closed halfdisk, so the exact images survive global extension. No global injectivity or retraction property is asserted for the cutoff sourceModification.

## Same-g clearing consumer

HalfDiskClearingTransportMain fixes the already-produced f and g. The original roundDiskMap interior and boundary image equalities identify its ball/sphere images with the same lens images, hence with the global halfdisk interior/frontier images. The theorem consumes the existing round clearing's interior disjointness and BoundaryAgreement fields and returns:

- Disjointness of range g from the actual global halfdisk interior image.
- For every y in the actual halfdisk frontier image and every original source point x, g x = y iff f x = y. Remote source points are not dropped.
- At each source point mapping to that frontier image, g equals f on a source neighborhood.

The map g is an explicit fixed parameter and is never chosen again. This is a downstream transport of fields already contained in nativeClearingConclusion, not a new upstream successful-clearing premise. The direct disjoint_halfDisk_interior_of_lens helper also transports a disjointness result already expressed with the original beta/lens interior. Any previously proved homotopy, regularity, normal data or support statements remain statements about that same g; this packet does not rerun clearing or replace its witness.

Full original-input assembly of the same Bnew/g/global disk/source chart belongs to root's actual_native_boundary_primitive_data scope. This packet does not construct an adapted band, moving patch, full four-dimensional corner germs, BoundaryData, embedded Whitney disk, DET or the final original Freedman theorem.

## Sources and verification

The exact supplier pins are recorded in SOURCE_PINS.json: root coordinates c519316918d4cb331fe54f8f0263ac29129f1aa2; lens exchange c6db013905e251707dd35164074dccdbeb1374e4; smooth extension 5f110b163940f8d0665deab0901fa2842fb6bd59; existing round/lens images 198d0b69cc89d9da14e3e7ef513f5fcf193eb735; actual native clearing definition 8a08e78afe6a98e14f65c0870abd397640debc08. Only direct supplier bytes and existing objects were checked; no dependency was rebuilt.

Target001 failed because the copied environment omitted the already-existing RoundLensImageMain object directory. Adding that one direct supplier path resolved the import; the unchanged Target002 compiled and was frozen before Core creation. This failure and its full search-path diagnostic are preserved. The literal raw consumers expand both frozen targets, and the audit checks definitional equality plus transitive standard axioms/safety for all owned declarations. Final source/object/receipt bindings and warnings are recorded in VERIFICATION.json. Author verification is not independent semantic acceptance.

Final author gate: ALL21/private0/generated1/std3/safety, both literal raw targets, current source/object/receipt binding and zero final warnings. Final receipt build/AuditHalfDiskInteriorFrontier-001.json; verify_evidence.py PASS.
