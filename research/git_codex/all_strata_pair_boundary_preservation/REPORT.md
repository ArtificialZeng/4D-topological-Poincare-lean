# Original two-end preservation of the complete three-stratum attachment

Author: Codex subagent `/root/progress_deepseek`, not external DeepSeek.

The actual all-three-stratum local pairs and global finite attachment homeomorphism preserve both original ends in both directions. This consumes the genuine complete source

`A.cut.lowerSet ∪ range A.cut.allCellMap`

and original target

`{x | normalizedFamily A (x,0) ≤ 0}`.

All original interior, bottom and top critical-point cells remain present. No end-only baseline is substituted for the complete source.

## Main exact APIs

Import `AllStrataBoundaryPreservation`, namespace `Poincare4D.AllStrataPairBoundaryPreservation`:

- `allRegionPair_ends_iff A i x`, with `i : Index F c` and `x : allAttachmentSource A ∩ allRegion A i`, gives both original bottom/top membership iff statements for the actual local allRegionPair.
- `allRegionPair_symm_ends_iff A i y`, with y in the corresponding actual target∩region, proves both iff statements for its genuine inverse.
- `allStrataPastingHomeomorph_ends_iff A x`, for `x : allAttachmentSource A`, states

  `((allStrataPastingHomeomorph A x).val ∈ range (bottom U) ↔ x.val ∈ range (bottom U)) ∧ ((allStrataPastingHomeomorph A x).val ∈ range (top U) ↔ x.val ∈ range (top U))`.

- `allStrataPastingHomeomorph_symm_ends_iff A y`, for `y : allAttachmentTarget A`, proves the same with image `(allStrataPastingHomeomorph A).symm y`.

Here bottom/top are the original `ProperCobordism.bottom (U : Set P)` and `top (U : Set P)` on the same actual W. The source/target names above are the actual existing `ActualAllStrataPairPasting` definitions. These are setwise membership iff statements, not pointwise boundary fixation.

## Actual proof and no duplicate end geometry

For an interior index, the already proved `ActualNativeInteriorPair.nativeInteriorRegion_in_nativeInterior` derives genuine native interior membership from original `F.interior.interior`. The exact original capped-cylinder boundary is the union of its two original ends by `CappedBoundary.boundary_eq_ends`. Mathlib's interior/boundary complement theorem therefore excludes both ends throughout the entire original interior region. Source and image of the original local interior pair lie in that same region, giving both false↔false iff statements. No boundaryless structure on all W is imposed.

For an end index, a proved representation equality identifies the actual allLocalSource restriction with the previous endLocalSource. The actual allRegionPair and previous endRegionPair then have definitionally identical point values, because both retain the original nativeBottom/TopGlobalPairHomeomorph through setCongr. The existing `NativeEndPairBoundaryPreservation.endRegionPair_ends_iff` (`04c350f6c937aebcbaccd0baae25b961d491ff4f`) is consumed directly. No old physical height bounds, wrong-end exclusion, or own-end native pair preservation proof is repeated.

For the complete finite map, root's actual on-region formula reduces the proof to the corresponding local allRegionPair. Outside all regions, the existing outside-interiors identity applies. Genuine inverse membership iff follows from each homeomorphism's actual inverse law; no inverse map or preservation certificate is supplied as input.

## Assumptions, provenance and limits

Only the original F/A, topology, Euclidean4 charted-space and existing T2Space P assumptions occur. There is no Boundaryless W, new smoothing assumption, interior-region certificate, extra end-preservation, desired trace or complete product hypothesis. Root's all-pasting four-source proof is frozen at `f1f93b5474998d1478bea647724b62e8dd160e76`; the directly imported three source bytes are matched in dependency-sources.json. No predecessor mathematical source or other worker's scope was edited.

This is original-boundary preservation of the true complete finite three-stratum attachment. It is suitable for the original allCut adjunction to actual upper-sublevel relative consumer. It does not itself prove that adjunction conversion, attach all successive critical values, cancel 2/3 handles, prove a proper h-cobordism product, construct Whitney disks, prove DET/smoothing, or complete topological Poincaré.

## Verification

The saved mathematical source and all-owned Audit actually compile with official Lean 4.35.0, exit 0 and zero warnings. Audit includes private/generated owned declarations; rejects custom axioms, unsafe, partial and implementedBy replacements; and permits only propext/Classical.choice/Quot.sound transitively. It prints exact local/global forward/inverse consumer types and principal explicit #print axioms. Final hashes, successful receipt paths and owned count are in verification.json; failed type-elaboration attempts remain in build/.
