# Freeze — CL-ACTUAL-POSITIVE-RAY-OPEN

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3.
- Command: `TARGET_FREEZE.json`. Generator: `spec/gen_target.py`.
- The official Target is byte-identical to probe run `002-TargetProbe`. Run `001` failed: the `MappingCylinder`
  topology instance needs `synthInstance.maxSize 4096` and `respectTransparency false`, as root's modules use.
- Only import: root's sealed `KinkyBlockCylinderMain` (`dbd9f7237`). No new definitions. No premises.

## The target `positiveRayOpenTarget`

Every clause is for every `n` and `sign`.
1. `IsOpenEmbedding (ActualKinkyBlockMappingCylinder.positiveRay sign)`, on the EXISTING `PositiveBoundary sign ×
   PositiveTime` with `PositiveTime = (0,1]`.
2. `range positiveRay = (range FiniteKinkCore.coreDisk)ᶜ`.
3. `positiveRay p = (blockPresentation sign).realization (mappingCylinderProduct (blockProjection sign) (p.1, unitTime p.2))`.
   The scratch probe `Clause3Check` confirmed this is `rfl`.
4. `IsOpenEmbedding (fun p => mappingCylinderProduct (blockProjection sign) (p.1, unitTime p.2))`.
