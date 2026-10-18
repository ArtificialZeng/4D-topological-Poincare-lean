# Actual core collar absorption — frozen author checkpoint

`CoreCollarAbsorption.lean` has one public theorem,
`Poincare4D.CoreCollarAbsorption.exists_centered_absorption`.
For a T2 space with an actual `ChartedSpace Euclidean4 M` and any prescribed
`p : M`, it constructs a centered chart disk `d`, its proof `hd : isChartDisk d`,
and an actual homeomorphism

```lean
MappingCylinder
  (PunctureCoreRetraction.diskSphereInOutside d hd.isClosedEmbedding)
  ≃ₜ PunctureRadialCore.Core d
```

The homeomorphism sends every `MappingCylinderFreeEndHEP.freeEnd j b` exactly
to `j b`. No homotopy equivalence to a sphere, core contractibility, smoothness,
collar, absorption, or recognition conclusion is an input.

## Geometric construction

Start with the existing centered chart disk of radius `R`, and choose the new
disk in that very same chart with radius `r = R / 2`. The whole collar is the
literal annulus

```text
(b,t) ↦ chart.symm (center + (r * (1 + t)) • b),  0 ≤ t ≤ 1.
```

All its coordinates lie in the genuine chart target. The proof shows actual
core membership and closed embedding, recovers the time from the radial norm,
and recovers the entire sphere direction. Its initial strip `t < 1` is exactly
the intersection of the core with the chart image of `ball center R`, hence is
open in the whole core. Only then is the proved reference theorem
`Collar.exists_attachment_homeomorph` applied. Its complete mapping-cylinder
formula sends the free end to collar time zero, giving the exact boundary
marking. The core is never identified with a ball.

## Verification and availability

- Official Lean 4.35.0; fresh own complete source, exit 0, empty diagnostics.
- All one public declaration queried; only `propext`, `Classical.choice`, and
  `Quot.sound` occur.
- Source SHA256:
  `4d446f604e46a7a147a6e9461b293f3d12c43448eeacc441e5e0e2a35ee822e6`.
- Author evidence: `evidence/verification.json` and `source-freeze.json`.
- Both the module-root `CoreCollarAbsorption.olean` and the independently fresh
  author object `evidence/objects/CoreCollarAbsorption.olean` are available.
- Gate session `88037` finished with exit 0; no live compilation remains.

The gate explicitly reuses normal canonical527, reference, package and
toolchain caches. It checks 19 source/object/config hashes before and after,
including seven direct or critical earlier modules. It is a fresh own-source
author check, not a full recursive dependency rebuild or independent peer
review. There are no other research-object prefixes or own-object fallbacks.

## Immediate consumer

Use this chosen disk in the actual core-map construction. Transport maps on its
core through the constructed homeomorphism, apply the root's proved
`CoreRelativeHomotopy.homotopicRel_mappingCylinder_freeEnd` into a contractible
target, and transport back. The literal free-end equality gives the required
same-boundary condition. The inverse boundary formula follows directly by
applying the inverse homeomorphism to that equality. This file does not itself
claim the core relative inverse or proper recognition theorem.

All proof sources and gate configuration are frozen. Further consumption is
owned by the root and the proper-recognition branch.
