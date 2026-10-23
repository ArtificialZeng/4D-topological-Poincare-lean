# Original physical stationary band

Task `CX-ACTUAL-ORIGINAL-PHYSICAL-STATIONARY-BAND`, shared contract
`d3a998f0edf3aafb727cb8c70bd0880f567f68c7`. Owner `/root/local_stationary_chart`.
Only `actual_original_physical_stationary_band/` is authored here.

## Exact original theorem

`Poincare4D.ActualOriginalPhysicalStationaryBand.originalPhysicalStationaryBandTarget_holds`
is the theorem in `OriginalPhysicalStationaryCore`. Its expanded raw consumer
is `actual_original_physical_stationary_band` in `OriginalPhysicalStationaryRaw`.

The entire previous original telescope and every output from proof
62de1d7aeaeddc820ec0edecdc8ee1b84de29ead are retained literally. The prepared
disk Bnew, alpha, cleared sphere, ambient chart Phi, source chart c, adapted
chart D0 and cleaned chart D are the same witnesses. Their relative replacement,
homotopy, regularity, normal data, full original boundary fibers, native columns,
source-local formulas and uniform source room all remain in the conclusion.

The theorem adds Erad, eta and a genuine native partial diffeomorphism
Pphysical around the entire physical closed semicircle, with exact formulas

```lean
(Pphysical : FourSpace → X) = D ∘ inverseBoundary Erad
Pphysical.source =
  {p | p.1 ∈ Erad.target ∧ inverseBoundary Erad p ∈ D.source}
```

Erad has exactly UpperArc.radial as its map and includes a uniform coordinate
box over the whole closed interval [-1,1]. Pphysical contains the entire
stationaryZero and one positive closed metric thickening of that compact set.
For every `(z,0)` in its actual source, Pphysical(z,0) is the literal
`globalHalfDiskMap Bnew.beta z`. For every source point p,

```lean
Pphysical p ∈ range cleared ↔ p ∈ stationaryModel
```

The image condition concerns the whole cleared sphere range, not a selected
local source patch. No successful band, open domain, chart or corner germ
is added as an original input.

## Assembly and dependency use

The proof destructs the previous original assembly once and retains every
witness. Its hDroom at v=0,w=0 proves full closed-axis source membership for
that same D. Root's nativePhysicalStationaryBandTarget_holds then applies to
`range cleared`, `globalHalfDiskMap Bnew.beta`, D, and the existing exact zero
and full-range characterization. The proof repackages the unchanged original
fields together with this physical-band conclusion.

The radial chart, its inverse source law, physical-band smoothness and compact
thickening are proved in root's supplier. They are consumed directly without
recreating those arguments or rebuilding the supplier. Root's inverse-law
proof uses actual Erad.target membership present in the exact source formula.
No extension to a global inverse is asserted.

`original_adapted_stationary_assembly_preserved` has exactly the complete
previous62de target type. It is proved by projecting the new strengthened
result; it does not bypass the new result by calling the previous producer.
The audit checks this type and the exact frozen/Main/raw type equality.

## Scope boundary

This is the stationary physical side only. The baseline D in this assembly
has no proved pair of endpoint corner germs. Thus the result does not claim
compatibility with the separate moving band, endpoint corner transition
identities, a glued full BoundaryData package or an embedded Whitney disk.
The generic native supplier can also be used by a later chart genuinely
patched to the required corner germs; this assembly does not perform that
patch. The other author's exclusive corner task remains separate.

Embedded/disjoint Whitney disks, DET, infinite Casson standardness, actual
cancellation and the same-W product are outside this result. The original
four-dimensional topological Poincare theorem remains incomplete.

## Verification and provenance

The exact Target001 was compiled and frozen before Core existed. Core001 uses
only the fixed original assembly and native physical-band supplier. The raw
statement is expanded; the previous full target is checked by a separate
projection consumer. The final all-owned audit checks transitive standard
axioms and safety for every declaration including generated/private names.

The inherited official Lean4.35 wrapper retains its 240-second and 5-GiB
watchdog and existing dependencies. No supplier source or object was edited
or rebuilt. All source/log/receipt evidence is retained. Final results and
fixed supplier source hashes are recorded in VERIFICATION.json and
SOURCE_PINS.json. Author verification is distinct from independent semantic
milestone acceptance.

Final verification: Target001/Core001/Raw001/Consumer001/Audit001 all exit0,
zero warnings; ALL5 (1 generated, 0 private), standard three transitive
axioms and safety PASS. Exact frozen/Main/raw equality and the full62de
projection PASS. No failed attempt occurred in this scope. All final source,
object, log, environment and wrapper hashes match the bounded receipts.
Native supplier proof:4a1ba78f337df3020d618edf8b69dabab3fb3757.
