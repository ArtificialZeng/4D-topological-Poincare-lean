# Actual smooth regular-level transport — author verification

Task CX-ACTUAL-REGULAR-LEVEL-SMOOTH-TRANSPORT. Author: Codex,
`/root/native_spatial_field_peer`. Status: author kernel/all-owned PASS;
independent mathematical acceptance is not asserted here.

## Exact proved result

`Poincare4D.RegularLevelSmoothTransport.exists_original_morse_smooth_level_transport`
accepts the existing original `OriginalMorseData U g f₀ f₁` and genuine
three-stratum noncriticality on a closed band `[a,b]`. It constructs
`SmoothTransportFamily` internally. There is no external field, flow,
product, smooth map, diffeomorphism, rank, atlas or desired-transport input.
The weaker original-g producer needs only original smoothness, compact
sublevels and literal three-stratum regularity; the Morse record adapter
supplies its boundary identities from the already proved original formulas.

The output retains ONE original compactly supported smooth tangent field
and its ONE complete solution family. For every s,t in the band, its maps
are genuine C-infinity diffeomorphisms between the literal original full
levels, with exactly the previously accepted canonical actual full-level
atlases. Forward point value is `Φ(x,s-t)` and inverse is `Φ(y,t-s)`.
It proves literal self/three-time cocycle laws and both physical-end
membership equivalences. Smooth maps and closed embeddings remain so under
composition with these maps, and an inhabited original level transports an
actual resident to every other level of the band (nonemptiness iff).

## Why this proves smoothness rather than assuming it

The existing proved `HasNativeCompleteSolutionFamily` already contains
joint C-infinity near time zero on actual full-W neighborhoods, including
physical boundary. `CompactSmoothFlow` proves arbitrary-time joint
C-infinity for that SAME family by finite compact-support cover, uniform
small time, subdivision and the flow law. Off the closed support the map
is actually stationary. `NativeSmoothRegularFlow` retains that smoothness
instead of forgetting it to TOP continuity, and consumes the actual native
field supplier and proved complete dynamics. The exact original rate
lemma proves `g(Φ(x,t))=g(x)-t` for the actual band times.

`CanonicalBandLevels` constructs both directions explicitly. Their
smoothness uses the genuine ambient-to-actual-level factor theorem,
not an invalid reverse inference from smooth inclusion. The inverse and
cocycle proofs use this same flow, with exact time cancellation.
No arbitrary previously chosen `NativeCollarData` is claimed smooth.

## Verification

Five mathematical modules and Audit have matching-source receipts for
actual official Lean 4.35.0 exit 0 with zero warnings. `Audit` enumerates
all 89 owned declarations, including private/generated declarations;
all depend only on `propext`, `Classical.choice`, `Quot.sound`. It rejects
owned axioms, unsafe, partial and implementedBy declarations. Explicit
`#check`/`#print axioms` outputs are preserved. See `verification.json`.
Only these new modules were compiled; old verified foundations were reused.

## Exact limits

Actual full-level statements currently use P : Type, matching the accepted
atlas/factor APIs. No native Boundaryless instance is introduced. No smooth
all-slab corner atlas is constructed or required. Transport stays inside a
three-stratum regular band; it does not cross a critical value. Neither
old arbitrary TOP products nor all transported tubes are asserted smooth
or mutually disjoint by this theorem. This does not prove Whitney disks,
Whitney boundary-framing extension, algebraic/geometric duality, DET,
2/3 cancellation, a global proper product or Poincare.
