# One-triad contract R4

Items 1–3 are delivered. Item 4 uses the lead-authorized L2 missing-field
alternative. A usable §10 adapter remains OPEN. The original
`poincare_4d_topological` is INCOMPLETE.

## Frozen contract

`PLAN.md` gives the field-by-field changes. `TriadContractR4Target.lean`
imports the exact R3 topological, regular, homological and marked records.
It changes only the six characteristic/attachment regularity fields and
adds four explicit open-face smoothness requirements implementing L1.
The corner is exactly `Foot k ∩ FreeFace k`. Characteristic cells are
smooth with injective derivative on its complement. Regular attachment
maps and characteristic face restrictions are smooth on the open faces.
Continuity, actual quotient realizations, full seam/free-face equations,
standard intrinsic handle smooth structures, collars, regular transports,
actual singular homology, generator equations and marks are retained.

`TARGET_FREEZE.sha256` fixes the target at
`6c507d43babe837fa1ea00146c5cde85cc224b38d79e1904939852d359d794a0`.
The R3 frozen target and every supplier source were read-only.

## Product instance

`Instances4.lean` defines `Poincare4D.TriadContractR4.noHandles4`
and has exact type

```lean
OneTriad4 NoHandles.X NoHandles.X NoHandles.X Sphere4 Sphere4
```

Here `NoHandles.X` is the nonempty product `Sphere4 × unitInterval`.
The retained projections are taken directly from R3's compiled
`ProductInstance.noHandles`. Present-handle requirements have empty label
types. This is an honest zero-handle instance and supplies no nonempty
handle case. `noHandles4_boundary_zero` proves

```lean
noHandles4.boundary = 0
```

The boundary is the same derived singular-homology connecting composite
as R3, since its filtration and homology data are the same imported terms.

## Corner sanity

`CornerSanity4.lean` proves `cornerMap_hasFDerivAt`, computing the derivative of the
imported polynomial model `cornerMap(u,v,z) = (u*v,u-v,z)` as

```text
(a,b,c) ↦ (v*a + u*b, a-b, c).
```

`cornerMap_off_corner_tangent` proves this derivative injective when
`u ≥ 0`, `v ≥ 0` and `(u,v) ≠ (0,0)`, because `u+v ≠ 0`.
The proof includes the open foot and open free-face rays.
`cornerMap_smooth` proves Euclidean smoothness.
`off_corner_does_not_force_corner_tangent` gives a smooth local map with
this off-corner tangent property and noninjective derivative at zero,
using the imported `cornerMap_not_immersed` theorem.

`r4_three_tangent_off_corner` checks the R4 tangent projection's restricted
premise. `corner_excluded` proves that premise unavailable at any actual
foot/free corner. The audit checks the exact types of BOTH R4 tangent
projections and the complete structure-field inventory.
`full_free_face_boundary4` proves that the unchanged full free-face
formula still puts the characteristic free face on the final boundary.

The local theorem `no_immersed_last_handle_corner` continues to conclude
noninjectivity whenever its Euclidean hypotheses hold. R4 supplies no
contradictory injectivity requirement at that corner. The compiled model
establishes local compatibility of this relaxation. It is a Euclidean
germ test, with no construction of a nonempty-handle `OneTriad4` or global
logical independence theorem about all R4 fields.

## Exact §10 consumer gap

`Section10AdapterTarget.lean` is frozen together with `ADAPTER_GAPS.md`
by `SECTION10_ADAPTER_FREEZE.sha256`. It pins the consumer's exact
`CanonicalPresentationR3` and indexed `PresentationExportR3 Q` types.
`SameSourceCarriers T C` states the necessary initial/middle/final
homeomorphisms and commuting equations for the SAME T's characteristic
inclusions, feet, cells and handle indices. It has no supplied inhabitant.
`old_export_requires_corner_tangent` proves that the old canonical record
still entails the three-layer corner tangent requirement.

The gap list gives exact old field names and reasons. These include
ambient realization inside the SAME `W U`, smooth initial/middle stages,
old corner-model face charts and normal forms, exact collar compatibility,
a common handle smooth structure, and global cell smoothness/injective
derivatives at corners. R4 does not supply those fields. The list also
specifies every required same-source orientation, singular-homology basis,
incidence, class-lift and marked-tube comparison, and all legacy export
face/map equations. No `toSection10Export` implementation or existence
claim is introduced. This is L2's explicitly permitted missing-field
alternative.

The four review obligations remain scoped as recorded in that list.
Actual B/X chunk provenance and side-free realization, the B-class-to-tail
basis comparison, H2 and the six-dimensional exchanged-boundary/intersection
comparison remain OPEN. No cancelling-pair instance was attempted.

## Build and audit evidence

Every mathematical module was probed before its official build. Commands
are the prepared `python3 environment/build.py <Module>` and
`python3 dev/probe/run.py dev/probe/X.lean [X.olean]`, using Lean 4.35.0
with 240-second and 8-GiB caps. No toolchain, environment, configuration,
Git state, installation, network or sub-agent operation was used.

| Module | Official receipt | Exit |
|---|---|---|
| TriadContractR4Target | build/TriadContractR4Target-001.json | 0 |
| Instances4 | build/Instances4-001.json | 0 |
| CornerSanity4 | build/CornerSanity4-001.json | 0 |
| Section10AdapterTarget | build/Section10AdapterTarget-001.json | 0 |
| AuditR4 | build/AuditR4-001.json | 0 |

Official AuditR4-001 and probe 013 pass over 138 owned declarations, including private and
generated names. Its module counts are 69 target, 21 instance, 16 corner
and 32 adapter declarations. The audit module declares zero constants.
It checks exact theorem/projection types, the full R4 field inventory,
derived-map status, owned safety, absence of owned axioms and transitive
axiom dependencies. Its explicit multi-root closure traversal checks
lookup before consulting the visited cache, and throws on unknown
constants. It traverses types, opaque bodies, inductives, constructors and
recursor rules. Both runs cover 45,271 constants with axiom set exactly
`propext`, `Classical.choice`, `Quot.sound`.

All five official builds are warning-free. VERIFICATION.json checks their
current source, source snapshot, log, environment and object hashes against
the exit-0 receipts. It also checks nine resolved supplier modules against
their original source-bound receipts. Three interface objects resolve to
byte-identical copies in the skeleton object directory, with their receipts
in the original interface scope. Both freeze manifests and the owned-source
forbidden-token scan pass. Imported libraries were reused from the prepared
environment. The audit checks their reachable axiom dependencies.

HANDOFF.md records attempts and residual obligations. Failed probes and the
interrupted adapter probe are retained. Every module remains below its strike
limits. FILES.sha256 fingerprints the delivered scope files.
