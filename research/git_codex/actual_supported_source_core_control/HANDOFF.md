# CX-SUPPORTED-SOURCE-CORE-CONTROL author handoff

Proof commit: `2edd7f63e7ce3d4d94635a611af12214f6fadefa`.
Raw freeze: `a68e5f1019dbe1d660cfeb634ec8e723c6d79493` (unchanged).
Status: author verified; independent major semantic review pending.
The original full Freedman4D theorem remains parent-owned and unproved.

Import `SupportedSourceCoreMain`; namespace
`Poincare4D.ActualSupportedSourceCoreControl`.

```
obtain ⟨SC⟩ := supportedSourceCoreControlTarget_holds
  X cap g S C J D B H Lold Cx Q P RC RO E Cs hWhole
```

Only SAME actual Cs:SupportedCrossOverlapScaling and old
hWhole:WholeSourceRecognition J are used beyond the retained old packets.
No successful source-cover or overlap-membership premise is added.

Definitions:

- `originalCore cap g S C = cap '' S ∪ g '' C`, literally.
- `familySource S C true = S`, false = C; tags are genuine family tags.
- `familyResidual J true = capResidual J`, false = opposingResidual J.
- `familyMap cap g true z = cap z`, false = g z.
- `cellInteriors J = ⋃ j, interior (jointCells ... j)`.
- `residualZeroImage D B H Q P tag` is the image of the actual original residual
  source by `z ↦ supportedFamilyEndpoint D B H Q P tag (z,0)`.

SC exposes the following CONCLUSIONS:

```
SC.core_cover : originalCore cap g S C ⊆
  (cap '' capResidual J ∪ g '' opposingResidual J) ∪ cellInteriors J

SC.core_zero_cover : originalCore cap g S C ⊆
  (residualZeroImage D B H Q P true ∪ residualZeroImage D B H Q P false) ∪
    cellInteriors J
```

`SC.residual_zero_domain tag z hz` puts every actual residual (z,0) in the
actual NEW common min-radius product of Cs.localization.refinements.
`SC.zero_value tag z hz` identifies actual supportedFamilyEndpoint(tag,(z,0))
with the correct original cap/g at z on original S/C. Thus the ZERO-cover
contains genuine residual zero points in the actual domain used by gluing.

For EVERY actual tube/CLOSED-cell overlap:

```
SC.overlap_source_interior tag j p hp hx
SC.overlap_source tag j p hp hx
```

Here hp is p in the exact Cs.localization overlapFamilyDomain, and hx is its
supportedFamilyEndpoint in the actual joint CLOSED cell j. The first concludes
`p.1 ∈ interior (familySource S C tag)` and the second ordinary membership.
These are the source facts needed to apply the already proved outer-only source
clip fixedness at tube/cell intersections when original S/C is the source disk.

Proof source `SourceCoreGeometryCore` reuses the real jointCellInteriorTarget
producer, whole original source preimages and cap/opposing open-foot unions for
the literal cover. No weak image/tube cover is substituted. Overlap source proof
uses actual Cs.localization.recovered q, original branch_cell_eq, recovered
physical cell iff cut≤0, genuine room.radial_pos and Circle norm=1 to obtain
the actual original CLOSED branch foot. An explicit ALL6 lemma then applies
J.cap_feet_interior/opposing_feet_interior: mixed cap/opposing, BOTH cap-self
branches and BOTH opposing-self branches. No local self f=g substitution for
whole original S/C occurs. Empty source/index cases are included.

Final clean official receipts:

- SupportedSourceCoreTarget-001.json
- SourceCoreGeometryCore-002.json
- SupportedSourceCoreMain-001.json
- AuditSupportedSourceCore-001.json

Audit: 31 owned / 0 private / 2 generated declarations, closure 22,442,
46 required suppliers, 1 exact literal raw, only propext/Classical.choice/
Quot.sound. No owned axioms/unsafe/partial/implementedBy, no unsafe actual
closure. All final builds exit 0 with zero warnings. VERIFICATION.json rehashes
all four source/snapshot/object/log/config/wrapper receipts, frozen raw, inherited
provider order/aliases and seven real reused supplier modules. Reproduce with
`environment/verify.py`. The first geometry receipt's two unused-section warnings
are preserved as development history and excluded from final clean receipts.

Root owns original-only adapter, full global SDR and ledger/main. Separate H1
gluing author and root outer-only clip application consume these facts. No full
normal-zero preimage characterization, whole-U homotopy, SDR, canonical frame,
Casson or DET claim is made here. Only this exclusive new scope was written.
