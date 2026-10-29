# CX-SUPPORTED-OUTER-CLIP-ZERO-FAMILY author handoff

Proof commit: `f8be39a34073b4533545f11546079b17fd6422bb`.
Raw freeze: `2d37db4907806329801be118e5be3fa6fea74d40` (unchanged).
Status: author verified; independent major semantic review pending.
Global H2/whole-image SDR and full original Freedman4D remain parent-owned.

Import `SupportedOuterZeroMain`; namespace
`Poincare4D.ActualSupportedOuterClipZeroFamily`.

```
obtain ⟨Z⟩ := supportedOuterClipZeroFamilyTarget_holds
  X rc rg hc hg cap g J D B H Lold Cx Q P RC RO E Cs hResidual hWhole
```

Here hc/hg prove the original source radii are positive. The source types are
LITERALLY S=closedBall (0:complex) rc and C=closedBall0 rg in J/D/etc. Root
original rc=1 and rg=r must supply positivity from its real original data.
The only old geometric propositions are ResidualEmbedded J and
WholeSourceRecognition J. There is no full disk-in-caller or successful local
room/invariance/overlap-agreement premise.

Actual returned choices:

- `Z.capRoom : OuterOnlyInvariantRoom rc (capResidual J)` in the ACTUAL
  Cs.localization.refinements.cap.room.coordinate.base;
- `Z.opposingRoom` similarly for rg/opposing residual/base;
- `Z.rho`, `Z.rho_pos`, `Z.rho_le_common`; proof chooses half the actual Cs common
  min radius, positive and ≤ parent common.

The actual old outerOnlyInvariantRoomTarget_holds is APPLIED to the compact
original residuals, their literal disks and the real Cs source bases. The room
records expose U_open, residual_in, caller_in, invariant and endpoint_in. They
allow arbitrary holey/disconnected/EMPTY residuals. The actual original disks
are NOT assumed contained in the callers.

Use `Z.capRoom.U`, `Z.opposingRoom.U`, `Z.rho` directly in the H1 raw target.
Its positive/open/residual/caller/radius inputs are supplied by the corresponding
room fields and Z.rho_pos/rho_le_common. The canonical definitions from
ActualSupportedOpenUnionHomotopy are reused LITERALLY:

```
callerSourceDomain Z.capRoom.U Z.opposingRoom.U Z.rho tag
callerTubeImage D B H Q P Z.capRoom.U Z.opposingRoom.U Z.rho tag
supportedOpenUnion D B H Q P Z.capRoom.U Z.opposingRoom.U Z.rho
```

No disconnected replacement U, different physical map or altered frame occurs.

The formula is `localZeroClip rc rg D B H Q P tag (s,p)`, literally
supportedFamilyEndpoint(tag,(outerOnlyHomotopy familyRadius(tag)(s,p.1),0)).
Returned laws:

- `Z.caller_in_new_domain`: actual caller product inside Cs NEW common domain.
- `Z.caller_clip`: literal clipped-zero source stays in the SAME caller product.
- `Z.joint_continuous`: ContinuousOn localZeroClip on I times actual caller
  product; SAME physical_native_smooth at time1 is used.
- `Z.in_tube`, `Z.in_union`: maps into SAME actual canonical tube/union.
- `Z.start`: exact vertical endpoint Etag(p.1,0) at stage0, all source p.
- `Z.finish`: endpoint in LITERAL cap image original disk union g image original
  disk; SAME refined room physical_zero supplies the actual cap/g equality.
- `Z.fixed_disk_zero`: every original-disk zero source stays the original cap/g
  point for EVERY stage time, even if not in a chosen residual.
- `Z.cell_agreement tag j p hp hx s`: for EVERY original caller tube point in
  an actual CLOSED joint cell, localZeroClip at EVERY s:I equals the endpoint
  at1 of the SAME stored Cx.cells.homotopy on the ORIGINAL physical point.

Cell compatibility internally APPLIES the actual source-core factory. Its
proved overlap_source yields p.1 in the correct original disk. Old outer-only
homotopy fixes every disk point, and SAME Cs.cell_agreement at1 identifies the
vertical endpoint with the stored cell endpoint. No new source membership or
successful patch compatibility is assumed.

Final clean official receipts:

- SupportedOuterZeroTarget-001.json
- OuterZeroGeometryCore-002.json
- SupportedOuterZeroMain-001.json
- AuditSupportedOuterZero-001.json

Audit: 48 owned / 0 private / 4 generated declarations; 22,653 actual closure
constants; 45 required actual suppliers; 1 literal unchanged raw; standard
propext/Classical.choice/Quot.sound only. No owned axiom/unsafe/partial/
implementedBy and no unsafe actual closure. All final builds exit0 with zero
warnings. VERIFICATION.json rehashes all four source/snapshot/object/log/config/
wrapper receipts, exact raw, inherited provider order/aliases and seven real
reused supplier modules. Reproduce with environment/verify.py. The ordinary
failed first geometry attempt is preserved and excluded from final proofs.

H1 author owns global FIRST map. Root owns actual global H2 open-cover gluing,
concatenation and the original-only whole-image SDR/full ledger adapter. No full
normal-zero original-image preimage characterization, global H2, full SDR,
canonical frame, Casson or DET is claimed here. Only this exclusive new scope
was written and committed; other WIP/staging, old choices and synced sources
remain untouched.
