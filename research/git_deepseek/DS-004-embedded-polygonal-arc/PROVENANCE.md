# DS-004 provenance record

Task: `DS-004-EMBEDDED-POLYGONAL-ARC`.
Owner/worktree: DeepSeek CLI worker3, `/Users/zeng/Lean4D-worktrees/deepseek-3`.
Branch: `agent/deepseek-3`; HEAD at audit start and end:
`a88a28aeeed7eddb7d244ba56cdb963498440ef1`.
This record is descriptive; no Git commit, merge, reset, or push was performed.

## Deliverables and exact hashes

| File | SHA-256 |
|---|---|
| `EmbeddedPolygonalArc.lean` | `cdd71862a90a66f2d1122e636666f39472accf42104f41b8b68e9ed85bf8ac9e` |
| `reference/SegmentAvoidance.lean` | `2177a8921d41b4e806e44a87cfdeb7d692e863cb2daa55c214eec6e377afde2a` |
| `Scratch.lean` (development only) | `dfd860cd40814adf3eaf8d5d679effa6af9c1626c09f57501b37de12e1ccf426` |
| `TARGET.md` | `ef91a58f46d31fead5c06bcebc258cede7b9ecc575a979049006874d08b58baf` |
| `REPORT.md` | `9a966eee43c83d3828e9c7363be46fb2b97dd55b56d57e5603d9b5347b848673` |
| `check.sh` (development wrapper) | `95ddc63718f99e62d81f775032ccbb7b52569b9d5491c0b7ccd38ac184985539` |

`EmbeddedPolygonalArc.lean` and `reference/SegmentAvoidance.lean` are the two
sources in the official `tools/lean_check.py` invocation. `Scratch.lean` is
not imported by either source and is not part of the official audit.
`TARGET.md`, `REPORT.md`, and this file were written after the official check
and do not change either checked source.

## Geometric input chain

The reference module is a byte-for-byte copy of the DS-002 repair source (the
copy itself was not edited):

- copied source SHA-256:
  `2177a8921d41b4e806e44a87cfdeb7d692e863cb2daa55c214eec6e377afde2a`;
- proof commit: `ca5c997a80a931f44fae8ee629ecb382692d98ec`;
- independent nonauthor review: `ffd1bc43f3fa332f9c322b8d2f027659e8255052`;
- proof integration commit: `7141b94f`;
- peer integration commit: `08fba8ca7c30633323fe2c6a0a526f3443e6c321`;
- acceptance commit on `integration`:
  `bcd2acb1205b3a44b137953bb1c33c49c5448bfc`
  (commit message: “Accept scoped whole-segment avoidance after independent and
  integration gates”);
- acceptance evidence:
  `coord/milestones/DS-002-SEGMENT-REPAIR/L1_ACCEPTED.json`, which records
  `state: VERIFIED`, `formal_verification: PASS`,
  `model_semantic_review: INDEPENDENT_NONAUTHOR_PASS`,
  `actual_integration_fresh: 1`, `actual_integration_all_owned: 22`,
  and `full_original_theorem_proved: false`. Human expert semantic review is
  recorded as `NOT_RECORDED`.

The copied module was compiled separately in this worktree as
`SegmentAvoidance.olean` with SHA-256
`88a527134757f6126d1e7aeb3675ae1ab65cd40b175a92fc9e47c702b1b17e0d`, exactly
the same object hash recorded by the DS-002 integration verification. This
supports byte-level and compiled-object provenance; it is not a new semantic
review of DS-002. The author of this DS-004 result is not the author of the
geometric producer, and no claim is made that DeepSeek independently closed the
DS-002 whole-segment task.

The `integration` acceptance commit was inspected from the shared Git object
database; it was not merged into `agent/deepseek-3`, and no file from another
worktree was edited.

## Concatenation-helper reuse

`Freedman4D.injective_trans` in `EmbeddedPolygonalArc.lean` is adapted from
`DifferentialGeometry.Topology.injective_trans`, lines 14–37 of
`DifferentialGeometry/Topology/LoopSpace/InjectiveLoop.lean` in the reference
repository:

- Copyright (c) 2026 DifferentialGeometry contributors;
- released under Apache 2.0;
- authors: DifferentialGeometry contributors.

The statement and the 24-line proof are reused with Mathlib-only imports and
explicit attribution in the module header and at the declaration. This is not
presented as a novel proof. The reference file is read-only external material.

## Native APIs and test provenance

The checked source uses native `Path.segment`, `Path.range_segment`,
`Path.segment_injective_of_ne`, `Path.trans_range`,
`Continuous.isClosedEmbedding`, `EuclideanSpace.single`, and
`PiLp.single_apply`. It introduces no custom axiom, opaque path, or weakened
definition.

`Scratch.lean` is retained development scratch. It contains the original
constant-first-coordinate experiment and native coordinate checks that were
moved into the checked `test_segment_coord0` and `genuine_obstacle_test`
declarations. It is not imported by the checked source and makes no additional
claim.

## Verification record

- Official command:
  `python3 tools/lean_check.py --task DS-004-EMBEDDED-POLYGONAL-ARC research/git_deepseek/DS-004-embedded-polygonal-arc/reference/SegmentAvoidance.lean research/git_deepseek/DS-004-embedded-polygonal-arc/EmbeddedPolygonalArc.lean`
- Evidence:
  `coord/milestones/DS-004-EMBEDDED-POLYGONAL-ARC/20261018T123310Z/`
- `verification.json` status: `AUTHOR_KERNEL_PASS_PENDING_PEER`;
  `all_owned_count: 32`; `axiom_audit_exit: 0`;
  `loaded_module_count: 4855`;
  `source_compiled_from_own_worktree: true`;
  `outputs_isolated: true`;
  `peer_review_complete: false`;
  `full_original_theorem_proved: false`.
- Both compile runs exited `0` with empty diagnostics
  (`SegmentAvoidance.txt` and `EmbeddedPolygonalArc.txt` are zero bytes).
- All 32 owned declarations (20 main plus 12 compiler-generated auxiliaries)
  use only `propext`, `Classical.choice`, and `Quot.sound`; no
  `sorry`/`admit`/`sorryAx`/`unsafe`/`partial`/implemented-by declaration was
  found.
- Lean `4.35.0` (arm64-apple-darwin24.6.0, commit
  `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Release); driver SHA-256
  `cc8c14515e165088b42bb4096a8c4ae681f2bfe6dc0c155396aa1b469afa68ef`;
  tool SHA-256
  `d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf`.
- Target object hashes:
  `EmbeddedPolygonalArc.olean`
  `3ab68615061dbea6e42b38dd5d84d5635ca97f2bbda59c5aa7f3b4144c0a29cd`;
  `SegmentAvoidance.olean`
  `88a527134757f6126d1e7aeb3675ae1ab65cd40b175a92fc9e47c702b1b17e0d`.
- The driver records that the pinned dependency caches do not supply a
  dependency-cache hash lock; that limitation is inherited, not created here.

## Boundary and non-claims

This is a finite compact two-leg polygonal arc. It is not a proper infinite ray,
not locally flat, and not a normal tube or product chart. It does not prove
arbitrary protected-arc avoidance, a global ray/tube theorem, or the original
Freedman theorem. The reused reference concatenation helper is credited; no
global ray or tube statement is claimed.

No edits were made outside
`research/git_deepseek/DS-004-embedded-polygonal-arc/` and
`coord/milestones/DS-004-EMBEDDED-POLYGONAL-ARC/`. No Git mutation, network
operation, model/account change, or browser/GUI control was performed.
