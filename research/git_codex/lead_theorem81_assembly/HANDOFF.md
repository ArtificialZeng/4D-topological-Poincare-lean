# LEAD-CX-T81-ASSEMBLY — final handoff

Status: **DONE**. The reduction R2 and conditional ideal Theorem 8.1 are officially compiled, and the exact-type/all-owned/dependency audit passed. The original theorem remains **INCOMPLETE**.

Scope: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_theorem81_assembly`.

## Delivered results

Namespace: `Poincare4D.IdealHandleModel`.

| Theorem / gate | Exact type or assertion | Official receipt | Exit |
|---|---|---|---:|
| `idealTheorem81ReductionR2_holds` | `idealTheorem81ReductionR2Target` | `build/IdealTheorem81ReductionR2-001.json` | 0 |
| `idealTheorem81_of_annularMajorant` | `annularMajorantTarget → idealTheorem81Target` | `build/IdealTheorem81Conditional-001.json` | 0 |
| `AuditTheorem81Assembly` | exact frozen types/origins/hashes, all owned safe/std3, ten premise dependencies | `build/AuditTheorem81Assembly-001.json` | 0 |

Each proof module was officially compiled before development of the next; this handoff was updated after each endpoint. The conditional theorem supplies the accepted Step 3 and all nine other proved premise slots. **Its sole remaining hypothesis is `annularMajorantTarget`.** No annular-majorant producer is imported or claimed proved here.

`REPORT.md` explains the proof, line counts and retained scope. The explicit chart homeomorphism, protected-set inclusion, local compactness and canonical quotient comparison are proved/reused without any target change. The frozen R2 premise list is sufficient: no missing hypothesis or mathematical obstruction was found.

## Audit

The gate throws unless the reduction has exactly its target constant type and the conditional theorem has exactly the arrow built from the two frozen constants. It pins the target modules `IdealTheorem81ReductionR2Target`, `AnnularMajorantTarget`, `IdealHandleTargets`, their resolved object paths and the frozen source/object SHA-256 values.

All **13 owned constants**, including generated auxiliary declarations, are safe and use only `propext`, `Classical.choice`, `Quot.sound`. The gate rejects owned axioms, unsafe/partial declarations, implementedBy replacements and nonstandard transitive axioms. Its dependency traversal follows every owned auxiliary declaration and checks the conditional theorem's use of R2 and all ten accepted proofs, with each accepted proof's origin module pinned:

| Accepted premise proof | Origin module |
|---|---|
| `Poincare4D.IdealDesign.idealStepThree_holds` | `IdealStepThree` |
| `Poincare4D.IdealWholeModel.idealAmbientRelation_holds` | `IdealAmbientRelation` |
| `Poincare4D.IdealWholeModel.idealAmbientLocalization_holds` | `IdealAmbientLocalization` |
| `Poincare4D.IdealHandleModel.annularSaturation_holds` | `AnnularSaturation` |
| `Poincare4D.IdealHandleModel.typeIIIFlat_holds` | `HandleTypeIIIFlat` |
| `Poincare4D.IdealHandleModel.handleQuotientTopology_holds` | `HandleQuotientTopology` |
| `Poincare4D.IdealHandleModel.ambientManifold_holds` | `AmbientManifold` |
| `Poincare4D.IdealHandleModel.majorantTransport_holds` | `MajorantTransport` |
| `Poincare4D.IdealHandleModel.annularCollarGluing_holds` | `AnnularCollarGluing` |
| `Poincare4D.IdealHandleModel.singleFlatCellCompletion_holds` | `SingleFlatCellCompletion` |

The annular-saturation and ambient-manifold slots are retained for frozen-interface compatibility; the revised reduction does not invoke them directly. The conditional application explicitly supplies both accepted proofs, which the dependency check verifies. This is not a claim that those two premises are logically indispensable to the new assembly.

Official output includes:

```text
OWNED_TOTAL 13
EXACT_FROZEN_TYPES_ORIGINS_HASHES_ALL_OWNED_SAFE_STD3_TEN_PREMISES_PASS
```

## Official receipts, failures and line counts

Commands: `python3 environment/build.py <Module>` from this scope. Every official build passed on attempt 001. **Zero official failures, zero watchdog kills.** The environment and runners were unchanged; caps remained 240 seconds / 8 GiB. Successful reduction logs contain only style suggestions.

| Module / receipt stem | Exit | Official failures | Task failed probes | Source lines | Peak RSS KiB | Source SHA-256 |
|---|---:|---:|---:|---:|---:|---|
| `AuditTheorem81Assembly-001` | 0 | 0 | 2 | 96 | 4132720 | `0122a3eff758143e3091625d877f9ae18a18c2b303710a442807ff8a246178e1` |
| `IdealTheorem81Conditional-001` | 0 | 0 | 0 | 26 | 3673440 | `55208459d768da45cd3ffef96e4888370f52501d6282ebc86883845a449ea317` |
| `IdealTheorem81ReductionR2-001` | 0 | 0 | 1 | 99 | 3794976 | `e2e37e4fa6923ccf81c46cfa90cee192129cdc0b24c91c80071808a7ba47e4a7` |

Source line counts include comments/imports/blanks: 125 proof-module lines, 96 audit lines, total 221. All current official sources, snapshots, objects, logs and environment hashes were recomputed and match their receipts.

## Probe ledger

Commands: `python3 dev/probe/run.py dev/probe/<Module>.lean [<Module>.olean]`. Probes are development records, not official evidence. Prepared runs 001–002 predate this task; 003 is the prescribed first import run performed for this task.

| Run | Origin | Exit | Watchdog kill |
|---|---|---:|---|
| `001-Imp` | prepared | 1 | None |
| `002-Imp` | prepared | 0 | None |
| `003-Imp` | this task | 0 | None |
| `004-IdealTheorem81ReductionR2` | this task | 1 | None |
| `005-IdealTheorem81ReductionR2` | this task | 0 | None |
| `006-IdealTheorem81Conditional` | this task | 0 | None |
| `007-AuditTheorem81Assembly` | this task | 1 | None |
| `008-AuditTheorem81Assembly` | this task | 1 | None |
| `009-AuditTheorem81Assembly` | this task | 0 | None |

Prepared run 001 failed an import; prepared run 002 and task import 003 passed. Task failures: reduction 004 cleared the original admissibility proof while unpacking; it was reconstructed from the same witnesses and 005 passed. Audit 007–008 needed the monadic `mkArrow` API and explicit `liftCoreM`; 009 passed. Conditional 006 passed immediately. Thus there were **three task-authored failed probes**, plus one preserved preparation failure. No module approached the three-failed-official / fifteen-failed-probe stop rule.

## Scope and boundaries

This provides the conditional ideal-design result for link 4 of the reviewed chain. It does not close the independent annular-majorant obligation, the 4D heightwise/branch-dependent actual S(Q) comparison, the actual common quotient `CH/{gaps⁺}`, actual β approximation, collar/framing normalization or §10 threading/return. It does not prove the original theorem.

All writes stayed inside this new scope. Frozen sources, other scopes, Git state, environment/configuration and toolchains were not edited. No installation, sub-agent, session control or external message was used. No new axiom or admitted mathematical statement was introduced.

## SHA-256 file ledger

The following table hashes every payload file except `HANDOFF.md` and `SHA256SUMS`. `SHA256SUMS` hashes every other file, **including this handoff**, excluding only itself to avoid a circular digest. The handoff's concrete hash is therefore recorded there. Verify all payloads with `shasum -a 256 -c SHA256SUMS`.

| File | SHA-256 |
|---|---|
| `REPORT.md` | `717c566d5932e44ce906d6c9c7d24e01a6886305a42d194a12495a34906c76ee` |
| `TASK.md` | `03458ad2a10fc3f8b28ca9822052705618ffe48708d4d09e124f28fa8acfc8de` |
| `build/AuditTheorem81Assembly-001.json` | `64f39cca43db0804f9f5d28dd8c172be60d05cfc9a7074328e7b619999d3b9d0` |
| `build/AuditTheorem81Assembly-001.log` | `39b6006213986a05b707c278df9eaa0412bc3d1deb6fe776b635fc5b9f427acc` |
| `build/AuditTheorem81Assembly-001.source.lean.txt` | `0122a3eff758143e3091625d877f9ae18a18c2b303710a442807ff8a246178e1` |
| `build/IdealTheorem81Conditional-001.json` | `3bc3ee6b8b6d93684274c0f04346fc3f914ba17cfe77a79d95b9ef667179e69d` |
| `build/IdealTheorem81Conditional-001.log` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `build/IdealTheorem81Conditional-001.source.lean.txt` | `55208459d768da45cd3ffef96e4888370f52501d6282ebc86883845a449ea317` |
| `build/IdealTheorem81ReductionR2-001.json` | `8888f2cddfc85ba4d0f496e9df08289beeb25b0e2fb82b7cce8c254db5002155` |
| `build/IdealTheorem81ReductionR2-001.log` | `fd5e6057303efab606e16f84b762eb15634b1e322144200fd6d339a6b8fc6598` |
| `build/IdealTheorem81ReductionR2-001.source.lean.txt` | `e2e37e4fa6923ccf81c46cfa90cee192129cdc0b24c91c80071808a7ba47e4a7` |
| `dev/probe/AuditTheorem81Assembly.lean` | `0122a3eff758143e3091625d877f9ae18a18c2b303710a442807ff8a246178e1` |
| `dev/probe/IdealTheorem81Conditional.lean` | `55208459d768da45cd3ffef96e4888370f52501d6282ebc86883845a449ea317` |
| `dev/probe/IdealTheorem81ReductionR2.lean` | `e2e37e4fa6923ccf81c46cfa90cee192129cdc0b24c91c80071808a7ba47e4a7` |
| `dev/probe/Imp.lean` | `075fe9b2fce5ec73f62848a2d231948c2621f339a4538b2779d232d0ef3a76bc` |
| `dev/probe/objs/AuditTheorem81Assembly.olean` | `684a803bd9a0c066477a43a43c9eea6a2113b819848057e88e90b78f34c5ecc4` |
| `dev/probe/objs/IdealTheorem81Conditional.olean` | `dd0da1bd62b7c197d5a44462c5917c5b553af2cf275fcacd7391eb70a670cc3d` |
| `dev/probe/objs/IdealTheorem81ReductionR2.olean` | `6bb4fd3297d603f04a81f28bba5e700e7df079e85501b7a76689a68859d27766` |
| `dev/probe/run.py` | `2fdf4e6e9dfb2c70b53b3617fc23a5fff80ab1acaaeb85ef308786d706a488c5` |
| `dev/probe/runs/001-Imp/Imp.lean.txt` | `075fe9b2fce5ec73f62848a2d231948c2621f339a4538b2779d232d0ef3a76bc` |
| `dev/probe/runs/001-Imp/log.txt` | `619651209dbfa2ff8754db0dbc1f7019d52dad05bd87ae02fcd03004bcb08470` |
| `dev/probe/runs/002-Imp/Imp.lean.txt` | `075fe9b2fce5ec73f62848a2d231948c2621f339a4538b2779d232d0ef3a76bc` |
| `dev/probe/runs/002-Imp/log.txt` | `1856b99b4851734bcb3bc41654d6ef9a9eb3f60f034569f59b4a3ad01898b40d` |
| `dev/probe/runs/003-Imp/Imp.lean.txt` | `075fe9b2fce5ec73f62848a2d231948c2621f339a4538b2779d232d0ef3a76bc` |
| `dev/probe/runs/003-Imp/log.txt` | `6f3d0280cbcfa6363965c5a2938c6b87f7053a42dd516e8a6a310d858b98681d` |
| `dev/probe/runs/004-IdealTheorem81ReductionR2/IdealTheorem81ReductionR2.lean.txt` | `1bdde571c8ec3face22f634003df2c85f36213c3e9199f377ef86679b4a62e58` |
| `dev/probe/runs/004-IdealTheorem81ReductionR2/log.txt` | `e2a3d04552d108e375e42bc51fe02d8b749c1d49bcef7c5cbb77e9fcc06b5551` |
| `dev/probe/runs/005-IdealTheorem81ReductionR2/IdealTheorem81ReductionR2.lean.txt` | `e2e37e4fa6923ccf81c46cfa90cee192129cdc0b24c91c80071808a7ba47e4a7` |
| `dev/probe/runs/005-IdealTheorem81ReductionR2/log.txt` | `16649a1d99c61a7a433d92e4a534d8d311bf7462746595674028496d3a843274` |
| `dev/probe/runs/006-IdealTheorem81Conditional/IdealTheorem81Conditional.lean.txt` | `55208459d768da45cd3ffef96e4888370f52501d6282ebc86883845a449ea317` |
| `dev/probe/runs/006-IdealTheorem81Conditional/log.txt` | `13932044dc1b331861fab64b9bac4533386729587d684e5afe560b54daeb5c5a` |
| `dev/probe/runs/007-AuditTheorem81Assembly/AuditTheorem81Assembly.lean.txt` | `5b178d9739aca34fc22630067218d13e58c177806f5c1e2c3c87050714d48486` |
| `dev/probe/runs/007-AuditTheorem81Assembly/log.txt` | `3a75d81df115b89a549ae1f717ac2c6d0f686afb0e8b301d7b2ce96554c12897` |
| `dev/probe/runs/008-AuditTheorem81Assembly/AuditTheorem81Assembly.lean.txt` | `d42195d5ca6c1dc29c66b00ae523f47f5f6ea7f63c799c47d6802d169bdc1daf` |
| `dev/probe/runs/008-AuditTheorem81Assembly/log.txt` | `f8e92fc0d16d5a43596cf253f9f82888bc6f551de35d02526581c4f3dffe054f` |
| `dev/probe/runs/009-AuditTheorem81Assembly/AuditTheorem81Assembly.lean.txt` | `0122a3eff758143e3091625d877f9ae18a18c2b303710a442807ff8a246178e1` |
| `dev/probe/runs/009-AuditTheorem81Assembly/log.txt` | `17919f312a1c457edcee821c1bad694467ca98ab59886cb5bd849010ae262251` |
| `environment/build.py` | `d25f426c1ccf9d753dc6f85853c8d5799f6420fa1d315e8a789b9f7c3f826434` |
| `environment/environment.json` | `1e094fc6266a5b34796db61800906af566ad59251e409698c7d2dde5c9792e22` |
| `objects/AuditTheorem81Assembly.olean` | `684a803bd9a0c066477a43a43c9eea6a2113b819848057e88e90b78f34c5ecc4` |
| `objects/IdealTheorem81Conditional.olean` | `dd0da1bd62b7c197d5a44462c5917c5b553af2cf275fcacd7391eb70a670cc3d` |
| `objects/IdealTheorem81ReductionR2.olean` | `2860e70d92d61a51c86de9019b47d389c6e57140f8373692e7f8425c487302f2` |
| `source/AuditTheorem81Assembly.lean` | `0122a3eff758143e3091625d877f9ae18a18c2b303710a442807ff8a246178e1` |
| `source/IdealTheorem81Conditional.lean` | `55208459d768da45cd3ffef96e4888370f52501d6282ebc86883845a449ea317` |
| `source/IdealTheorem81ReductionR2.lean` | `e2e37e4fa6923ccf81c46cfa90cee192129cdc0b24c91c80071808a7ba47e4a7` |
