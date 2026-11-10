**LEAD-CX-OB-ANNULAR — HANDOFF**

**Status: REVIEW_READY / DONE for the statement-freeze assignment. STOPPED for independent review.** Both `annularMajorantTarget` and `idealTheorem81ReductionR2Target` are UNPROVED. No proof of either was attempted. The original theorem is INCOMPLETE.

**Delivered:** `SPEC.md`; two officially compiled statement modules; `TARGET_FREEZE.sha256`; structural statement audit; `REPORT.md`; `EVIDENCE.json`; read-only input hashes; full file hashes.

| Frozen statement source | Source sha256 | Object sha256 |
|---|---|---|
| `source/AnnularMajorantTarget.lean` | `df8dd3ed265f6ab607cc098efedcb197bd39c53e164da4724305bea3e89f57b5` | `f47cea0c76d9015a978334ee365140352bd92f4448f42981a8b44340f92cfa62` |
| `source/IdealTheorem81ReductionR2Target.lean` | `edc7a571132efa160b348c45dfc3b5b5cc64fc0287f135417915a957ac9132c0` | `a533512086b2d42f845d79c3db34c1099a65d7dbe471494d9379d9323eaa314c` |

**Official exit codes:** `AnnularMajorantTarget-001`: 0; `IdealTheorem81ReductionR2Target-001`: 0; `AuditAnnularMajorantStatements-001`: 0. **Probe exit codes:** all four 0. **Failed official/probe counts:** 0/0 for every module. No watchdog kill; no strike threshold reached. Receipts are in `build/` and summarized in REPORT/EVIDENCE.

**Three points for the reviewer:**

1. **Exact scope:** `annularMajorantTarget` has Step 3 explicit, the original `AdmissibleDesign P θ`, every metric realization of exactly `AmbientMinusRel P θ`, the fixed open `annularDomain`, and precisely `Subtype.val ⁻¹' coreUᶜ` as its relative set. It has no successful-support hypothesis and no general manifold restriction premise. Verify this is the intended consumer, including all-realizations quantification and fixed original θ.
2. **Reduction integrity and collar:** the audit confirms only premise 8 is replaced; all other ten premises (including `ambientManifoldTarget`) and `idealTheorem81Target` are unchanged. Check that the relative annular set transports to a set containing the protected collar before weakening it.
3. **Construction feasibility:** SPEC distinguishes actual local shrinking support control from abstract compact ABH. Review the missing locally finite/variable-depth annular construction, whole hairy fibres, overlap handling and inverse convergence. The existing compact endpoint and one global Ambient approximant do not themselves prove the replacement. The route is proposed; no general MSP or Edwards–Kirby deformation theorem is silently assumed.

**Integrity:** the two new source hashes are frozen in `TARGET_FREEZE.sha256`; both new and old freeze checks passed after compilation. All 21 read-only input hashes match. `FILE_HASHES.sha256` lists every regular file in this new scope including this HANDOFF, except the manifest itself to avoid self-reference. No file in the previous majorant-restriction scope or the original frozen handle-model scope was modified. No Git operations, installs, environment/configuration edits, sub-agents or external messages were used.

The task-local TASK template asks for proofs, but the current direct instruction explicitly asks for a statement freeze and stop. This run follows that instruction; no `_holds` theorem for the new targets has been supplied. Await independent review and a new lead instruction.
