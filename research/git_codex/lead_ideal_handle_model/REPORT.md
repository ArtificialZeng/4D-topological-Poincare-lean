# Build and proof report — LEAD-CX-H10B

2026-11-11. Requested definition/statement phase DONE; independent semantic review pending. Theorem8.1 and the original theorem are NOT proved.

## Exact extent

Explicit normalized handle, polar annular chart, central type III set, full generated alpha relation and canonical quotient are defined. The main ideal recognition/majorant theorem, conditional reduction and eight named intermediate/tool propositions are frozen as definitions of propositions. No theorem asserts any of those targets.

Proved sanity: polar inverse laws, chart continuity/injectivity/openness and exact image, nonempty chart and type III set, tube/cell and collar/cell disjointness, closed protected collar, full-handle cover, and the exact central equivalence class. The all-owned gate passes for 88 declarations in five modules; transitive axioms are contained in propext, Classical.choice, Quot.sound, with no owned axiom or unsafe/partial/implementedBy declaration.

## Every official receipt

Commands were `python3 environment/build.py <Module>` under the supplied Lean4.35.0 environment. Every attempt used the unchanged 240s/8GiB runner. Earlier successful snapshots are retained; only the latest current-source receipts certify the final files.

| Receipt in build/ | Exit | Current source hash matches | Peak RSS KiB |
|---|---:|---|---:|
| [AuditIdealHandleModel-001.json](build/AuditIdealHandleModel-001.json) | 0 | superseded success | 4077472 |
| [AuditIdealHandleModel-002.json](build/AuditIdealHandleModel-002.json) | 0 | yes | 4075168 |
| [IdealHandleDecomposition-001.json](build/IdealHandleDecomposition-001.json) | 0 | yes | 3812896 |
| [IdealHandleModel-001.json](build/IdealHandleModel-001.json) | 0 | superseded success | 3827456 |
| [IdealHandleModel-002.json](build/IdealHandleModel-002.json) | 0 | yes | 3817728 |
| [IdealHandleRelationSanity-001.json](build/IdealHandleRelationSanity-001.json) | 0 | superseded success | 3797120 |
| [IdealHandleRelationSanity-002.json](build/IdealHandleRelationSanity-002.json) | 0 | yes | 3819232 |
| [IdealHandleSanity-001.json](build/IdealHandleSanity-001.json) | 0 | yes | 3839248 |
| [IdealHandleTargets-001.json](build/IdealHandleTargets-001.json) | 0 | superseded success | 3796032 |
| [IdealHandleTargets-002.json](build/IdealHandleTargets-002.json) | 0 | superseded success | 3797328 |
| [IdealHandleTargets-003.json](build/IdealHandleTargets-003.json) | 0 | yes | 3799600 |

There are 11 official attempts, all exit0, no official failure and no watchdog kill. Current certified endpoints: Model002, Decomposition001, Targets003, Sanity001, RelationSanity002, Audit002. Audit002 imports the final target object.

## Every probe compile

Commands were `python3 dev/probe/run.py dev/probe/<Module>.lean [<Module>.olean]`; probes are not official receipts.

| Retained run | Exit | Extent |
|---|---:|---|
| [001-Imports](dev/probe/runs/001-Imports/log.txt) | 0 | import availability |
| [002-IdealHandleModel](dev/probe/runs/002-IdealHandleModel/log.txt) | 0 | successful scratch elaboration; see exact retained snapshot |
| [003-IdealHandleSanity](dev/probe/runs/003-IdealHandleSanity/log.txt) | 1 | initial failed polar sanity proof |
| [004-IdealHandleSanity](dev/probe/runs/004-IdealHandleSanity/log.txt) | 0 | successful scratch elaboration; see exact retained snapshot |
| [005-IdealHandleModel](dev/probe/runs/005-IdealHandleModel/log.txt) | 0 | successful scratch elaboration; see exact retained snapshot |
| [006-IdealHandleSanity](dev/probe/runs/006-IdealHandleSanity/log.txt) | 0 | successful scratch elaboration; see exact retained snapshot |
| [007-IdealHandleRelationSanity](dev/probe/runs/007-IdealHandleRelationSanity/log.txt) | 0 | successful scratch elaboration; see exact retained snapshot |
| [008-IdealHandleRelationSanity](dev/probe/runs/008-IdealHandleRelationSanity/log.txt) | 0 | successful scratch elaboration; see exact retained snapshot |

## Failure, diagnosis and repairs

Only failed Lean compile: probe003 IdealHandleSanity, exit1. It had an equality rewrite in the wrong direction, two missing nonzero-denominator facts for complex normalization, and use of isOpen_ne as if it accepted continuity arguments. Repairs: reverse the norm equality, give explicit complex nonzero facts to field_simp, and use preimage of the open nonzero set. Probe004 then passed. No mathematical obstruction was encountered and no killed job was rerun.

| Module | Failed official builds | Failed probes |
|---|---:|---:|
| Imports | 0 | 0 |
| IdealHandleModel | 0 | 0 |
| IdealHandleDecomposition | 0 | 0 |
| IdealHandleTargets | 0 | 0 |
| IdealHandleSanity | 0 | 1 |
| IdealHandleRelationSanity | 0 | 0 |
| AuditIdealHandleModel | 0 | 0 |

The Sanity success has an unused-simp warning and a ring tactic suggestion in its retained log; these are not unsolved goals or placeholder proofs. Audit001 had a deprecated Level.zero spelling; Audit002 uses the current spelling and is clean.

Noncompile diagnostics: a guessed read-only IdealDiskSep path did not exist and was corrected to ideal_disk_sep/source; one poll used a mistyped process id and was corrected. An rg search for this task in the integration registry returned no match. None is a Lean strike or a changed external file.

## Statement refinements before freezing

Model001 used the entire base collar >3 as the fixed region. Model002 separates the untouched collarRegion (>3) from the protected collar (≥7/2), to avoid forcing a collapse on the boundary of an injective approximant. Targets001 was replaced by Targets002 to state manifold restriction with an explicit manifold predicate and handle-specific collar gluing; Targets003 adds the closed-singleton-fibre hypotheses for the relative restriction tool. RelationSanity002 adds explicit chart nonemptiness. All of these were successful builds, not failures, and no final source differs from its latest receipt.

## Remaining mathematics

All recognition/reduction/tool targets remain unproved; SPEC.md and PROOF_DAG.md name their exact hypotheses, suppliers and size risks. Phase1 c1/c2 and full Step3 remain explicit premises. The actual branch-dependent heightwise comparison, beta side, common actual quotient, relative framing/collar normalization and consumer recognition are not delivered here. The supplied standard-handle Candidate target is already open in its normal disk; no replacement by a closed normal disk is made.

Only this new scope was written. No Git state change, dependency rebuild, environment edit, install, subagent, external communication or read of lead_review_whole_model occurred. This run stops at the requested statement-review boundary.
