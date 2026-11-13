from pathlib import Path
import json,re,datetime
R=Path(__file__).resolve().parent.parent
v=json.loads((R/'VERIFICATION.json').read_text());assert v['status']=='PASS'
owned=(R/'build/JointAuditOwned-001.log').read_text()
stats=next(line for line in owned.splitlines() if line.startswith('ALL '))
text='''# Original cap finger joint data — follow-up 1

Status: PARTIAL. All planned source/evidence deliverables below are complete, but original joint existence and iteration remain conditional. R1 is not closed on arbitrary original T/hT/w; R2 at the literal corrected disk d is not proved. **R3 is supplied on the SAME produced D**, conditional on its original pair-preparation inputs. The original `poincare_4d_topological` is **INCOMPLETE**.

Each round removes one **mixed lens–cap pair** and **adds cap double points**. No embedded cap, final simultaneous signed-chart ledger, or full original theorem is claimed.

## Frozen original statements

`OriginalJointDataTarget.lean` freezes `originalJointDataTarget`: for every original T/hT/w there exist F/g carrying the full OriginalImmersionWitness, and ONE S/s₀/E/i/j/D/C on that g, with `initialMarkPacket`, the unchanged five-field `initialMixedPacket` at `d = lowerTwistActualDisk D.β C.Ψ C.δ C.m`, and `initialExitPacket D`. No R2/R3 clause is weakened or replaced.

The same file freezes `originalCapFingerIterationTarget`: existence of that SAME joint tuple and the entire trajectory consumed from the accepted assembly, at n = the finite historical mixed-set cardinal, with all intermediate reads, full per-round step reads/count decrements, terminal empty mixed set and terminal Removed=M₀.

`TARGET_FREEZE.sha256` binds all frozen statement files, including the preserved header-only failed helper attempt described below. Every frozen file stays byte-identical. The actual thickened bridge target is in `ThickenedPairTarget.lean`, not that earlier header-only file.

## What was proved

All new declarations are in `Poincare4D.ActualOriginalCapFingerJointData`.

| Theorem / definition | Supplied result and scope |
|---|---|
| `protectedMidpointTarget_holds` | Enhances the existing protected-room D construction: under its exact smoothness/rank/interior/finite-data/matched-circle/sign premises it produces ONE D together with D.Δ(1/2)∈ball 0 R. The proof is attributed to c30465dff423ffed34bea8743dcce8410e316bc7, retains its ONE nativeWhitneyProtectedAnchoredPairDiskTarget_holds call and SAME Δ, and exports its previously discarded hΔinside at 1/2. This does not prove R3 for an arbitrary independently given D. |
| `selectedCorrectionTarget_holds` | Applies the existing corrected-data supplier to that SAME D, returning D/C and its retained midpoint proof together. `selectedCorrection` selects once from this proved result. |
| `thickenedPreparationTarget_holds` | For an existing residual label k in a retained repaired/thickened sphere read, and the old selectedResidualWhiskerClause, builds every PairPreparation field on the SAME repaired S′/E′ and unchanged g. The realizing L and paired-label equality are extracted from the whisker clause; coefficients are transported using the retained equality. It assumes k, not Nonempty J implicitly, and does not construct an original k. |
| `originalJointDataTarget_holds` | With exactly the two frozen residual hypotheses below, supplies the full frozen original joint existence target. No second F/g, S, D or C is chosen after its R2 read is fixed. |
| `originalCapFingerIteration_unconditional` | Requested theorem name, with exactly the SAME TWO EXPLICIT residual hypotheses. Combines the conditional joint supplier with ONE initialStateAssemblyTarget_holds call. Its conclusion is the complete original trajectory target; despite its requested name it is **conditional**, not an unconditional application. |
| `twoPlaneTranslationObstruction_holds` | Every translation of the plane {(0,z)}⊂ℂ² meets {(w,0)}. This is a precise counterexample to an unrestricted 2+2 avoiding-translation analogue of GP-a. It is not a counterexample to R2's transversality requirements or to the original joint target. |

The enhanced midpoint statement has already been retained in a stronger upstream joint-framed family as well: `jointFramedPairOutput` exports the full ∀t∈[0,1] Δ-in-ball read on its SAME D/C. This run does not claim R3 was absent everywhere in the library. Its new local supplier recovers it directly from the protected-room producer identified in the task.

## Exact remaining hypotheses and obstructions

1. **R1:** `originalPairPreparationTarget`. For each original T/hT/w, this asserts Nonempty (OriginalPairInputs T hT w): SAME F/g/full witness and PairPreparation on that g, including S/s₀/E/i/j, orientation, smoothness/rank/interior/finite data, original mark, matched/thickened circle and opposite coefficients. It assumes no D, C, R2, exit or future finger. It is a sufficient residual, not a claim of a minimal missing hypothesis.
2. **R2:** `originalSelectedMixedPacket hPrep`. This is literally the frozen `initialMixedPacket` at the ONE selected original tuple and its ONE selected D/C. It depends on hPrep so witnesses cannot be independently replaced. It remains unproved.

The original immersion and expanded/repaired/thickened/joint-framed family producers were searched in both requested lanes. `SUPPLIERS.md` lists names, modules, commits, hypotheses and same-witness status; `dev/supplier_pins.json` binds thirteen inspected source files and their actual commits. The full chain does more than the initial ledger: it supplies signed thickened pairs and joint D/C **for every existing k**. Its Option(Sum J J) ledger and ∀k conclusions do not themselves assert Nonempty J. No exact original theorem supplying a residual k for every T/hT/w was identified. The reserved unit label alone is not a signed pair. No countermodel for the original data is asserted, and the entire deeply nested original family was not extracted into an unconditional OriginalPairInputs constructor here.

For R2, `jointFramedPairOutput` already supplies all five required mixed/sphere-position fields on a **different relative replacement β**, with EqOn β d outside closure O. It does not assert β=d globally or supply those fields at the exact d in the frozen target. The missing same-map statement is `initialMixedPacket X g (lowerTwistActualDisk D.β C.Ψ C.δ C.m) R S` on the selected D/C. Substituting its β would change the frozen statement. The original accepted general iteration allows prepared lenses, but changing this canonical-d target or its accepted assembly is outside this run.

GP-a takes a moving map a:ℝ→V and two-dimensional obstacles b:ℝ×ℝ→V; its bad-difference bound is ≤3<4. The corrected lens has real dimension 2, so this cannot be used as the same 1+2 estimate. GP-b keeps this arc domain while adding support and localization; it does not output R2's 2D/2D derivative and whole-source fibre clauses. These are concrete interface obstructions, not evidence that R2 is false.

## Throwing audits and evidence binder

`JointAuditOwned` covers every declaration, including generated declarations, in all twelve owned mathematical modules (one preserved header-only module has no declarations) and their transitive closure. The result is:

```
'''+stats+'''
```

Only propext, Classical.choice and Quot.sound are accepted. Owned unsafe/partial/replaced implementations or new axioms throw. Each of the three audits independently walks every delivered root through declaration types, proof/definition bodies, recursor rule right-hand sides and inductive/constructor links. Every missing constant throws. The walks each cover 108 roots and 100,597 constants. Six inherited Lean core name/implementation pairs are matched exactly, including the newly reached Lean.Name.num runtime mapping. No owned implementation override is introduced.

`JointAuditContracts` throws on changed exact types of four closed contracts or the two conditional contracts. The latter must each have exactly `originalPairPreparationTarget` followed by `originalSelectedMixedPacket hPrep`, and then the frozen raw conclusion. It checks the three consumed supplier origins, seven actual single-call dependencies while following generated auxiliaries, and unchanged literal R1/R2/R3 occurrences in both raw targets. It also checks R2 refers once to the SAME selected correction. `JointDataAudit` checks the audit modules contain no skipped owned declaration.

The official aggregate success line is:

```
JOINT_DATA_AUDIT_PASS: safe/std3; exact conditional contracts; SAME selected data; R3 supplied; R1/R2 remain. Original theorem INCOMPLETE.
```

`verification_binder.py` checks every official source/snapshot/log/object hash and module order, prior identical passing probes, caps/strike counts, all frozen hashes, thirteen source-to-commit pins, and the first-resolved objects/receipts of the consumed suppliers. `VERIFICATION.json` records PASS. This is author verification, not an independent review or dependency rebuild.

## Official receipts

All official builds use `python3 environment/build.py <Module>` only. The new environment was copied as instructed, with the new objects first and the previous scope objects next; the order of all other entries was preserved. The InitialStateAssembly import probe was the first Lean run and passed in 58 s. Environment files were not changed after setup. Caps remained 240 s / 8 GiB / 8M heartbeats. Every official build was preceded by an identical successful probe.

| Official receipt | Exit | Seconds | Peak GiB | Failed official attempts |
|---|---:|---:|---:|---:|
'''
for m in v['official']:
 p=R/m['receipt'];j=json.loads(p.read_text())
 dt=(datetime.datetime.fromisoformat(j['finished_at'])-datetime.datetime.fromisoformat(j['started_at'])).total_seconds()
 text+=f"| `{m['receipt']}` | {j['exit_code']} | {dt:.1f} | {j['peak_rss_kb']/1048576:.2f} | {m['failed_official']} |\n"
text+='''
## Failed attempts and retained evidence

Five probes failed and were corrected before official compilation.

| Run | Failure and correction |
|---|---|
| 008-ThickenedPreparationCore | A generator sliced to a namespace end before its intended declaration. The resulting header-only target compiled with exit 0 but supplied no declaration, so the Core probe reported an unknown target. The frozen header and receipt are preserved. NEW ThickenedPairTarget supplies the declaration and the Core now imports it. |
| 014-GPDimensionObstruction | A redundant Mathlib.Data.Set.Lattice import referred to an unavailable object. The import was removed and the existing Complex.Basic import sufficed. |
| 016-JointAuditOwned | The extended structural closure reached Lean.Name.num's inherited runtime implementation. Its Lean 4.35 compiler mapping was confirmed and included in the six exact inherited name/implementation pairs. |
| 017-JointAuditOwned | Numeric private-name quotation syntax failed. Lean.mkPrivateNameCore now constructs the exact inherited private name. |
| 019-JointAuditContracts | The inserted closure walk and the consumption loop both declared a mutable seen variable. The closure locals were renamed. Run 020 passed before official compilation. |

All snapshots and logs are retained. The header-only module is explicitly checked to have zero owned declarations and contributes no proved component. All frozen bytes are preserved. Cosmetic unused-k and letI style warnings remain in their logs. Every module has zero failed official builds. There were no watchdog kills, strike-threshold hits or raised caps.

The initial shell launch requested a working directory before its creation and failed before creating a process or writing a file. Scope setup then ran from the existing repository directory. This was not a Lean compile. The usage-limit interruptions occurred between pending stages and their completed probe logs were reused on continuation.

## Handoff

Run `python3 verification_binder.py` to recheck evidence without compiling dependencies. `HANDOFF.md` gives current status and review points. `FILES.sha256` binds all files, including the handoff and failed evidence, except the manifest itself. Development generators are archived drafts; final source modules and receipt snapshots are authoritative. All writes stayed in this new scope; there was no Git mutation, network, install, sub-agent, environment repair elsewhere or start of another task.
'''
(R/'REPORT.md').write_text(text)
(R/'dev/task_status.txt').write_text('PARTIAL\n')
(R/'dev/status.txt').write_text('All four requested deliverable groups completed; result remains PARTIAL mathematically. R3 supplied on SAME produced D (and retained through SAME-D C correction), conditional on original pair-preparation inputs. R1 whole original joint preparation and R2 at exact corrected d remain UNPROVED explicit frozen hypotheses: originalPairPreparationTarget, originalSelectedMixedPacket hPrep. Full originalJointDataTarget and requested originalCapFingerIteration_unconditional proved only under those TWO hypotheses. Given-k thickened preparation bridge proved. All 15 official builds exit 0 (one is the preserved header-only failed helper draft), zero official failures; five corrected probe failures (helper target generation, redundant nonexistent import, inherited runtime mapping, private-name quotation, audit local shadowing), no kills or strike hits. All THREE audits explicitly walk all delivered roots and throw on unknown constants. All closure walks PASS with 108 roots/100597 constants. Throwing audits and VERIFICATION.json PASS. Frozen raw target unchanged. Original theorem INCOMPLETE; lead review pending; no next task started.')
print('REPORT and PARTIAL handoff notes prepared.')
