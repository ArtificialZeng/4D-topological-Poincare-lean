from pathlib import Path
import datetime,json,re
R=Path(__file__).resolve().parent.parent
v=json.loads((R/'VERIFICATION.json').read_text())
assert v['status']=='PASS'
text='''# LEAD-CX-CAPINIT — conditional initial-state suppliers

Status: DONE (author compiled and audited; lead review pending). This packet supplies the provable canonical initialization components and a conditional original trajectory with three named residual packet hypotheses. It does **not** supply an unconditional original initial state. `poincare_4d_topological` remains **INCOMPLETE**.

Every round removes one **mixed lens–cap pair** and **adds cap double points**. The terminal conclusion concerns interior lens–cap mixed pairs. It supplies no embedded cap, no clearing of the lens frontier, and no simultaneous terminal signed-chart ledger.

## Proved statements

All new mathematical declarations are in `Poincare4D.ActualOriginalCapFingerInitialState`.

| Supplier | Exact content |
|---|---|
| `initialEmptyTarget_holds` | Given the retained full cap witness and the three baseline lens regularity clauses, `emptyInitialState g d` satisfies the entire frozen `capFingerStateRead`. It fixes β=d, f=g, O=∅, and all four cumulative sets empty. The four support fields and every algebraic ledger/germ/value field are supplied. |
| `initialLensTarget_holds` | For the SAME fixed D/C, the corrected disk d is smooth, has injective differential and interior values on complexLens, has frontier-to-whole-lens singleton fibres, and has finite selfPairs. ONE call of `nativeWhitneyTwistSelfPairsTarget_holds` is made at C's exact parameters. |
| `initialExitTarget_holds` | The SAME D's midpoint lies in the required jet interval. If D.Δ(1/2) belongs to the open cap ball, it has a singleton fibre over the whole closed cap ball. The upper chart puts its value in the target protected from cap double images; a distinct closed-ball preimage would contradict that protection. Source-ball membership itself is not derived. |
| `initialStateAssemblyTarget_holds` | At the SAME original T/hT/w/F/g/S/s₀/E/i/j/D/C, with the full original cap witness, R1–R3 imply the complete accepted iteration conclusion from the canonical empty state, with n equal to the cardinal of its finite historical mixed-pair set. Every intermediate state has the complete input read, every round has the full step read and count decrement, the terminal mixed set is empty, and terminal Removed is exactly M₀. |

`PACKETS.md` supplies the precise statements, original substitutions, field accounting, DAG and supplier commits. `TARGET_FREEZE.sha256` binds five statement files, each frozen after a successful official build and before its supplier. None was subsequently changed. All three provable packets are size S.

## Exact residual and original-data boundary

The assembly has exactly these three named Prop hypotheses, defined in the frozen `InitialResidualTarget.lean`:

1. `initialMarkPacket S s₀ g z₀`: continuity and the original mark on the fixed sphere.
2. `initialMixedPacket X g d R S`: finiteness of the complete historical mixed set; open-ball mixed cap sources and whole-cap/whole-lens singleton fibres; transported tangent complementarity at every mixed hit; finiteness of the complete interior sphere-foot set; and mixed/sphere triple exclusion.
3. `initialExitPacket D`: D.Δ(1/2) lies in the open cap source ball.

The original joint data ι/S/s₀/E/i/j/D/C remain **fixed explicit parameters**, just as in the accepted iteration. Their compatible existence is **not supplied**. R1 is their sphere/mark read, not an existential constructor for the joint tuple. `PACKETS.md` writes the precise missing existential producer; R2/R3 must hold on its SAME outputs. A different existential sphere, a unit-source generic cap, or a different correction does not identify these witnesses. No witness is re-chosen by any supplier or by the assembly.

Thus the four empty-support clauses are supplied at the canonical choice, and the qualified exit-fibre clause is derived from the retained chart and the still-explicit source-ball premise. The existing conditional regularity, boundary and self-pair suppliers are now composed as actual compiled theorems. The five historical mixed/sphere fields, original joint sphere/mark/data binding, and exit source membership remain design work. If d needs a relative perturbation to satisfy R2, its construction and the corresponding support theorem are outside this completed packet.

## Throwing audits

`InitialAuditOwned` checks every declaration of all nine owned mathematical modules, including generated declarations, and their transitive dependency closure. The official result is 28 owned declarations, 15 generated, 94,896 closure constants, with only `propext`, `Classical.choice`, `Quot.sound`. Owned declarations have no unsafe/partial/replaced implementation or new axiom. Five inherited Lean core runtime implementations are checked against the explicit inherited allowlist; no implementation override is introduced here.

`InitialAuditContracts` checks four owned suppliers and three consumed suppliers against their exact frozen raw types, verifies nine declaration origins, follows generated auxiliary declarations, and counts actual supplier-constant occurrences. Each of the six required consumption edges has exactly one occurrence, including assembly → `originalAccumulatedCapFingerIterationTarget_holds`. It also checks that the assembly's named residual binders are precisely R1, R2, R3, each once.

`InitialStateAudit` throws if either meta audit contains an uncovered declaration. Its official success line is:

```
INITIAL_STATE_AUDIT_PASS: exact frozen contracts, owned safety/std3, supplier origins, six single calls, three named residual hypotheses. Original theorem INCOMPLETE.
```

`verification_binder.py` additionally throws on changed frozen sources, receipt/snapshot/log/object hashes, module order, missing prior identical passing probes, exceeded strike counts/caps, changed supplier source/commit binding, or changed first-resolved supplier objects. `VERIFICATION.json` records its PASS. This is author verification, not an independent new review or a rebuild of dependencies.

## Official receipts

Every module was probed before its official build. All official invocations used `python3 environment/build.py <Module>` with the prepared environment unchanged, official Lean 4.35.0, 240 s / 8 GiB / 8M heartbeats. Modules were compiled sequentially. No dependency was rebuilt.

| Receipt | Exit | Seconds | Peak GiB | Failed official builds for module |
|---|---:|---:|---:|---:|
'''
for item in v['official']:
 p=R/item['receipt'];j=json.loads(p.read_text())
 dt=(datetime.datetime.fromisoformat(j['finished_at'])-datetime.datetime.fromisoformat(j['started_at'])).total_seconds()
 text+=f"| `{item['receipt']}` | {j['exit_code']} | {dt:.1f} | {j['peak_rss_kb']/1048576:.2f} | {item['failed_official']} |\n"
text+='''
The assembly's official log contains two cosmetic letI style warnings. There are no failed official builds, watchdog kills, or strike-threshold hits in this run.

## Every failed probe

All snapshots and logs are retained under `dev/probe/runs/`. No failed probe was used as evidence. Each was changed before rechecking; no cap was raised.

| Attempt | Reason | Resolution |
|---|---|---|
| `003-InitialEmptyCore` | `Set.empty_subset` needs its set argument. | Supplied `_`; identical final source passed run 004 before official build. |
| `006-InitialLensCore` | Reversed `Homeomorph.preimage_frontier` rewrite direction. | Corrected direction; then handled the separate coercion mismatch below. |
| `007-InitialLensCore` | Rewrite could not match the linear-equivalence function with its homeomorphism coercion. | Explicitly changed the target to the homeomorphism preimage; final source passed run 008. |
| `010-InitialExitCore` | Rewrite could not match `(g ∘ D.Δ)(1/2)` to the normalized goal. | Tried direct equality transport, then supplied the typed equality below. |
| `011-InitialExitCore` | Direct transport notation could not infer the normalized membership motive. | Introduced the explicitly typed chart-value equality; final source passed run 012. |

Failed probe counts: InitialEmptyCore 1; InitialLensCore 2; InitialExitCore 2; every other module 0. All audit and assembly probes passed on their first attempt. The lead's pre-existing import run 001 was retained. Total new failed probes: 5; failed official builds: 0.

## Rechecking and handoff

Run `python3 verification_binder.py` to check the source-bound evidence without recompiling dependencies. Exact official commands are in the receipts. `dev/` also retains the development generators and every probe version; the frozen `source/` files and official receipt snapshots are the final sources.

`HANDOFF.md` records the state and three requested review points. `FILES.sha256` lists every scope file, including the handoff and all source/evidence objects, except the hash manifest itself. Writes were confined to this scope. No Git state mutation, network, environment repair, install, new model or sub-agent was used. No next packet was started.
'''
(R/'REPORT.md').write_text(text)
(R/'dev/task_status.txt').write_text('DONE\n')
(R/'dev/status.txt').write_text('All four requested items DONE, conditional scope only. Twelve official modules all exit 0, all with prior identical passing probes. All five statement files remain byte-identical to TARGET_FREEZE.sha256. Throwing audits PASS: owned 28/generated 15/closure 94896/std3; seven exact contracts, nine origins, six actual single calls, exactly three residual hypotheses. VERIFICATION.json PASS binds source/object/receipt/supplier commits. Failed official builds: 0 for every module. Failed probes: InitialEmptyCore 1, InitialLensCore 2, InitialExitCore 2; others 0, no watchdog kills. R1–R3 and compatible original joint tuple existence remain unsupplied; no unconditional original initialization, embedded cap, terminal signed-chart ledger, or original theorem completion is claimed. Lead review is pending; no next packet started.')
print('REPORT and final task status written; update HANDOFF/FILES next.')
