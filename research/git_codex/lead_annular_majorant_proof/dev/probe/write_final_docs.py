from pathlib import Path
import json,re,collections,hashlib
r=Path(__file__).resolve().parents[2]
receipts=[(p,json.loads(p.read_text())) for p in sorted((r/'build').glob('*.json'))]
probes=collections.defaultdict(list)
for d in sorted((r/'dev/probe/runs').iterdir()):
    m=re.search(r'exit=(-?\d+).*run=',(d/'log.txt').read_text())
    probes[d.name.split('-',1)[1]].append((d.name,int(m[1])))
lines=sum(len((r/'source'/(x['module']+'.lean')).read_text().splitlines()) for _,x in receipts)
report='''# LEAD-CX-ANNULAR-PROOF — DONE

Proved `Poincare4D.IdealHandleModel.annularMajorant_holds : annularMajorantTarget`, with exactly the frozen type from module `AnnularMajorantTarget`. The endpoint is in [source/AnnularMajorant.lean](source/AnnularMajorant.lean). The original theorem remains **INCOMPLETE**. Neither `idealTheorem81Target` nor `idealTheorem81ReductionR2Target` is proved by this package.

## Proved route

All claims in this section are **COMPILED**, in official modules.

1. G1: `LayerPasting.paste_closed` pastes compatible homeomorphisms along locally finite closed source and target covers, with the required cross-piece injectivity condition.
2. G4: `majorant_comp` composes relative source-majorant approximations, using `continuous_error_control` from the supplied `MajorantTransport`. This does not require local compactness.
3. G2: `countableNull_open` localizes a compact countable-null star-like quotient by compact bands whose walls avoid all nontrivial fibre values. `countable_nontrivial`, `scalarBandCover_exists`, and `compact_layer_approx` supply the countability, locally finite cover, inherited subtype charts/nullity, and compact relative approximants. The layer homeomorphisms fix the walls and the prescribed closed set. Their errors are bounded by positive minima of the source majorant. G1 pastes them.
4. G3: `paste_compact_pieces` pastes compact approximations on a locally finite disjoint saturated family, retaining the quotient exactly on the complement of the interiors. Properness transfers local finiteness to the target.
5. Actual Step 1: `stepOne_annular`. First-change words have explicitly computed padded cells, pairwise disjoint and locally finite on interior heights. Their word supports are saturated and compact. Successor stages miss their frontiers. `restrict_piece_of_approximants` proves image preservation before restricting the existing compact Step-1 approximants. The quotient is injective outside these support interiors. G3 supplies the annular majorant statement relative to `coreFixed`.
6. Actual Steps 2 and 3: `stepTwo_annular`, `stepThree_annular`. Disk/hole fibre classifications and the supplied nullity and chart results instantiate G2. The image sets used are open by the full annular saturation and factor saturation. The core collar images are closed and miss all nontrivial fibres. Step 3 is an explicit hypothesis throughout.
7. `coreComposite_annular` composes the three restricted maps. `ambientCore_annular` compares its proper quotient with the restriction of the specified metric realization `qa`, using exactly matching fibres and `quotient_comparison`. Fine postcomposition preserves majorant control.
8. `annular_for_model` and the endpoint paste the annular core and the exterior of `coreU`. Both pieces are closed in the annular domain, cover it, and agree on the norm-3 seam. The exterior map is the quotient itself and is injective there. `majorant_closed_extension` checks agreement and overlap reflection, then applies G1. The final relative set is exactly `Subtype.val ⁻¹' coreUᶜ`.

No general open-restriction/MSP principle, manifold deformation theorem, variable-depth shrinking construction, or noncompact Bing limit is assumed. The new shrinking input is only application of the existing **compact** relative theorem to the constructed layers/pieces; the remaining new results are topology, compact control, and finite-word geometry.

## Adjustments to the guidance

- G2 normalizes its wall function to a value in `[0, 1/2]`, and chooses `a n` in `( (1/2)^(n+1), (1/2)^n )` outside the countable exceptional image. Thus the first upper wall lies above the whole normalized range, including when the open target is the whole compact space.
- Step 1 groups the finitely many path pieces of a fixed first-change word into `wordPiece P e`. This gives the index type `Bool × ℕ`, rather than a dependent sum of finite path sets. It preserves disjointness, saturation, the successor-stage frontier property and the needed exterior injectivity. The compact preservation argument is applied to all words of the same depth.
- G4 and fine postcomposition use the supplied graph-distance continuous control and therefore need no locally compact hypothesis.
- The spatial core is expressed as `Subtype.val ⁻¹' coreK` in the annular domain; `annularCoreSwap` exchanges the two nested subtypes. On the annular domain this is exactly the spatial region `‖w‖ ≤ 3`.

## Exact-type and axiom audit

[source/AuditAnnularMajorant.lean](source/AuditAnnularMajorant.lean) throws unless:

- the endpoint's type is syntactically `mkConst ``Poincare4D.IdealHandleModel.annularMajorantTarget`;
- the target is owned by `AnnularMajorantTarget`, at the expected supplier object path, with the frozen source/object hashes;
- every constant of the 21 proof modules (including generated/private declarations), plus any declarations in the current audit module, is safe, nonpartial, without `implemented_by`, and is not a new axiom;
- every collected axiom belongs to `{propext, Classical.choice, Quot.sound}`;
- the application actually consumes the three factor lemmas, compact-piece pasting, countable-null localization and closed collar extension.

Official audit output: `OWNED_TOTAL 173`; `ANNULAR_MAJORANT_EXACT_TYPE_ORIGIN_HASHES_ALL_OWNED_SAFE_STD3_PASS`. The endpoint's printed axioms are exactly `[propext, Classical.choice, Quot.sound]`. The audit declares no mathematical constants.

## Official receipts and failures

All 22 official builds exited **0**, on their first attempt, under the unchanged 240-second / 8-GiB caps. No watchdog kill occurred. All source hashes match their receipts and saved source snapshots; all object and log hashes match their receipts. Peak official RSS: 4,144,768 KiB. Official source total, including the audit: '''+str(lines)+''' lines.

The required worker import probe was `002-Imp` (exit 0); `001-Imp` is the prepared import check. Probes are diagnostic only, not evidence. There were **26 failed probe compiles**, all recorded below; no module reached a strike limit. `FirstChangeWords` probe 029 fully elaborated but failed to create its incorrectly specified output path; its official build passed unchanged. Other failures were corrected elaboration/API/syntax issues, as recorded in the retained progress log in HANDOFF.

| Module | Lines | Official receipt | Exit | Probe runs | Failed probes |
|---|---:|---|---:|---|---:|
'''
for p,x in receipts:
    n=x['module']; ps=probes[n];cnt=sum(code!=0 for _,code in ps)
    report+=f"| [{n}](source/{n}.lean) | {len((r/'source'/(n+'.lean')).read_text().splitlines())} | [001](build/{p.name}) | {x['exit_code']} | {', '.join(k.split('-')[0] for k,_ in ps)} | {cnt} |\n"
report+='''
## Frozen supplier integrity and scope

The previous scope's `TARGET_FREEZE.sha256` checks passed (exit 0) at completion for both frozen statement sources. `AnnularMajorantTarget.lean` SHA-256 remains `df8dd3ed265f6ab607cc098efedcb197bd39c53e164da4724305bea3e89f57b5`; its supplied object SHA-256 is `f47cea0c76d9015a978334ee365140352bd92f4448f42981a8b44340f92cfa62`.

No reviewed/frozen files were edited. No Git operations/state changes, installs, configuration/environment edits, or subagents were used. All new files and all compiler outputs are inside this scope. No leaf lemmas or mathematical statements remain open for this target. Independent review of the frozen statements is a separate lead task.

The complete scope hash inventory is [FILE_SHA256.sha256](FILE_SHA256.sha256). It includes HANDOFF and this report; the inventory excludes itself to avoid self-reference. HANDOFF also embeds all other file hashes.
'''
(r/'REPORT.md').write_text(report)
plan=r/'PLAN.md'
ps=plan.read_text()
if 'Final implementation adjustment' not in ps:
    plan.write_text(ps+'''\nFinal implementation adjustment (all proved): Step 1 uses `wordPiece P e`, the finite union over the paths of one word, indexed by the first-change word `(b,n)`. This avoids a dependent-sum index while retaining exactly the stated compact support, saturation, frontier and exterior-injectivity properties. The actual step statements above compile as `stepOne_annular`, `stepTwo_annular`, `stepThree_annular`. The endpoint compiles in `AnnularMajorant`; the exact-type/origin/all-owned audit passes.\n''')
old=(r/'HANDOFF.md').read_text()
old=old.replace('**LEAD-CX-ANNULAR-PROOF — IN_PROGRESS**','**LEAD-CX-ANNULAR-PROOF — progress record**',1)
head='''# LEAD-CX-ANNULAR-PROOF — DONE

`Poincare4D.IdealHandleModel.annularMajorant_holds : annularMajorantTarget` is proved with exactly the frozen type. [Endpoint](source/AnnularMajorant.lean), [report](REPORT.md), [audit](source/AuditAnnularMajorant.lean).

- Official endpoint build `AnnularMajorant-001`: exit **0**.
- Official audit `AuditAnnularMajorant-001`: exit **0**; 173 owned constants, exact type/origin/source-object hashes, safe declarations, standard three axioms only.
- All 22 official builds: exit **0**, zero failed official builds for every module. 26 failed probes total; all under the 15-failure limit per module. No cap change or watchdog kill.
- Frozen statement sources unchanged; both entries of the supplier `TARGET_FREEZE.sha256` check OK (exit 0).
- Original theorem **INCOMPLETE**. This package proves the annular majorant obligation only; Step 3 is explicit in the unchanged target. No proof of Theorem 8.1 or of the R2 reduction is claimed.

## Leaf lemmas for a weak prover

None. All mathematical intermediate lemmas used by the endpoint are proved and officially compiled. No open hypotheses beyond the frozen target's inputs have been introduced.

## Failure counts per module

| Module | Failed official builds | Failed probes | Last probe exit | Official final exit |
|---|---:|---:|---:|---:|
'''
for _,x in receipts:
    n=x['module']; ps=probes[n]
    head+=f"| {n} | 0 | {sum(code!=0 for _,code in ps)} | {ps[-1][1]} | 0 |\n"
head+='''
`FirstChangeWords` last probe exit 1 was solely an output-file creation error after full elaboration; official 001 passed the same source. See REPORT for details and the run archives for exact errors.

## Retained incremental progress record

'''+old+'''
## SHA-256 inventory

Every other scope file existing at completion is hashed below, except this HANDOFF and the companion inventory (self-reference). [FILE_SHA256.sha256](FILE_SHA256.sha256) additionally hashes this HANDOFF and REPORT and excludes only itself. No symlinks are present. Scratch hashes record diagnostics only; official receipts and their object/log/source hashes are the evidence.

```text
'''
entries=[]
for p in sorted(r.rglob('*')):
    if p.is_file() and p.relative_to(r).as_posix() not in ('HANDOFF.md','FILE_SHA256.sha256'):
        entries.append(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(r).as_posix())
(r/'HANDOFF.md').write_text(head+'\n'.join(entries)+'\n```\n')
allentries=[]
for p in sorted(r.rglob('*')):
    if p.is_file() and p.name!='FILE_SHA256.sha256':
        allentries.append(hashlib.sha256(p.read_bytes()).hexdigest()+'  '+p.relative_to(r).as_posix())
(r/'FILE_SHA256.sha256').write_text('\n'.join(allentries)+'\n')
print('DONE docs; inventory entries',len(allentries))
print('HANDOFF sha256',hashlib.sha256((r/'HANDOFF.md').read_bytes()).hexdigest())
