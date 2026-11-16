from pathlib import Path
from collections import Counter
import runpy,json,hashlib
OUT=Path(__file__).resolve().parent
v=runpy.run_path(str(OUT/'build_register.py'))
items=v['items'];ROOT=v['ROOT'];SC=v['SC'];reads=v['reads'];CP=v['CP'];aliases=v['aliases']
P,C,F,D,N,U=[v[x] for x in ['P','C','F','D','N','U']]
byid={x['id']:x for x in items}
def evmd(e):
 if 'gate' in e:return 'gate `'+e['gate']+'`'
 p=e['path'];n=e['line'];return f'[{p}:{n}]({ROOT/p}:{n})'
def cell(s):return str(s).replace('|','\\|').replace('\n',' ')
labels=['Outer reduction, depuncture, one-point compactification','Proper homotopy, five-dimensional W, initial end control','Compatible puncture smoothing','Morse, level bands, countable attaching','Finite Casson stages, marked attaching pairs','Original disks, caps, finite general position','Normal tubes, orientation, Whitney framing preparation','Freedman 4.3–5.1 reembedding','Theorem 9.1 shrinking tools','Infinite Casson standardness, controlled shrinking, α–β','Whitney disks, moves, DET','Actual finite geometric 2/3 cancellation','Proper infinite cancellation and same-W product','Original theorem and unified delivery','§10 H1 improved ends / H2 blueprint','§10 H3 middle towers through H7 compact block charts']
intro='''# LEAD-CX-REGISTER — evidence-backed obligation inventory

Audit date: 2026-11-16. Claude leads; Codex reads and tabulates only. No proofs, designs, builds, network, Git mutations, or sub-agents.
Paths resolve below `/Users/zeng/Lean4D-worktrees`. Gates resolve below `claude/research/git_claude/lead_accept`.

The checkpoint §4 is the fixed ledger. It groups rows15–16: putting H1/H2 in row15 and H3–H7 in row16 is an editorial display split, not a new allocation. Theorem5.1 subrows are R08.1–R08.8, with R08.GP shared row4 infrastructure. Generic H6 cancellation is R12.CANCEL, referenced without recounting it in H6.

PROVED is closure of the exact frozen/model/domain contract, not automatically its actual Poincare application. CONDITIONAL lists outstanding supplier/input IDs; ordinary domain assumptions remain in the cited Lean type. FROZEN-OPEN has a named target/record/field but no actual producer. DESIGN-OPEN can already have a Lean port while faithful geometry or a producer remains unsettled. NOT STATED is reserved for explicitly source-recorded missing formal statements/objects. UNKNOWN is insufficient evidence; notes say where searched. `NOT STATED IN LEAN` with UNKNOWN means not located, not certified absent.

Sizes are copied, never re-estimated. Numeric/mixed budgets are preserved verbatim and not converted into categories. Source documents use different size thresholds. Counts enumerate canonical entries, including parents/adapters, and exclude aliases: they are not independent-work totals or progress percentages.

Completeness boundary: the specified maps/scopes have been inventoried, but the sources do not establish a complete formally stated original theorem DAG. Rows2/5/6/7 and informal H2 leaf declarations retain UNKNOWN. Any N/M progress report must disclose these denominator/binding gaps. Every dependency below is source-grounded bookkeeping, not a new implication proved by this audit; CRITICAL_PATH marks unproved edges.

'''
md=[intro]
for r,label in enumerate(labels,1):
 md += [f'## Ledger row {r} — {label}','', '| id | Lean name of statement | scope path | state | evidence | depends on (ids) | size from source |','|---|---|---|---|---|---|---|']
 for x in items:
  if x['ledger_row']!=r:continue
  state=x['state']+(' ('+', '.join(x['depends_on'])+')' if x['state']==C else '')
  sz=x['size']+('; source: '+x['source_size_verbatim'] if x['source_size_verbatim']!=x['size'] else '')
  md.append('| '+' | '.join(cell(a) for a in [x['id'],'`'+x['lean_name']+'`','`'+x['scope_path']+'`',state,'; '.join(evmd(e) for e in x['evidence']),', '.join(x['depends_on']) or '—',sz])+' |')
 md.append('')
 for x in items:
  if x['ledger_row']==r and x['notes']:md.append('- **'+x['id']+'**'+(' (aliases '+', '.join(x.get('aliases',[]))+')' if x.get('aliases') else '')+': '+x['notes'])
 md.append('')
(OUT/'OBLIGATIONS.md').write_text('\n'.join(md)+'\n')
counts={str(r):{s:sum(x['ledger_row']==r and x['state']==s for x in items) for s in [P,C,F,D,N,U]} for r in range(1,17)}
# Mark *all* non-adapter edges unproved, even if their informal dependence is well motivated.
proved={x['id'] for x in items if x['state']==C}
known_adapters={'R13.PRODUCT':'R13.CONSUMER','R16.H7':'R16.H7.BRIDGE','R16.H3':'R16.H3.ASSEMBLY'}
def edge_proved(parent):return parent in proved or parent in known_adapters
edges=[dict(source=x['id'],requires=d,implication_state='PROVED conditional adapter' if edge_proved(x['id']) else 'UNPROVED / UNKNOWN exact implication; documented dependency only',evidence=(byid[known_adapters[x['id']]]['evidence'] if x['id'] in known_adapters else x['evidence'])) for x in items for d in x['depends_on']]
meta=dict(schema='lead-obligation-register/v1',audit_date='2026-11-16',leader='Claude',auditor='Codex',base_path=str(ROOT),ledger_source=CP+':88',count_unit='canonical entry, parents/adapters included, aliases excluded; not independent work or weighted progress',completeness='specified source inventory; original row denominators and exact consumer bindings still have explicit UNKNOWN gaps',snapshot='Live files read sequentially, not an atomic repository snapshot. Evidence quotes/hashes preserve inspected content. No Lean checking rerun.',display_split_15_16='editorial; authoritative ledger groups these rows',aliases=aliases,counts=counts,true_design_gaps=sum(x['state']==N for x in items),total_entries=len(items))
(OUT/'obligations.json').write_text(json.dumps(dict(metadata=meta,obligations=items,edges=edges),indent=2,ensure_ascii=False)+'\n')
tr=['# Critical path and unresolved implications','', 'Each indentation means the parent needs the child. Every edge is marked: `[PROVED EDGE]` is an existing conditional adapter, with all displayed inputs still required; `[UNPROVED / UNKNOWN EDGE]` is a source-recorded dependency/producer gap whose exact implication is not certified here; it does not assert no auxiliary lemma exists elsewhere. Explicit source-open and unverified bindings are not promoted to proved implications. A repeated ID refers to its earlier expansion.','', '## Older literal terminal, including its unresolved stronger-input binding','', '```text']
seen=set()
def tree(id,depth=0,parent=None,stack=()):
 x=byid[id];repeat=id in seen
 tag='' if parent is None else '[PROVED EDGE] ' if edge_proved(parent) else '[UNPROVED / UNKNOWN EDGE] '
 tr.append('  '*depth+tag+id+' — '+x['lean_name']+' ['+x['state']+']'+(' (see earlier)' if repeat else ''))
 if repeat:return
 seen.add(id)
 for d in x['depends_on']:
  assert d not in stack,(id,d)
  tree(d,depth+1,id,stack+(id,))
tree('R01.END')
tr+=['```','', 'R13.BARE_BINDING is UNKNOWN. The sufficient own-U terminal reaches the same original conclusion without supplying the older all-U product hypothesis. The unproved binding above is not a claimed implication or an obligation needed on the sufficient own-U route.','', 'Known adapter IDs: R13.PRODUCT uses R13.CONSUMER; R16.H7 uses R16.H7.BRIDGE; R16.H3 uses R16.H3.ASSEMBLY. Their cited theorem evidence justifies the corresponding proved edges.', '', '## Proved sufficient own-realization terminal route','', '```text']
seen=set();tree('R14.TERMINAL');reached=set(seen)
tr+=['```','', '## Unbound ledger boundaries, other adapters and parked branch','', 'These entries do not acquire a verified terminal-consumer binding merely by appearing in the ledger. The parked cap-finger branch has no asserted active consumer.','']
for x in items:
 if x['id'] not in reached and x['state']!=P:tr.append('- '+x['id']+' — '+x['lean_name']+' ['+x['state']+']; '+'; '.join(evmd(e) for e in x['evidence'][:2]))
tr+=['','## True design gaps: NOT STATED IN LEAN','']
for x in items:
 if x['state']==N:tr.append('- '+x['id']+': '+x['notes']+' '+'; '.join(evmd(e) for e in x['evidence']))
(OUT/'CRITICAL_PATH.md').write_text('\n'.join(tr)+'\n')
incons=[
 ('Live HNF closure','Checkpoint:59,108 retains coordinates OPEN. Coordinates HANDOFF:3–23 reports HNFCMain/HNFCFinal/HNFCAudit exit0; AcceptH1HandleChain now also accepts normal form/handle-neat. Weak I2–I5/frontier inputs remain.'),
 ('HNF omitted input','Checkpoint:58 lists sign/coordinates only; HNFAssembly:113–114 also requires hnf_domainTarget. HNFDomain:61 and coordinates HANDOFF:19–20 supply it. It is not an open residual.'),
 ('Board chronology','Checkpoint-era critical-path rows retain T1–T4/H3 R3/H45 next/running; later paragraphs/current round15 log and checkpoint:80–86 supersede them. Exact historical lines are relocated by the preserved section anchor.'),
 ('Round15 GPL supersession','GPL PROOF_DAG.initial:13–23 is superseded by AcceptGPLSupported and current DAG:3–31: all five coordinate targets are author-proved, disk official exit0 (HANDOFF:13). Native immersion/charts/cover/R34 transfer remain open at current DAG:48–57.'),
 ('H2 C2 split','Older H2 DAG:62 leaves algebra plus geometry open. AcceptH2C2Algebra proves both column/kernel targets; actual slide realization remains separate (C2 algebra HANDOFF:15–17).'),
 ('H2 B2 new denominator','B2 spike VERDICT:16–23 identifies eight missing producers; :45–48 explicitly supplies no statement freeze/reduction. NO-GO concerns current libraries, not a mathematical no-go; round15 funding/dispatch does not close these gaps.'),
 ('H6 stale DAG','H6 DAG:21,104–105 says cancellation open/zero-handle only; checkpoint:62 and AcceptH6CancellationFull close the generic target. Actual exchanged presentation/itinerary remain open.'),
 ('H456 stale owner label','H3 DAG:130,147–148 and migration OWNER_EDITS_456:3 retain pending/in-progress; migration HANDOFF:3–11 and AcceptH456Migration complete both API migrations/live gate conditionally, retaining source H456Gate:60–68 side premises.'),
 ('Row4 old boundary','CURRENT:115 says global assembly open; survey ROWS_STATE:55–62 says original source-colimit assembly proved. Improved relative 2/3 extension is separate H1/H2 work. No ledger percentage is changed.'),
 ('Fourteen-leaf accounting','Checkpoint:65 says row4 fourteen leaves. R4 DAG:63 is inherited row3 A9.1; row4 assembly has A9 plus thirteen B leaves; terminal reduction is separate. Displayed lines are not all independent leaves.'),
 ('SmoothStage stale entries','SmoothStage DAG:13–14,45–50 retains seam/A0/A1/A4 OPEN. AcceptSingleSeamRounding and AcceptStageBaseA1A4 close exact targets. A0 is reported proved but exact name is UNKNOWN here. A5 HANDOFF:21–26 still needs A2 plus three cases.'),
 ('Wrong parent compatibility','Checkpoint-era board records conditional ParentCompatibilityR3, later replaced by R4 over certified collars. It cannot serve as an unconditional SmoothStage producer.'),
 ('A2 invalid intermediates','Checkpoint-era board uniform intermediate is likely false/superseded. A2 HANDOFF:3–24 refutes a single continuous real-phase readout, not A2. Window inverses/lifts at :49–57 still leave global injection/embedding open. Round15 AcceptPCollA2ShellRefutation also refutes shell-coincidence premise, not the final smooth collar target.'),
 ('B10 stale residual','Beta DAG:62 and beta_general_localization HANDOFF:7 retain fine-localization/marked-cut work; capped-layers HANDOFF:7–9 discharges capped layers. Sphere/interior/metric inputs remain.'),
 ('Finite/full association','Joint HANDOFF:3–5,52–69 gives finite OrderedAssociation only. A DONE statement package does not instantiate full GeometricAssociation or the actual meeting tuple.'),
 ('Zero chain comparisons','H3 R4 review HANDOFF:61–63 permits compare2/3=0 while preserving the joint record. H3 DAG:141 still requires characteristic normalization/homology comparison; compare_d alone does not supply it.'),
 ('Ledger15/16 grouping','Checkpoint:101 groups 15–16; no authoritative per-row H1–H7 split. This display split is editorial.'),
 ('All-U versus own-U','Bare endpoint:15–34 is universal over eligible U; own-U terminal:37–41 uses a chosen realization. No implication producing the stronger all-U hypothesis from the sufficient own-U solver was found.'),
 ('Missing denominators','CURRENT/checkpoint give estimates, not complete residual lists for rows2/5/6/7. Several informal H2 leaves still lack identified exact standalone Lean statements; UNKNOWN remains. B2 now has eight explicit unstated suppliers and C2 has a proved algebra/open geometry split.')]
summary=['# LEAD-CX-REGISTER summary — 2026-11-16','', 'Original theorem INCOMPLETE. Counts cover canonical registered entries (parents/adapters included, aliases excluded), not independent effort or percentages. UNKNOWN denominator/binding gaps prevent a certified complete N/M progress claim.','', '| Row | PROVED | CONDITIONAL | FROZEN-OPEN | DESIGN-OPEN | NOT STATED | UNKNOWN |','|---|---:|---:|---:|---:|---:|---:|']
for r in range(1,17):summary.append('| '+str(r)+' | '+' | '.join(str(counts[str(r)][s]) for s in [P,C,F,D,N,U])+' |')
summary+=['',f"True design gaps explicitly NOT STATED: {meta['true_design_gaps']}. Named DESIGN-OPEN ports and UNKNOWN/not-located statements are excluded.",'', 'Ten largest source-sized open items (XL; tied, ordered by ID, no re-estimation; different sources use different thresholds):']
large=sorted([x for x in items if x['state']!=P and x['size']=='XL'],key=lambda x:x['id'])[:10]
for x in large:
 e=next(e for e in reversed(x['evidence']) if 'path' in e)
 summary.append('- '+x['id']+' — '+x['lean_name']+'; '+e['path']+':'+str(e['line']))
summary+=['','Document inconsistencies / scope mismatches (links and exact quotes in OBLIGATIONS/JSON):']+['- '+a+': '+b for a,b in incons]
summary+=['','Limits: no builds/manifests rerun; sequential live read, not an atomic snapshot. Source hashes/quotes bind this inspection. Rows15–16 split is editorial. The fixed ledger weights/percentages were not changed.']
assert len(summary)<=80,len(summary)
(OUT/'SUMMARY.md').write_text('\n'.join(summary)+'\n')
(OUT/'inconsistencies.json').write_text(json.dumps([dict(issue=a,evidence_and_resolution=b) for a,b in incons],indent=2)+'\n')
(OUT/'source_manifest.json').write_text(json.dumps(dict(inspected_source_hashes=reads,note='Audit-time content hashes, not build/receipt verification.'),indent=2)+'\n')
print(json.dumps(dict(entries=len(items),true_design_gaps=meta['true_design_gaps'],summary_lines=len(summary),counts=counts)))
