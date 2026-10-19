from pathlib import Path
from datetime import datetime, timezone
import json,hashlib,re,os,stat
W=Path(__file__).resolve().parent;A=W.parent/'actual_point_germ_inverse';EV=W/'evidence'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
save=lambda p,x:Path(p).write_text(json.dumps(x,indent=2)+'\n')
v=read(EV/'verification.json');assert v['status']=='INDEPENDENT_NONAUTHOR_FRESH1_ALL_OWNED_PASS'
assert v['all_owned_count']==1 and v['source_lines']==81 and v['all_hashes_fixed']
assert sha(A/'FINAL_FREEZE.json')=='d1c3099dff60eeab4b63f9cbb634371a56299f703c4ec5a0aef6019130d5263b'
author=read(A/'FINAL_FREEZE.json');checked={}
for rel,row in author['files'].items():
 p=A/rel;assert sha(p)==row['sha256'];checked[str(p)]=sha(p)
assert len(checked)==34
before=read(EV/'hashes-before.json');after=read(EV/'hashes-after.json');assert before==after
for p,h in before.items():assert sha(p)==h,('late control changed',p)
actual=read(EV/'actual-loader.json');pairs=read(EV/'inherited-source-object-pairs.json');extra=read(EV/'extra-accepted860-source-object-pairs.json')
assert list(extra)==['Mathlib.Topology.EMetricSpace.Paracompact']
assert len(actual)==6933 and len(pairs)==6932
assert sha(A/'ActualPointGermInverse.lean')=='b8af34cbf9fa753cabb39bfc939efc3773f4d319b1edade0446c4459c818b44c'
obj=EV/'objects/ActualPointGermInverse.olean';assert actual['ActualPointGermInverse']==str(obj)
assert sha(obj)==v['new_fresh_object_hashes']['ActualPointGermInverse']
save(EV/'fresh-source-object-pairs.json',{'ActualPointGermInverse':{'source':str(A/'ActualPointGermInverse.lean'),'source_sha256':sha(A/'ActualPointGermInverse.lean'),'selected_object':str(obj),'physical_object':str(obj.resolve(strict=True)),'sha256_before':sha(obj),'review_role':'CURRENT_NONAUTHOR_FRESH_TARGET','root_acceptance_claimed':False}})
principals=['ActualRegularDifferential','LocalFormalRegularRealization','LashofHandleContract','Mathlib.Topology.EMetricSpace.Paracompact','Poincare4D.Freedman.Smoothing.OpenImmersion.ActualLocalImmersion','Poincare4D.Freedman.Smoothing.Microbundle.BundleMapRepresentatives']
assert all(n in pairs for n in principals)
save(EV/'source-imports-and-principal-pairs.json',{'direct_imports':{str(A/'ActualPointGermInverse.lean'):re.findall(r'^import\s+(\S+)',(A/'ActualPointGermInverse.lean').read_text(),re.M)},'principals':{n:pairs[n] for n in principals},'single_flat_contract_identity':True})
links={}
for p in W.rglob('*'):
 if p.is_symlink():
  links[str(p.relative_to(W))]={'link':os.readlink(p),'resolved':str(p.resolve(strict=True)),'lstat_mode':p.lstat().st_mode,'read_only_old_namespace_alias':True}
assert list(links)==['evidence/native-overlay/Mathlib']
save(EV/'readonly-namespace-aliases.json',links)
save(EV/'final-integrity-check.json',{'checked_utc':datetime.now(timezone.utc).isoformat(),'author_frozen_regular_files_checked':len(checked),'author_all_unchanged':True,'author_final_freeze_sha256':sha(A/'FINAL_FREEZE.json'),'all_pre_and_post_gate_controls_rechecked':len(before),'all_fixed':True,'source_sha256':sha(A/'ActualPointGermInverse.lean'),'fresh_main_object_sha256':sha(obj),'readonly_namespace_aliases_count':len(links),'author_records':checked})
(W/'verification.json').write_bytes((EV/'verification.json').read_bytes())
(W/'REPORT.md').write_text('''# CX111 actual point-germ inverse — independent nonauthor FINAL PASS

No mathematical or build defect was found. The complete frozen 81-line source and its concrete calibration were read independently. This reviewer did not author this source; the reviewer previously checked the differential/local-formal prerequisites and authored other historical modules. That history is disclosed and does not make this a new independent review of the entire closure. This is internal Codex nonauthor verification, not Claude reciprocal acceptance, root acceptance or canonical promotion.

## Exact result

The arbitrary original continuous f : A × M → E and its genuine formal BundleMapRepresentative F produce an open U containing the specified original p, an actual total-RegularFamily G on A × U, actual total/slice open embeddings and G(a,p)=f(a,p). There is ONE ambient open V containing p with V≤U, working for EVERY a. For every endpoint in V, both the original fixed-p point in F.source on M and the correctly typed fixed-pU point in the selected differential G.source on U are retained; the two formal values are literally equal.

M has ONE compatible MetricSpace topology and its original charted structure. The actual subtype U inherits that topology. The imported native metric-paracompact instance and compact Hausdorff A justify the derivative on A × U without assuming arbitrary open-subspace inheritance of paracompactness. The continuous fixed-fibre map J pulls the actual selected derivative source back to an open set containing ALL A × {pU}. The compact tube lemma produces the common neighborhood; it does not discard parameters. Its open image in original M gives V. Only the FIRST paired component uses the fixed-point equality; the original full-value formula supplies the rest. No moving-base equality f(a,x)=G(a,x) is asserted.

The supplementary calibration starts with A=I and spatially CONSTANT f(a,x)=a on ℝ. A real canonical tangent trivialization and formal-seed theorem construct F, then the NEW theorem constructs U/G/V. It proves both source memberships and the value identity for all parameters; it does not input an actual immersion or desired equality. The constant spatial slice's failure of injectivity is kernel checked, and the named parameterBase definition separately passes the standard-axiom and strict-safety query.

This is the reverse representative-level FIXED-POINT germ identity, complementing the earlier recovery of the same old g from its differential. It does not prove moving-base formal homotopy, completed germ-quotient equivalence/naturality, disc/attaching comparison preserving a given whole H₂, compatible new-core fronts, S2/full B/A/Lees/Poincaré. No expected filler or global regular family was hidden in inputs.

## Actual gate and provenance

Official Lean 4.35.0 exact eb6cafb7290e8bd5f2937522d8d804f58f02bafc build: empty peer prefix, one whole original source freshly compiled, zero diagnostics. Native owner census with exporting disabled audits ALL1 declaration (the public theorem; no private/generated target declarations exist). Transitive axioms are confined to propext/Classical.choice/Quot.sound. Owned axioms, unsafe, partial and implemented_by are rejected. The real calibration compiled separately with zero diagnostics. No author/development target fallback exists.

Actual loader6933 = 1 fresh target + 6932 inherited exact source/main pairs. All13938 pre/post recorded hash controls stayed fixed and were rechecked at finalization; all34 author frozen regular artifacts also remain unchanged. The fresh main object has exactly the author's immutable output bytes, but was produced by a distinct whole-source compilation into an initially empty directory. Native ownership and private/generated checks were not inferred from declaration names.

The actual differential comes from relative_formal_front_peer/evidence/objects and exact FINALb253b13b3978df385a54794047583f30d37ef1b2ba3b6ecda9af83083ff1203c. Its old physical pairs are preserved. Exactly ONE additional native module, Mathlib.Topology.EMetricSpace.Paracompact, is selected and its actual source/main pair matches the accepted860 canonical loader and source-hash evidence. Its source SHA is be4a77210b80bdb34dc0d8e0eefd286721d282b3b2a6a720889dc2c3ccf2ba57 and object SHA e81ce7d9c36ae692839d17cc7c45f1d7d61a7eb5a52747eea53ed6cae5d328a8. The peer contains just one read-only directory alias to the existing complete native Mathlib namespace; its target is recorded, and every actually selected old physical object/source is still checked. No old proof/cache body was written or rebuilt. Old historical acceptance limitations remain unchanged; this is a selected source/main audit with inherited sidecar evidence, not a new all-history sidecar rebuild or acceptance upgrade.

Source: b8af34cbf9fa753cabb39bfc939efc3773f4d319b1edade0446c4459c818b44c.
Author FINAL: d1c3099dff60eeab4b63f9cbb634371a56299f703c4ec5a0aef6019130d5263b.
Fresh object: 7192bb61c56aa1d8997d55028d4276f124d31989c73ce23951a28557695e1ab1.

REPORT/SEMANTIC_REVIEW, actual commands/logs, all-owned query, source/object pairs, loader, hashes, source freeze, convenience verification and full FINAL_REVIEW_FREEZE are in this new peer directory. No old mathematical source/evidence, Git state or shared control state was changed.
''')
(W/'HANDOFF.md').write_text('''# CX111 independent handoff

Status INDEPENDENT_NONAUTHOR_FINAL_PASS; no root/opposite-engineer acceptance claimed.

- Original frozen source ../actual_point_germ_inverse/ActualPointGermInverse.lean,81 lines, SHAb8af34cbf9fa753cabb39bfc939efc3773f4d319b1edade0446c4459c818b44c.
- Exact statement: LashofActualPointGerm.exists_fixed_point_derivative_inverse.
- Genuine arbitrary F/f → U/G/ONE V for all parameters, with original-M and actual-subtype-U source memberships and fixed-point value equality.
- Actual receipt evidence/verification.json, identical convenience verification.json. Emptyfresh1/all1/std3safe/0diag; real constant-spatial formal-seed example also0diag.
- Object evidence/objects/ActualPointGermInverse.olean, SHA7192bb61c56aa1d8997d55028d4276f124d31989c73ce23951a28557695e1ab1.
- Environment evidence/environment.json. Old exact pairs evidence/inherited-source-object-pairs.json; new pair evidence/fresh-source-object-pairs.json; principal imports evidence/source-imports-and-principal-pairs.json; old namespace alias evidence/readonly-namespace-aliases.json.
- Scope limits in REPORT and SEMANTIC_REVIEW: fixed point only; no moving-base/disc/attaching homotopy comparison, S2/full B or canonical promotion.
- FINAL_REVIEW_FREEZE.json seals all regular peer artifacts and the separately recorded one read-only old namespace alias. Author evidence remains unchanged. Peer stops writing after this freeze.
''')
files={}
for p in sorted(W.rglob('*')):
 if p.is_file() and not p.is_symlink() and p.name!='FINAL_REVIEW_FREEZE.json':
  files[str(p.relative_to(W))]={'sha256':sha(p),'bytes':p.stat().st_size}
final={'status':'INDEPENDENT_NONAUTHOR_FINAL_PASS_FROZEN','finished_utc':datetime.now(timezone.utc).isoformat(),'sources':v['sources'],'source_lines':81,'fresh_sources':1,'all_owned':1,'verification_sha256':sha(EV/'verification.json'),'author_final_freeze_sha256':sha(A/'FINAL_FREEZE.json'),'regular_file_count':len(files),'readonly_namespace_aliases':links,'current_source_authorship':False,'root_or_opposite_acceptance_claimed':False,'files':files}
save(W/'FINAL_REVIEW_FREEZE.json',final)
print(json.dumps({'status':final['status'],'verification_sha256':sha(EV/'verification.json'),'final_sha256':sha(W/'FINAL_REVIEW_FREEZE.json'),'regular_files':len(files),'readonly_aliases':len(links),'objects':str(EV/'objects'),'report_sha256':sha(W/'REPORT.md')},indent=2))
