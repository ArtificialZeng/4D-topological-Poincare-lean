from pathlib import Path
from datetime import datetime, timezone
import hashlib,json,re
W=Path(__file__).resolve().parent;A=W.parent/'relative_formal_front';EV=W/'evidence'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
save=lambda p,x:Path(p).write_text(json.dumps(x,indent=2)+'\n')
v=read(EV/'verification.json');assert v['status']=='INDEPENDENT_NONAUTHOR_FRESH1_ALL_OWNED_PASS'
assert v['all_owned_count']==17 and v['source_lines']==201 and v['all_hashes_fixed']
assert sha(A/'FINAL_FREEZE.json')=='97ea34ba58ed9bbe2028a35edfc82b2a6d6b5958917ce409ab4f435408b1ad3c'
author=read(A/'FINAL_FREEZE.json');authorchecked={}
for rel,row in author['files'].items():
 p=A/rel;h=sha(p);assert h==row['sha256'];authorchecked[str(p)]=h
assert len(authorchecked)==37
before=read(EV/'hashes-before.json');after=read(EV/'hashes-after.json');assert before==after
for p,h in before.items():assert sha(p)==h,('late control change',p)
assert sha(A/'ActualRegularDifferential.lean')=='f45c9d98b336ac124099c166e1ec6b41c390b8871ff7d66097c039e14c2933c0'
actual=read(EV/'actual-loader.json');prior=read(EV/'inherited-source-object-pairs.json')
principal=['LashofHandleContract','LocalFormalRegularRealization','Poincare4D.Freedman.Smoothing.Microbundle.SubordinateMaxFunctions','Poincare4D.Freedman.Smoothing.Microbundle.LocallyFiniteGermPasting','Poincare4D.Freedman.Smoothing.Microbundle.BundleMapRepresentatives','Poincare4D.Freedman.Smoothing.OpenImmersion.ActualLocalImmersion']
assert all(n in prior for n in principal)
imports={str(p):re.findall(r'^import\s+(\S+)',p.read_text(),re.M) for p in [A/'ActualRegularDifferential.lean']}
save(EV/'source-imports-and-principal-pairs.json',{'direct_imports':imports,'principals':{n:prior[n] for n in principal},'single_flat_contract_identity':True,'no_actual_puncture_target_imported_or_counted_as_fresh': 'ActualPunctureLocalRegular' not in actual})
fresh={}
for pstr,h in v['sources'].items():
 p=Path(pstr);m=p.stem;obj=Path(actual[m]);assert obj==EV/'objects'/(m+'.olean')
 assert sha(obj)==v['new_fresh_object_hashes'][m]
 fresh[m]={'source':pstr,'source_sha256':h,'selected_object':str(obj),'physical_object':str(obj.resolve(strict=True)),'sha256_before':sha(obj),'review_role':'CURRENT_NONAUTHOR_FRESH_TARGET','root_acceptance_claimed':False}
save(EV/'fresh-source-object-pairs.json',fresh)
save(EV/'final-integrity-check.json',{'checked_utc':datetime.now(timezone.utc).isoformat(),'author_frozen_regular_files_checked':len(authorchecked),'author_all_unchanged':True,'author_final_freeze_sha256':sha(A/'FINAL_FREEZE.json'),'all_pre_and_post_gate_controls_rechecked':len(before),'all_fixed':True,'source_sha256':sha(A/'ActualRegularDifferential.lean'),'own_fresh_main_objects':{m:row['sha256_before'] for m,row in fresh.items()},'author_records':authorchecked})
(W/'verification.json').write_bytes((EV/'verification.json').read_bytes())
(W/'REPORT.md').write_text('''# Actual regular differential — independent nonauthor FINAL PASS

No mathematical or build defect was found in the frozen 201-line source. This Codex reviewer did not author this source. The complete source, author proof notes/reports and the real noninjective calibration were read. Detailed source-level findings are in SEMANTIC_REVIEW.md. This is internal nonauthor verification, not Claude reciprocal acceptance, root acceptance or canonical promotion.

## Proved scope

`LashofActualDifferential.differential` actually constructs the canonical tangent-microbundle BundleMapRepresentative for an arbitrary total RegularFamily g. On the exact original pullback point ((a,x),(x,y)) its map is (g(a,x),g(a,y)). Its open source contains the ENTIRE diagonal section. A produced locally finite closed refinement and a real common-section shrinking ensure that any two retained points in a fixed fibre lie in one original local injectivity neighborhood. Thus no global slice-injectivity or desired representative premise was introduced. The construction requires explicit T2/paracompactness of P × M and the original charted topological-additive-group model E; it does not add finite dimension, target Hausdorffness or a smoothing to this general part.

Actual agreement of two original families on a common open O gives one actual near-diagonal differential agreement domain over P × O, using BOTH original physical points in O. For compact P and finite-dimensional real inner-product target, fixed-fibre realization of this derivative returns the SAME original g on one spatial neighborhood, with actual total regularity and open embeddings. The supplementary Bool × ℝ → ℝ example proves failure of global slice injectivity and still consumes the derivative producer.

This closes literal d, actual-agreement preservation and the point-germ s∘d recovery. It does not prove d∘s for arbitrary formal data, a relative-handle comparison preserving a supplied whole homotopy H₂, moving-base formal-germ equality, quotient naturality, arbitrary formal-data-compatible original fronts or global S2/full Lashof B/A/Lees/Poincaré. Those gaps were not hidden in new inputs.

## Actual independent gate

Official Lean 4.35.0, exact eb6cafb7290e8bd5f2937522d8d804f58f02bafc build: one whole source compiled into an initially EMPTY peer object directory, zero diagnostics, no author/development target fallback. Native module ownership, with exporting disabled, audited ALL17 target declarations: 8 noninternal names (including generated `differential.congr_simp`), 1 private declaration and 8 further internal generated declarations. All transitive axioms are within propext/Classical.choice/Quot.sound; owned axioms, unsafe, partial and implemented_by are rejected. The extra calibration also compiled with zero diagnostics and its 3 explicitly named definitions passed the same safety/axiom checks; it is not counted as an additional promoted module.

The actual loader selected 6931 modules: 1 exact fresh target and 6930 reused old source/main pairs. Every selected old physical object and its exact source SHA matched the frozen inherited bank; all13935 recorded controls stayed fixed before/after and were rechecked at finalization. The current author FINAL and all37 frozen regular files also remained unchanged. The new main object's SHA equals the author's literal output, as expected for the same immutable source/compiler/import bytes; the proof was nevertheless compiled afresh with no target fallback.

The local-formal prerequisite uses the distinct nonauthor `local_formal_regular_realization_peer/evidence/objects` object and exact FINAL5163431e3a9b66413ab8351562acb4f4effda5ae1dcd4078651f196ff6e01fce. The selected old accepted-object overlay is reused read-only and contains no new target. The flat LashofHandleContract identity remains singular. The reviewer's old local-formal review and historical producer roles are disclosed. This gate checks selected old SOURCE/MAIN objects and pins their prior records; it does not freshly rebuild the historical closure or repeat its full sidecar census, and does not upgrade inherited receipt/provenance limitations. Direct imports and principal physical source/object pairs are recorded separately.

Source SHA: f45c9d98b336ac124099c166e1ec6b41c390b8871ff7d66097c039e14c2933c0.
Author FINAL SHA: 97ea34ba58ed9bbe2028a35edfc82b2a6d6b5958917ce409ab4f435408b1ad3c.
Fresh object SHA: 59e20df0bd47451fcb30c4b191b5c896f585fecbe87fa7189d87c166ca905b9f.

All writes are confined to this new peer directory. No original mathematical file, author evidence, old object, Git state or shared control state was changed. Actual commands, compiler logs, all-owned census, loader pairs, hashes and measured receipt are retained under evidence/.
''')
(W/'HANDOFF.md').write_text('''# Independent review handoff

Status: INDEPENDENT_NONAUTHOR_FINAL_PASS, pending root/opposite-engineer acceptance.

- Frozen original: ../relative_formal_front/ActualRegularDifferential.lean, 201 lines, SHA f45c9d98b336ac124099c166e1ec6b41c390b8871ff7d66097c039e14c2933c0.
- Full independent results: REPORT.md and SEMANTIC_REVIEW.md.
- Actual gate: evidence/verification.json (identical convenience copy verification.json); official emptyfresh1/all17, zero diagnostics, standard3/strictsafe.
- Exact own object: evidence/objects/ActualRegularDifferential.olean; main SHA59e20df0bd47451fcb30c4b191b5c896f585fecbe87fa7189d87c166ca905b9f.
- Exact environment: evidence/environment.json; existing OLD prefixes remain immutable. No author new target fallback.
- Full old source/main pairs: evidence/inherited-source-object-pairs.json. New pair: evidence/fresh-source-object-pairs.json. Full compiler selections: evidence/actual-loader.json. Principal imports/pairs: evidence/source-imports-and-principal-pairs.json.
- Scope: actual d, original-agreement preservation, fixed-point s∘d only. No relative-handle/whole-H₂ comparison, arbitrary-F moving-base equality, full B/S2 or canonical acceptance.
- FINAL_REVIEW_FREEZE.json seals all regular artifacts below this peer directory. No old sources/evidence were modified.
''')
files={}
for p in sorted(W.rglob('*')):
 if p.is_file() and not p.is_symlink() and p.name!='FINAL_REVIEW_FREEZE.json':
  files[str(p.relative_to(W))]={'sha256':sha(p),'bytes':p.stat().st_size}
final={'status':'INDEPENDENT_NONAUTHOR_FINAL_PASS_FROZEN','finished_utc':datetime.now(timezone.utc).isoformat(),'sources':v['sources'],'source_lines':201,'fresh_sources':1,'all_owned':17,'verification_sha256':sha(EV/'verification.json'),'author_final_freeze_sha256':sha(A/'FINAL_FREEZE.json'),'regular_file_count':len(files),'current_source_authorship':False,'root_or_opposite_acceptance_claimed':False,'files':files}
save(W/'FINAL_REVIEW_FREEZE.json',final)
print(json.dumps({'status':final['status'],'verification_sha256':sha(EV/'verification.json'),'final_sha256':sha(W/'FINAL_REVIEW_FREEZE.json'),'regular_files':len(files),'objects':str(EV/'objects'),'report_sha256':sha(W/'REPORT.md')},indent=2))
