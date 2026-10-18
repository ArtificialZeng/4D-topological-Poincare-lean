from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,re
W=Path(__file__).resolve().parent;A=W.parent/'formal_disk_comparison';EV=W/'evidence'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
save=lambda p,x:Path(p).write_text(json.dumps(x,indent=2)+'\n')
v=read(EV/'verification.json');assert v['status']=='INDEPENDENT_NONAUTHOR_FRESH1_ALL_OWNED_PASS'
assert v['source_lines']==362 and v['all_owned_count']==64 and v['whole_source_zero_diagnostics']
assert sha(A/'FINAL_FREEZE.json')=='cf727551573e43dc0afde111c1ef536bb1f7d504b687a41c75f1438055c8ec63'
checked={}
for rel,row in read(A/'FINAL_FREEZE.json')['files'].items():
 p=A/rel;assert sha(p)==row['sha256'];checked[str(p)]=sha(p)
assert len(checked)==36
controls=read(EV/'hashes-before.json');assert controls==read(EV/'hashes-after.json')
for p,h in controls.items():assert sha(p)==h,('late control changed',p)
assert sha(A/'FormalDiskContraction.lean')=='54bfa7e00203ba9ae49d2ddba79dcf73a00ac83ba77fc8d9bad75f4b01728415'
actual=read(EV/'actual-loader.json');prior=read(EV/'inherited-source-object-pairs.json');decl=read(EV/'all-owned.json');obj=EV/'objects/FormalDiskContraction.olean'
assert actual['FormalDiskContraction']==str(obj)
assert sha(obj)==v['new_fresh_object_hashes']['FormalDiskContraction']=='2dc40480b4c90233f5161c63f346eaf0228c735e91ebf9d76e778881e97a1782'
assert len(actual)==4252 and len(prior)==4251
excluded=['LashofHandleContract','ActualRegularDifferential','LocalFormalRegularRealization','ActualPointGermInverse']
assert not set(excluded).intersection(actual)
assert not any(n.endswith('.LashofHandleContract') for n in actual)
external=[d for d in decl if not d['name'].startswith('LashofFormalDiskComparison.')]
assert any(d['name']=='PunctureSmoothing.tangentMicrobundle.congr_simp' for d in external)
principal=['Poincare4D.Freedman.Smoothing.Microbundle.BundleMapRepresentatives','Poincare4D.Freedman.Smoothing.Microbundle.MicrobundlePullback','Poincare4D.Freedman.Smoothing.MicrobundleGerms','Mathlib.Geometry.Manifold.HasGroupoid','Mathlib.Analysis.Normed.Module.Convex']
assert all(n in prior for n in principal)
save(EV/'source-imports-and-principal-pairs.json',{'direct_imports':{str(A/'FormalDiskContraction.lean'):re.findall(r'^import\s+(\S+)',(A/'FormalDiskContraction.lean').read_text(),re.M)},'principals':{n:prior[n] for n in principal},'listed_research_modules_NOT_consumed':excluded,'qualified_flat_contract_NOT_consumed':True,'environment_prefixes_not_import_claims':True})
save(EV/'fresh-source-object-pairs.json',{'FormalDiskContraction':{'source':str(A/'FormalDiskContraction.lean'),'source_sha256':sha(A/'FormalDiskContraction.lean'),'selected_object':str(obj),'physical_object':str(obj.resolve(strict=True)),'sha256_before':sha(obj),'review_role':'CURRENT_NONAUTHOR_FRESH_TARGET','root_acceptance_claimed':False}})
save(EV/'outside-namespace-owned-declarations.json',{'target_module':'FormalDiskContraction','outside_namespace_but_actually_owned_by_target':external,'all_included_in_native_std3_and_safety_audit':True})
save(EV/'final-integrity-check.json',{'checked_utc':datetime.now(timezone.utc).isoformat(),'author_frozen_regular_files_checked':len(checked),'all_author_artifacts_unchanged':True,'all_controls_rechecked':len(controls),'all_hashes_fixed':True,'source_sha256':sha(A/'FormalDiskContraction.lean'),'fresh_object_sha256':sha(obj),'no_old_dependency_rebuild':True,'no_raw_actual_family_research_targets_selected':True,'author_records':checked})
(W/'verification.json').write_bytes((EV/'verification.json').read_bytes())
(W/'REPORT.md').write_text('''# CX114 formal disk contraction — independent nonauthor FINAL PASS

No mathematical or build defect was found. The full362-line source, author specification/proof notes/reports, exact endpoints and all7 calibration terms were independently read. This reviewer did not author CX114; historical other-module producer/reviewer roles remain disclosed. This is internal Codex nonauthor verification, not Claude/root/canonical acceptance. Detailed semantic checks are in SEMANTIC_REVIEW.md.

The producer starts with ORIGINAL continuous f, genuine formal representative F, and an ACTUAL convex open U⊂E containing0. It constructs a canonical representative over f(a,(1−t)x), with no actual immersion, desired homotopy or output-source certificate input. The shifted fibre point is (1−t)x+y−x. Its TRUE source explicitly requires this vector to belong to ORIGINAL U and its transported point to belong to ORIGINAL F.source. That source is jointly open and contains the whole diagonal for ALL parameters/times/physical base points. Only ContinuousOn on that actual source is required/proved; outside it the actual total function defaults to the target section. No default value is used to enlarge valid source claims.

The base contraction is not assumed injective or regular at t=1. For a fixed NEW base, the actual transported fibre points have the SAME OLD base, so original F fibre injectivity and translation cancellation prove the needed fibre injection. No hidden base-immersion premise occurs.

The physical-coordinate eta law covers the entire actual total space. At time0 source membership is EXACTLY old F.source and values agree there. At time1 source membership is EXACTLY the existence of a real y−x∈U together with the original zero-fibre point lying in F.source; the value law keeps these exact conditions. Convexity is never mistaken for closure under differences. At physical x=0 the SAME entire original zero fibre has exact source iff/value preservation for ALL times and parameters. Original base formulas and the off-source target-section default are separately public. Arbitrary original total-function values outside F.source are deliberately not asserted equal.

This is a genuine convex-coordinate representative contraction for Lashof printed pp298–300(b). It does not prove a mapping-space/semisimplicial restriction homotopy equivalence, all πk statements, arbitrary point-germ extension, general-neighborhood transport, relative-face/whole-H₂ comparison, S2/full B/A/Lees/Poincaré. The hypotheses explicitly include convex U; the report does not silently generalize them to arbitrary source neighborhoods.

## Actual independent gate

Official Lean4.35.0 exact eb6cafb7290e8bd5f2937522d8d804f58f02bafc: the entire ORIGINAL source compiled into an initially EMPTY peer prefix, zero diagnostics. Native ownership with exporting disabled audited ALL64 constants:49 noninternal/nonprivate names (including generated congr_simp constants),15 internal-detail,0 private. The actually target-owned PunctureSmoothing.tangentMicrobundle.congr_simp lies outside the source namespace and WAS included; no namespace-prefix approximation was used. All transitive axioms are within propext/Classical.choice/Quot.sound; owned axioms, unsafe, partial and implemented_by are rejected. No author/development target fallback exists.

The real calibration on U=ball0 2⊂ℝ, target manifold Q=U, supplies its ORIGINAL explicit tangent projection representative. It proves a nonconstant off-diagonal value (1,3/2)→(0,1/2), actual final-source exclusion when original x=−3/2,y=3/2 have difference3∉U, and exact whole-zero-fibre preservation alltime. All7 named definitions/proof terms were separately compiled and safety/axiom checked with zero diagnostics. These are supplementary kernel probes, not new promoted source modules.

Actual loader4252 = 1 fresh target + 4251 inherited exact source/main pairs. All8576 controls remained fixed before/after and were rechecked at finalization. All36 frozen regular author artifacts are unchanged. The new object matches the author's immutable output bytes but was actually rebuilt in this independent empty prefix. Commands/logs, native census, loader, hashes and exact source/object paths are retained under evidence/.

The exact relative_formal_front_peer frozen source/main bank (FINALb253b13b3978df385a54794047583f30d37ef1b2ba3b6ecda9af83083ff1203c) authenticates all selected canonical/native inputs. Despite available environment prefixes, the actual loader imports NO flat/canonical LashofHandleContract, ActualRegularDifferential, LocalFormalRegularRealization or ActualPointGermInverse research target. Only existing canonical microbundle/native objects are used. No old closure was rebuilt or its historical accepted/provisional/reciprocal status upgraded; this selected main-object audit is not a fresh scan/rebuild of every old sidecar.

Source SHA54bfa7e00203ba9ae49d2ddba79dcf73a00ac83ba77fc8d9bad75f4b01728415. Author FINALcf727551573e43dc0afde111c1ef536bb1f7d504b687a41c75f1438055c8ec63. Fresh main SHA2dc40480b4c90233f5161c63f346eaf0228c735e91ebf9d76e778881e97a1782.

The initial tool selected the not-yet-created peer cwd and was rejected before any process ran; this mechanical launch issue is retained in LAUNCHER_NOTE.md. The actual independent Lean run had no failed source compile. All writes are confined to this peer directory; no original mathematical file, author/old evidence/cache, Git or shared control state was changed.
''')
(W/'HANDOFF.md').write_text('''# CX114 independent handoff

INDEPENDENT_NONAUTHOR_FINAL_PASS; pending root/opposite-engineer acceptance.

- Exact original FormalDiskContraction.lean:362lines, SHA54bfa7e00203ba9ae49d2ddba79dcf73a00ac83ba77fc8d9bad75f4b01728415.
- Main producer: LashofFormalDiskComparison.contractRepresentative; exact source/value zero/one/origin laws preserve ORIGINAL U and ORIGINAL F.
- Receipt evidence/verification.json, identical convenience verification.json. Official emptyfresh1/all64/0diag/std3safe;7 named real calibration terms passed.
- Object evidence/objects/FormalDiskContraction.olean, SHA2dc40480b4c90233f5161c63f346eaf0228c735e91ebf9d76e778881e97a1782. Environment evidence/environment.json.
- Actual old source/main pairs, source imports/principals, fresh pair, loader, all-owned census (including outside-namespace generated names) and hashes are under evidence/.
- Source-exterior values are only a target-section default; they are not original off-source F values or extra valid source. Constant endpoint base is NOT assumed an immersion.
- Scope: actual convex-coordinate formal representative contraction, not mapping-space/semisimplicial equivalence, allπk, whole-H₂ comparison or S2/full B.
- REPORT/SEMANTIC_REVIEW/LAUNCHER_NOTE retain all material limits and actual execution history. Author36 frozen regular artifacts remain unchanged. FINAL_REVIEW_FREEZE.json seals all regular peer records. Peer stops writing after freeze.
''')
files={}
for p in sorted(W.rglob('*')):
 if p.is_file() and not p.is_symlink() and p.name!='FINAL_REVIEW_FREEZE.json':files[str(p.relative_to(W))]={'sha256':sha(p),'bytes':p.stat().st_size}
assert not any(p.is_symlink() for p in W.rglob('*'))
final={'status':'INDEPENDENT_NONAUTHOR_FINAL_PASS_FROZEN','finished_utc':datetime.now(timezone.utc).isoformat(),'sources':v['sources'],'source_lines':362,'fresh_sources':1,'all_owned':64,'verification_sha256':sha(EV/'verification.json'),'author_final_freeze_sha256':sha(A/'FINAL_FREEZE.json'),'regular_file_count':len(files),'reviewer_is_source_author':False,'root_or_opposite_acceptance_claimed':False,'files':files}
save(W/'FINAL_REVIEW_FREEZE.json',final)
print(json.dumps({'status':final['status'],'verification_sha256':sha(EV/'verification.json'),'final_sha256':sha(W/'FINAL_REVIEW_FREEZE.json'),'regular_files':len(files),'objects':str(EV/'objects'),'report_sha256':sha(W/'REPORT.md')},indent=2))
