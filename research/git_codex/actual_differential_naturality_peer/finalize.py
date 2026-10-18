from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,re
W=Path(__file__).resolve().parent;A=W.parent/'actual_differential_naturality';EV=W/'evidence'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
save=lambda p,x:Path(p).write_text(json.dumps(x,indent=2)+'\n')
v=read(EV/'verification.json');assert v['status']=='INDEPENDENT_NONAUTHOR_FRESH1_ALL_OWNED_PASS'
assert v['source_lines']==93 and v['all_owned_count']==14 and v['whole_source_zero_diagnostics']
assert sha(A/'FINAL_FREEZE.json')=='326de5a31c73fe5139a223f9725a957ca1430f713e5a9d6ec8fabbb6df942db6'
checked={}
for rel,row in read(A/'FINAL_FREEZE.json')['files'].items():
 p=A/rel;assert sha(p)==row['sha256'];checked[str(p)]=sha(p)
assert len(checked)==32
controls=read(EV/'hashes-before.json');assert controls==read(EV/'hashes-after.json')
for p,h in controls.items():assert sha(p)==h,('late control changed',p)
assert sha(A/'ActualDifferentialNaturality.lean')==read(W/'PRE_REVIEW_SNAPSHOT.json')['source_sha256']=='6c09e9ac5f3a701500f527d66b923d2d79368767ec6a7ca6694a5d8145ca22d0'
actual=read(EV/'actual-loader.json');prior=read(EV/'inherited-source-object-pairs.json');obj=EV/'objects/ActualDifferentialNaturality.olean'
assert actual['ActualDifferentialNaturality']==str(obj)
assert sha(obj)==v['new_fresh_object_hashes']['ActualDifferentialNaturality']=='dc95a3f373b66d83a3d9e01c6c5f3d555b978792eaf4bf4972ecf5fadacf553e'
assert len(actual)==6935 and len(prior)==6934
principal=['ActualRegularDifferential','ParameterBaseChange','LocalFormalRegularRealization','LashofHandleContract','RegularFamilyOperations','ParameterFibers','Poincare4D.Freedman.Smoothing.Microbundle.BundleMapRepresentatives']
assert all(n in prior for n in principal)
save(EV/'source-imports-and-principal-pairs.json',{'direct_imports':{str(A/'ActualDifferentialNaturality.lean'):re.findall(r'^import\s+(\S+)',(A/'ActualDifferentialNaturality.lean').read_text(),re.M)},'principals':{n:prior[n] for n in principal},'single_flat_contract_identity':True})
save(EV/'fresh-source-object-pairs.json',{'ActualDifferentialNaturality':{'source':str(A/'ActualDifferentialNaturality.lean'),'source_sha256':sha(A/'ActualDifferentialNaturality.lean'),'selected_object':str(obj),'physical_object':str(obj.resolve(strict=True)),'sha256_before':sha(obj),'review_role':'CURRENT_NONAUTHOR_FRESH_TARGET','root_acceptance_claimed':False}})
save(EV/'final-integrity-check.json',{'checked_utc':datetime.now(timezone.utc).isoformat(),'author_frozen_regular_files_checked':len(checked),'all_author_artifacts_unchanged':True,'all_controls_rechecked':len(controls),'all_hashes_fixed':True,'source_identical_to_pre_review_snapshot':True,'source_sha256':sha(A/'ActualDifferentialNaturality.lean'),'fresh_object_sha256':sha(obj),'author_records':checked})
(W/'verification.json').write_bytes((EV/'verification.json').read_bytes())
(W/'REPORT.md').write_text('''# CX112 differential naturality — independent nonauthor FINAL PASS

No mathematical or build blocker was found. The entire 93-line frozen source, author TARGET/PROOF_NOTES/REPORT/HANDOFF, real calibration and reused ParameterBaseChange proof were read. The body exactly matches the earlier semantic snapshot. Detailed checks are in SEMANTIC_REVIEW.md. This reviewer did not author CX112; upstream reviewer/other historical producer roles are disclosed. This is internal Codex nonauthor evidence, not Claude reciprocal approval, root acceptance or canonical promotion.

The actual parameterPoint sends ((a,x),(x,y)) to ((r(a),x),(x,y)), preserving both physical points and their pullback relation. reparamFormal genuinely produces an arbitrary original representative's parameter pullback, with the exact source inverse image, whole-section membership, original continuous base and values. Its fibre-injectivity proof fixes the NEW base before invoking original F's injectivity on one OLD fibre. Thus the continuous parameter map r need not be injective, open or locally invertible.

The previously checked ParameterBaseChange producer gives actual TOTAL regularity under every continuous r. It therefore permits closed simplicial face maps, repeated parameters and fixed-time inclusions as actual instances, subject to their continuity and the naturality theorem's explicit T2/paracompact product hypotheses. The new naturality formula is literal on every original total-space point. The common-source theorem independently produces the open intersection of the two actual selected sources, retaining the ENTIRE section for ALL new parameters. It does not identify arbitrary selected source sets or silently replace total regularity with fibrewise regularity. The nonempty I→Unit constant-map example proves r noninjective and consumes the full common-source conclusion on spatial ℝ.

Official Lean4.35.0 exact eb6cafb7290e8bd5f2937522d8d804f58f02bafc: the whole ORIGINAL source was compiled into an initially EMPTY peer prefix, zero diagnostics. Native module ownership with exporting disabled checks ALL14 declarations:4 public and10 generated/internal, no private target declarations. All transitive axioms lie in propext/Classical.choice/Quot.sound; own axioms, unsafe, partial and implemented_by are rejected. The real noninjective calibration independently compiled with zero diagnostics and all3 named definitions/theorems passed strict safety and standard-axiom checks. No author/development target fallback exists.

The actual loader selects6935 modules:1 exact fresh target and6934 inherited exact source/main pairs. All13970 controls stayed fixed before/after and were rechecked at finalization; all32 author frozen regular files also remain unchanged. ActualRegularDifferential is selected from relative_formal_front_peer/evidence/objects, FINALb253b13b3978df385a54794047583f30d37ef1b2ba3b6ecda9af83083ff1203c. ParameterBaseChange is selected from time_pasting_prerequisite_review/evidence/objects, FINALa894a4a13f3d5c511e29f82d958008eeaf54069620688e1cb1c7c8a58decb475, source022023640ff0e131041285aec0daf0893f317cc1ae50d750aca657b123c4e3df and main088dd0d54b04732f8a4cee26faf64d05e6c71f41ca4cf00da52f5f318d7fd50f. Every actual old physical source/main pair is matched to its frozen bank. Flat LashofHandleContract identity remains singular. These old libraries/sidecars are not rebuilt or newly accepted; inherited provenance and reciprocal-approval limits remain unchanged. Principal real paths and exact bindings are separately recorded.

The source SHA is6c09e9ac5f3a701500f527d66b923d2d79368767ec6a7ca6694a5d8145ca22d0. Author FINAL is326de5a31c73fe5139a223f9725a957ca1430f713e5a9d6ec8fabbb6df942db6. Fresh object isdc95a3f373b66d83a3d9e01c6c5f3d555b978792eaf4bf4972ecf5fadacf553e. Same object bytes as the author's output do not replace the actual independent fresh compile.

This closes representative-level naturality for continuous parameter restrictions. It does not construct the quotient semi-simplicial object or its public identity/composition laws, prove the disk/point restriction homotopy equivalence or the relative handle comparison retaining a supplied WHOLE H₂, or prove S2/full Lashof B/A/Lees/Poincaré. No expected filler or naturality witness is an input. All writes are confined to this new peer directory; no original source/evidence, old cache, Git or shared control state was changed.
''')
(W/'HANDOFF.md').write_text('''# CX112 independent handoff

INDEPENDENT_NONAUTHOR_FINAL_PASS; pending root/opposite-engineer acceptance.

Original frozen ActualDifferentialNaturality.lean:93lines, SHA6c09e9ac5f3a701500f527d66b923d2d79368767ec6a7ca6694a5d8145ca22d0. Complete semantic review and actual gate scope: REPORT.md and SEMANTIC_REVIEW.md.

Receipt evidence/verification.json (identical convenience verification.json):official emptyfresh1/all14/0diag/std3safe. Fresh target evidence/objects/ActualDifferentialNaturality.olean, SHAdc95a3f373b66d83a3d9e01c6c5f3d555b978792eaf4bf4972ecf5fadacf553e. Environment evidence/environment.json; actual loader, all-owned census, source/physical-object pairs and hashes are under evidence/. No author/development target fallback.

True arbitrary continuous parameter pullback with both original physical points, actual total regularity via the old peer, literal paired-value naturality and one common open neighborhood of the entire section. No quotient simplicial object, disk/point equivalence, whole-H₂ relative comparison or S2/full B completion is claimed.

FINAL_REVIEW_FREEZE.json seals every regular peer artifact. Author32 frozen regular artifacts remain unchanged. This peer stops writing after finalization.
''')
files={}
for p in sorted(W.rglob('*')):
 if p.is_file() and not p.is_symlink() and p.name!='FINAL_REVIEW_FREEZE.json':files[str(p.relative_to(W))]={'sha256':sha(p),'bytes':p.stat().st_size}
assert not any(p.is_symlink() for p in W.rglob('*'))
final={'status':'INDEPENDENT_NONAUTHOR_FINAL_PASS_FROZEN','finished_utc':datetime.now(timezone.utc).isoformat(),'sources':v['sources'],'source_lines':93,'fresh_sources':1,'all_owned':14,'verification_sha256':sha(EV/'verification.json'),'author_final_freeze_sha256':sha(A/'FINAL_FREEZE.json'),'regular_file_count':len(files),'reviewer_is_source_author':False,'root_or_opposite_acceptance_claimed':False,'files':files}
save(W/'FINAL_REVIEW_FREEZE.json',final)
print(json.dumps({'status':final['status'],'verification_sha256':sha(EV/'verification.json'),'final_sha256':sha(W/'FINAL_REVIEW_FREEZE.json'),'regular_files':len(files),'objects':str(EV/'objects'),'report_sha256':sha(W/'REPORT.md')},indent=2))
