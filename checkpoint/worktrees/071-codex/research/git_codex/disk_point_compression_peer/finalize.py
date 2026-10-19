from pathlib import Path
from datetime import datetime,timezone
import json,hashlib,re
W=Path(__file__).resolve().parent;A=W.parent/'disk_point_compression';EV=W/'evidence'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
save=lambda p,x:Path(p).write_text(json.dumps(x,indent=2)+'\n')
v=read(EV/'verification.json');assert v['status']=='INDEPENDENT_NONAUTHOR_FRESH1_ALL_OWNED_PASS'
assert v['source_lines']==260 and v['all_owned_count']==19 and v['whole_source_zero_diagnostics']
assert sha(A/'FINAL_FREEZE.json')=='70806aaac7811c899b97c89d4613861c76af54f426630839354221339f928b5c'
checked={}
for rel,row in read(A/'FINAL_FREEZE.json')['files'].items():
 p=A/rel;assert sha(p)==row['sha256'];checked[str(p)]=sha(p)
assert len(checked)==32
controls=read(EV/'hashes-before.json');assert controls==read(EV/'hashes-after.json')
for p,h in controls.items():assert sha(p)==h,('late control changed',p)
assert sha(A/'DiskPointCompression.lean')==read(W/'PRE_REVIEW_RESOLUTION.json')['current_source_sha256']=='57adc8dce3122366bbdea048b7d445663d485a3e2281c09eacbd021ce9f1983b'
actual=read(EV/'actual-loader.json');pairs=read(EV/'inherited-source-object-pairs.json');obj=EV/'objects/DiskPointCompression.olean'
assert actual['DiskPointCompression']==str(obj)
assert sha(obj)==v['new_fresh_object_hashes']['DiskPointCompression']=='d2095af309539125d751657c96ba2252487bd8909ba61df9c42cedb3a8501736'
assert len(actual)==6384 and len(pairs)==6383
principal=['FlatSourceOpenTransport','ParameterBaseChange','LashofHandleContract','DifferentialGeometry.Topology.ClosedBall.RadialCompression','RegularFamilyOperations']
assert all(n in pairs for n in principal)
save(EV/'source-imports-and-principal-pairs.json',{'direct_imports':{str(A/'DiskPointCompression.lean'):re.findall(r'^import\s+(\S+)',(A/'DiskPointCompression.lean').read_text(),re.M)},'principals':{n:pairs[n] for n in principal},'single_flat_contract_identity':True,'old_development_labeled_snapshots_authenticated_by_frozen_physical_bytes_not_path_label':True})
save(EV/'fresh-source-object-pairs.json',{'DiskPointCompression':{'source':str(A/'DiskPointCompression.lean'),'source_sha256':sha(A/'DiskPointCompression.lean'),'selected_object':str(obj),'physical_object':str(obj.resolve(strict=True)),'sha256_before':sha(obj),'review_role':'CURRENT_NONAUTHOR_FRESH_TARGET','root_acceptance_claimed':False}})
T=W.parent/'time_pasting_prerequisite_review';assert sha(T/'FINAL_REVIEW_FREEZE.json')=='a894a4a13f3d5c511e29f82d958008eeaf54069620688e1cb1c7c8a58decb475'
tl=read(T/'evidence/actual-loader.json')['ParameterBaseChange'];ts=read(T/'verification.json')['sources']['ParameterBaseChange']
assert pairs['ParameterBaseChange']['source_sha256']==ts['sha256']==sha(ts['actual_source'])
assert pairs['ParameterBaseChange']['sha256_before']==tl['sha256']==sha(tl['physical_object'])
assert sha(pairs['ParameterBaseChange']['physical_object'])==tl['sha256']
flatcopy=W.parent/'cubical_index_one_handle/FlatSourceOpenTransport.lean'
assert sha(flatcopy)==pairs['FlatSourceOpenTransport']['source_sha256']
save(EV/'same_bytes_independent_prerequisite_crossbinding.json',{'ParameterBaseChange':{'selected_current_pair':pairs['ParameterBaseChange'],'distinct_nonauthor_peer_final':str(T/'FINAL_REVIEW_FREEZE.json'),'distinct_peer_final_sha256':sha(T/'FINAL_REVIEW_FREEZE.json'),'distinct_peer_source':ts,'distinct_peer_selected_object':tl,'source_and_main_bytes_equal':True,'different_selected_physical_path_explicit':True,'no_old_rebuild':True},'FlatSourceOpenTransport':{'selected_source':pairs['FlatSourceOpenTransport']['source'],'selected_source_sha256':pairs['FlatSourceOpenTransport']['source_sha256'],'other_literal_copy':str(flatcopy),'other_literal_copy_sha256':sha(flatcopy),'same_bytes_not_a_new_module_import_or_owner':True}})
save(EV/'final-integrity-check.json',{'checked_utc':datetime.now(timezone.utc).isoformat(),'author_frozen_regular_files_checked':len(checked),'all_author_artifacts_unchanged':True,'all_controls_rechecked':len(controls),'all_hashes_fixed':True,'strengthened_source_exactly_locked':True,'initial_weaker_statement_not_declared_false':True,'pre_review_exported_data_observation_resolved':True,'source_sha256':sha(A/'DiskPointCompression.lean'),'fresh_object_sha256':sha(obj),'author_records':checked})
(W/'verification.json').write_bytes((EV/'verification.json').read_bytes())
(W/'REPORT.md').write_text('''# CX113 actual disk/point compression — independent nonauthor FINAL PASS

No mathematical or build blocker remains in the final 260-line source. The complete source, full strengthening delta, author TARGET/PROOF_NOTES/REPORT/HANDOFF and both concrete calibration proofs were read, as were the actual radial reference and flat source-open transport. The original local Lashof printed pp298–300 was checked directly. This reviewer did not author CX113; historical local-handle author and prerequisite-review roles are disclosed. This is Codex internal nonauthor evidence, not Claude reciprocal approval, root acceptance or canonical promotion.

## Exact actual producers

For original F on a neighborhood V of the WHOLE closed unit disk, original H near0 on U, original r:A→B and actual common point agreement, the comparison constructs one N containing the WHOLE disk with N≤V, a concrete ambient endpoint homeomorphism e mapping N into ORIGINAL U, G on B×N and a TOTAL-RegularFamily K on (A×I)×N. K0 is ORIGINAL F on ALL N; K1 is G at the SAME r(a) on ALL N. K retains F's zero germ for all A×I, and the SAME G retains ORIGINAL H's zero germ for ALL B, without r being surjective. The proof uses the same explicit fixed positive ball for both germ witnesses. No compression, output regularity, disk extension or regular homotopy is input.

Every compression coefficient 1−t+t*c is strictly positive, so the selected radial stretch is a genuine homeomorphism at every time, never a zero-coefficient collapse. Actual joint forward AND inverse continuity produce a whole parameter-preserving source homeomorphism. The disk is preserved throughout the path and compressed into the original agreement region at its endpoint. Compact I×disk yields ONE neighborhood N valid for every time; no star-shaped U/V, compact A/B or target chart is assumed. An actual restricted open embedding and original total regularity prove K's TOTAL local-homeomorphism property. Slice-wise regularity is not substituted. Comparison explicitly uses ProperSpace E for disk compactness; finite-dimensional real normed models satisfy it.

The separate point-to-disk theorem takes ONLY original H near0, constructs actual e/N/G near the whole disk and all-parameter AgreeNear(G,H). It needs no given disk family and no ProperSpace assumption. These are the geometric steps in Lashof's actual restriction π-surjectivity/kernel argument. They do not themselves construct a mapping-space topology, all πk conclusions, based parameter-face stationarity, a completed semi-simplicial equivalence, formal-bundle disk restriction comparison, whole-H₂ relative lifting, S2/full B/A/Lees/Poincaré.

The initial 247-line pre-review identified an exported-data loss, not a false theorem: its comparison did not return all-B AgreeNear for the SAME G/H, and this cannot be inferred solely from a possibly nonsurjective r. The author/root strengthened the theorem before freezing, using the same actual fixed ball. The full final delta was independently read and the strengthened source freshly checked. Both old/new hashes and this resolution are retained in the pre-review records. No unsupported conclusion is patched into this peer report.

## Actual independent gate and provenance

Official Lean4.35.0 exact eb6cafb7290e8bd5f2937522d8d804f58f02bafc: one WHOLE original source compiled into an initially EMPTY peer prefix, zero diagnostics. Native module ownership with exporting disabled checks ALL19 declarations:9 public,6 private (including a generated private equation),4 further generated/internal. Standard transitive axioms are confined to propext/Classical.choice/Quot.sound; owned axioms, unsafe, partial and implemented_by are rejected. The actual nonconstant K example proves K0(1)=1 while |K1(1)|<1/4, and the H-only point inclusion example produces an actual extension near the whole disk. Both separately compiled with zero diagnostics and both named proof terms passed the same axiom/safety query. No author/development target fallback exists.

Actual loader6384 = 1 fresh target + 6383 exact inherited source/main pairs. All12833 recorded controls stayed fixed before/after and were rechecked at finalization. All32 author frozen regular artifacts also remain unchanged. The current main output matches the author's immutable bytes but was actually rebuilt in the independent empty prefix. Old selection and principal real paths are recorded under evidence/.

The exact frozen OpenChart peer bank FINAL46cb0f71087aef60c2001cc22fc3b2370fcac6b0dc916f7d5ce6383296949086 authenticates every actually selected old source/main pair. Some old prefixes have author/development labels; acceptance is not inferred from those labels. Their physical selected bytes must match the frozen bank, and historical accepted/provisional/reciprocal-review limits remain unchanged. The flat LashofHandleContract identity remains singular. ParameterBaseChange is physically selected at the legacy old prefix; its source022023640ff0e131041285aec0daf0893f317cc1ae50d750aca657b123c4e3df and main088dd0d54b04732f8a4cee26faf64d05e6c71f41ca4cf00da52f5f318d7fd50f additionally match the distinct time_pasting_prerequisite_review fresh peer bytes, FINALa894a4a13f3d5c511e29f82d958008eeaf54069620688e1cb1c7c8a58decb475. The inherited FlatSourceOpenTransport source is the exact compat file, byte-identical to the older cubical source; it is not confused with a new qualified module. Actual reference RadialCompression source/main identities are separately listed. No old closure is rebuilt, recounted or newly accepted, and this review does not repeat all historical sidecar checks.

Source SHA57adc8dce3122366bbdea048b7d445663d485a3e2281c09eacbd021ce9f1983b. Author FINAL70806aaac7811c899b97c89d4613861c76af54f426630839354221339f928b5c. Fresh main SHA d2095af309539125d751657c96ba2252487bd8909ba61df9c42cedb3a8501736. Source paths/commands are original-author read-only inputs; all new outputs are in this peer directory. No mathematical source, old evidence/cache, Git or shared control state was changed.
''')
(W/'HANDOFF.md').write_text('''# CX113 independent handoff

INDEPENDENT_NONAUTHOR_FINAL_PASS, pending root/opposite-engineer acceptance.

- Frozen original DiskPointCompression.lean:260lines, SHA57adc8dce3122366bbdea048b7d445663d485a3e2281c09eacbd021ce9f1983b.
- Actual terminals: LashofDiskPointCompression.exists_disk_point_comparison and exists_point_germ_disk_extension.
- Original F/H/r, WHOLE disk in one N, literal whole-domain endpoints, TOTAL regular homotopy, common zero germ and SAME G/H ALL-B germ are genuine outputs.
- Measured receipt evidence/verification.json, identical verification.json. Official emptyfresh1/all19/0diag/std3safe; two real calibration proof terms passed.
- Fresh main evidence/objects/DiskPointCompression.olean, SHA d2095af309539125d751657c96ba2252487bd8909ba61df9c42cedb3a8501736. Environment evidence/environment.json; exact old source/physical-object pairs, loader and all-owned census are under evidence/.
- Historical old-source author/provisional status is not upgraded. ParameterBaseChange's distinct peer byte crossbinding and compat FlatSourceOpenTransport source identity are explicit.
- Scope: actual geometric restriction steps, not mapping-space/semisimplicial homotopy equivalence, formal disk restriction comparison, whole-H₂ lifting, S2/full B/Poincaré.
- Full REPORT and SEMANTIC_REVIEW plus initial observation/resolution are retained. FINAL_REVIEW_FREEZE.json seals all regular artifacts. Author32 frozen regular artifacts remain unchanged. This peer stops writing after freeze.
''')
files={}
for p in sorted(W.rglob('*')):
 if p.is_file() and not p.is_symlink() and p.name!='FINAL_REVIEW_FREEZE.json':files[str(p.relative_to(W))]={'sha256':sha(p),'bytes':p.stat().st_size}
assert not any(p.is_symlink() for p in W.rglob('*'))
final={'status':'INDEPENDENT_NONAUTHOR_FINAL_PASS_FROZEN','finished_utc':datetime.now(timezone.utc).isoformat(),'sources':v['sources'],'source_lines':260,'fresh_sources':1,'all_owned':19,'verification_sha256':sha(EV/'verification.json'),'author_final_freeze_sha256':sha(A/'FINAL_FREEZE.json'),'regular_file_count':len(files),'reviewer_is_source_author':False,'pre_review_observation_resolved_by_author_before_freeze':True,'root_or_opposite_acceptance_claimed':False,'files':files}
save(W/'FINAL_REVIEW_FREEZE.json',final)
print(json.dumps({'status':final['status'],'verification_sha256':sha(EV/'verification.json'),'final_sha256':sha(W/'FINAL_REVIEW_FREEZE.json'),'regular_files':len(files),'objects':str(EV/'objects'),'report_sha256':sha(W/'REPORT.md')},indent=2))
