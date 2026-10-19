from pathlib import Path
from datetime import datetime,timezone
import json,hashlib
F=Path(__file__).resolve().parent;W=F.parent;C=W.parent;E=F/'evidence'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
read=lambda p:json.loads(Path(p).read_text())
write=lambda p,x:p.write_text(json.dumps(x,indent=2)+'\n')
v=read(E/'verification.json');assert v['status']=='AUTHOR_WHOLE_ORIGINAL_HOLES_FRESH8_STRICT_STD3_PASS'
controls=read(E/'hashes-before.json');assert controls==read(E/'hashes-after.json')
for p,h in controls.items():assert sha(p)==h
for p,h in read(E/'fresh-native-before-audit.json').items():assert sha(p)==h
assert sha(W/'SOURCE_FREEZE.json')=='e9eca20e631d215fc1419f305a5793a032a36d8e744a382fc3d536f2e649875a'
assert sha(W/'DEVELOPMENT_FREEZE.json')=='525c031e99b4e31cb22aed64a43cf09183c7ec7af3ab626f6ee4451ed915b504'
extra={
 C/'radial_joint_reference_disposition_peer/FINAL_REVIEW_FREEZE.json':'20fcdbd6e891e0979c0f55ac46ae3b67877ad74584193b3232341244d5e9c79e',
 C/'radial_joint_reference_root_disposition/ROOT_DISPOSITION.json':'840f46b88fd2d29c376682e86f4b61606dbd13cf67adebcab2fccce0ab95c6b7',
 C/'ds016_pushoff_conjugation_peer/FINAL_REVIEW_FREEZE.json':'006a9e6aeb45804d7a8a85fadef3c7de53e3be848917238ebc15b4fa6e4cb3df',
}
for p,h in extra.items():assert sha(p)==h
write(F/'FINAL_INPUT_POSTCHECK.json',{'status':'PASS','actual_at':datetime.now(timezone.utc).isoformat(),'controlled_hashes':len(controls),'fresh_native_files':len(read(E/'fresh-native-before-audit.json')),'all_current_source_main_native_hashes_match_before_after':True,'supplementary_receipt_hashes':{str(p):h for p,h in extra.items()},'no_recompile_needed_for_receipt_anchor':True,'old_SOURCE_FREEZE_and_DEVELOPMENT_FREEZE_unchanged':True})
(F/'REPORT.md').write_text('''# Whole original holes push-off: author formal gate

Status: AUTHOR FRESH8 / OWNED66 STRICT STD3 PASS. The three new mathematical sources are frozen and await a separate nonauthor review (DS021); this author gate is not that review or integration acceptance.

The actual terminal is `WholeOriginalHolesPushOff.exists_whole_original_holes_pushoff`. Its inputs are the original open embedding `u : E4 → M`, positive bounded-end radius R, the original puncture coordinates q, and the SAME original partial charts c with whole closed radius-two balls in their sources and disjoint, locally finite carrier images. Each c_i(0) must equal the original puncture point map applied to q_i. M is T2 and the index type is countable. The target produces a genuinely jointly continuous Ψ, initially identity, each time slice an open embedding, whose endpoint range avoids the union of the SAME c_i images of the whole closed unit ball.

No fitted anchored family, compressing homeomorphism, point-move, width, whole-hole inclusion, or desired isotopy is supplied. Source one proves center injectivity and local finiteness from the actual original carriers, then pulls those properties to the original q coordinates. Source two invokes the already constructed original-center anchored-family producer and the separately reviewed whole-ball compression producer, obtaining an actual G that fits each entire original closed unit ball into its anchored disk, fixes each original center, preserves each original carrier, and fixes the complement of the carrier union. Source three uses the actual p309 global isotopy on the produced family and DeepSeek DS016 conjugation G⁻¹ Ψ G. The endpoint avoidance is transferred back to the original whole holes, not to new chosen holes or merely their centers.

This remains the bounded-end consumer. It does not remove the original u/q/R hypotheses, prove arbitrary-original-center normalization, identify this with a general full-hole theorem, or prove S2. DS018 normalization and subsequent consumers remain separate work. Original source/proof ownership is preserved: this scope authors only its three sources; the two reference sources, earlier whole-hole sources, root original-center family, and DS016 retain their original authors.

The exact official Lean 4.35.0 executable and source hashes were pinned before compilation. A newly created alias namespace had all eight fresh module slots absent and contained only hash-bound readonly old families. Eight complete sources compiled with zero stdout/stderr: RadialCompression (12 owned), CompactSupportExtension (10), LocalOriginalBallCompression (5), OriginalHoleFamilyCompression (3), verbatim PushOffConjugation (27), OriginalHoleCenterConfiguration (7), OriginalHoleFamilyFitting (1), and WholeOriginalHolesPushOff (1). The new three contribute nine declarations (seven public and two generated internal). All 66 fresh declarations, including private/generated constants, passed strict no-own-axiom/unsafe/partial/implemented_by checks and `collectAxioms` was a subset of propext, Classical.choice, Quot.sound. Native stored-module and module-index enumeration agreed exactly. A separately written literal terminal-type consumer compiled in the same audit reader.

Actual loader: 5633 modules = 5625 readonly inherited modules + eight fresh modules. There were 39608 fixed controlled hashes, 33671 old native-family files, and a complete source/main/native-family binding for each selected module; all before/after hashes and alias targets matched. No development or author target object fallback was used. Root original-family peer objects (two sources) were reused by exact source/main/native identity; they were not rebuilt or reassessed here. The four older whole-hole prerequisites were recompiled against the joint bank rather than mixing their prior different-version objects.

The joint bank's historical strict FAIL9 is preserved. Only the exact reference entries and binaries authorized in ROOT_DISPOSITION.json (SHA840f46b8…95c6b7) are reused; no wildcard exception or claim that the old library is uniformly strict-safe is made. Every one of the eight freshly compiled modules is strict-safe without an exception. DS016 source25c5cd3f…81dc32 is the root-preserved exact proof and is separately locked to its nonauthor peer FINAL006a9e6a…cb3df. No inherited proof closure was counted as newly written or freshly reaudited.

The original SOURCE_FREEZE.json, DEVELOPMENT_FREEZE.json and all 34 frozen development artifacts remain byte-identical. Their older pending status remains historical; these new formal files add the subsequent result rather than relabeling old evidence. No author proof edit, Git mutation, shared cache mutation, registry operation, model call or GUI action occurred in this gate.
''')
(F/'HANDOFF.md').write_text('''# Formal handoff for DS021 / root

Use `formal_01/evidence/objects` as the single complete alias namespace. It contains exactly eight fresh module families plus readonly links to the exact selected old native families. Do not import development objects. The new mathematical targets are the last three entries of `formal_01/INPUTS.json` / `evidence/source-order.json`.

`evidence/fresh-source-object-pairs.json` binds every actual fresh source, object and native companion; `actual-source-object-pairs.json` includes the exact 5625 old pairs. `actual-loader.json`, `namespace-aliases.json`, `native-family-bindings.json` and the before/after hashes bind actual selections. `runs.json` and raw logs record every whole-source invocation and the all-owned reader. `verification.json` is the formal author result, not a nonauthor or integration receipt.

For a new independent fresh3, reuse the five formally rebuilt prerequisites and the old hash-bound closure from this formal bank, while excluding the three target objects. Alternatively fresh all eight in a new isolated prefix. Keep old reference9 disposition and author roles explicit. Parent has assigned DS021 independent review; do not count the author census as that review.

Terminal source SHA7761208b…27e42 preserves the exact original whole closed unit holes. No supplied A/G/Ψ or desired compatibility is a terminal input. Assumptions retain bounded original end coordinates; not a global S2 result.
''')
files={str(p.relative_to(F)):{'sha256':sha(p),'bytes':p.stat().st_size} for p in sorted(F.rglob('*')) if p.is_file() and not p.is_symlink() and p.name!='FINAL_FREEZE.json'}
write(F/'FINAL_FREEZE.json',{'status':'AUTHOR_FORMAL_FRESH8_ALL66_STRICT_STD3_PASS_NEW3_PEER_PENDING','verification_sha256':sha(E/'verification.json'),'regular_files':len(files),'files':files,'linked_old_files_manifest':'evidence/namespace-aliases.json','old_frozen_development_unchanged':True,'historical_reference9_strict_FAIL_preserved':True})
write(W/'AUTHOR_FINAL.json',{'status':'AUTHOR_FORMAL_COMPLETE_NONAUTHOR_NEW3_PENDING','at':datetime.now(timezone.utc).isoformat(),'formal_directory':str(F),'formal_environment':str(E/'environment.json'),'formal_object_prefix':str(E/'objects'),'formal_verification':str(E/'verification.json'),'formal_verification_sha256':sha(E/'verification.json'),'formal_freeze':str(F/'FINAL_FREEZE.json'),'formal_freeze_sha256':sha(F/'FINAL_FREEZE.json'),'source_freeze_sha256':sha(W/'SOURCE_FREEZE.json'),'development_freeze_sha256':sha(W/'DEVELOPMENT_FREEZE.json'),'new_scope_sources':3,'new_scope_owned':9,'fresh_total_sources':8,'fresh_total_owned':66,'all_private_generated_included':True,'all8_strict_std3_zero_diagnostics':True,'old_reference9_exact_root_disposition':str(C/'radial_joint_reference_root_disposition/ROOT_DISPOSITION.json'),'historical_reference9_strict_FAIL_preserved':True,'DS016_exact_peer_final':str(C/'ds016_pushoff_conjugation_peer/FINAL_REVIEW_FREEZE.json'),'DS021_review_not_claimed':True,'integration_acceptance_not_claimed':True,'no_git_or_shared_state_changes':True})
allfiles={'AUTHOR_FINAL.json':{'sha256':sha(W/'AUTHOR_FINAL.json'),'bytes':(W/'AUTHOR_FINAL.json').stat().st_size},'SOURCE_FREEZE.json':{'sha256':sha(W/'SOURCE_FREEZE.json'),'bytes':(W/'SOURCE_FREEZE.json').stat().st_size},'DEVELOPMENT_FREEZE.json':{'sha256':sha(W/'DEVELOPMENT_FREEZE.json'),'bytes':(W/'DEVELOPMENT_FREEZE.json').stat().st_size}}
for r in read(W/'SOURCE_FREEZE.json')['sources'].values():
 p=Path(r['source']);allfiles[p.name]={'sha256':sha(p),'bytes':p.stat().st_size}
for p in sorted(F.rglob('*')):
 if p.is_file() and not p.is_symlink():allfiles[str(p.relative_to(W))]={'sha256':sha(p),'bytes':p.stat().st_size}
write(W/'AUTHOR_FINAL_FREEZE.json',{'status':'AUTHOR_FORMAL_FROZEN_NEW3_NONAUTHOR_REVIEW_PENDING','regular_files':len(allfiles),'files':allfiles,'formal_freeze_sha256':sha(F/'FINAL_FREEZE.json'),'do_not_modify_old_frozen_files':True})
for n in ['formal_01/evidence/verification.json','formal_01/evidence/environment.json','formal_01/FINAL_FREEZE.json','AUTHOR_FINAL.json','AUTHOR_FINAL_FREEZE.json']:print(n,sha(W/n))
