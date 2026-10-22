#!/usr/bin/env python3
"""Selected, read-only receipt/source bindings. No Lean invocation or author writes."""
from pathlib import Path
import hashlib,json,re,subprocess,datetime
own=Path(__file__).resolve().parent
base=Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_prescribed_open_quotient')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
now=datetime.datetime.now(datetime.timezone.utc).isoformat()
author_commit='732ebd2f9966831c46ad07d34f6685c327832fa7'
final=json.loads((base/'FINAL_VERIFICATION.json').read_text())
modules=[]; warnings=0
search=json.loads((base/'environment/environment.json').read_text())['LEAN_PATH'].split(':')
for x in final['modules']:
 d=json.loads(Path(x['receipt']).read_text())
 committed=subprocess.check_output(['git','show',author_commit+':'+str(Path(x['source']).relative_to('/Users/zeng/Lean4D-worktrees/codex'))],cwd='/Users/zeng/Lean4D-worktrees/codex')
 assert committed==Path(x['source']).read_bytes(),('source differs from sealed author',x['module'])
 for k in ('source','object','receipt'):
  assert sha(x[k])==x[k+'_sha256'],(x['module'],k)
 assert d['exit_code']==0 and d['raw_exit_code']==0 and not d['watchdog_reason'] and not d['timed_out']
 assert d['source_sha256']==d['source_sha256_after']==sha(x['source'])==sha(d['source_snapshot'])
 assert sha(d['log_path'])==d['log_sha256']
 assert sha(d['environment_snapshot'])==d['environment_sha256']==d['environment_sha256_after']
 assert sha(base/'environment/build.py')==d['wrapper_sha256']
 assert 'lean-4.35.0-darwin_aarch64/bin/lean' in d['command'][0]
 resolved=next(Path(p)/(x['module']+'.olean') for p in search if (Path(p)/(x['module']+'.olean')).is_file())
 assert sha(resolved)==x['object_sha256']
 wc=len(re.findall(r'^.*?:\d+:\d+: warning:',Path(d['log_path']).read_text(),re.M));warnings+=wc
 modules.append(dict(x,accepted_warning_count=wc,first_resolution=str(resolved)))
raw=(base/'source/PrescribedQuotientRawConsumer.lean').read_text()
target=(base/'source/PrescribedQuotientTarget.lean').read_text()
frozen=subprocess.check_output(['git','show','cccbbc58b54fbfabc5714853ceea321c6ea99051:research/git_codex/actual_prescribed_quotient_next_spec/source/PrescribedQuotientTarget.lean'],cwd='/Users/zeng/Lean4D-worktrees/codex-desk')
assert frozen==(base/'source/PrescribedQuotientTarget.lean').read_bytes()
rhs=target.split('def sameHPrescribedOpenQuotientTarget : Prop :=\n',1)[1].split('\nend Poincare4D.ActualPrescribedQuotientNextSpec',1)[0].strip()
assert rhs==raw.split('theorem prescribed_open_quotient_expanded_raw_consumer :\n',1)[1].split(' := sameHPrescribedOpenQuotientTarget_holds',1)[0].strip()
old=(base/'references/PrescribedQuotientConsumer.lean.txt').read_text();new=(base/'source/PrescribedQuotientConsumer.lean').read_text()
a=old.index('theorem same_zero_disk_open_quotient_of_target');b=old.index(' := by',a)
sig=old[a:b].replace('same_zero_disk_open_quotient_of_target','same_zero_disk_open_quotient_consumer').replace('\n    (hquotient : sameHPrescribedOpenQuotientTarget)','')
a=new.index('theorem same_zero_disk_open_quotient_consumer');b=new.index(' := by',a)
assert sig==new[a:b] and 'hquotient' not in new
selected={'PrescribedGlobalCollisionMain','PrescribedPlumbingTarget','PrescribedThickeningTarget','NativeLocalInverse','LocalDiffeomorphRoom','ZeroDiskPacketCore'}
suppliers=[]
for x in json.loads((base/'DIRECT_SUPPLIER_PINS.json').read_text()):
 if x['module'] not in selected: continue
 for k in ('source','object','receipt'):assert sha(x[k])==x[k+'_sha256'],(x['module'],k)
 d=json.loads(Path(x['receipt']).read_text());assert d['exit_code']==0
 assert d['source_sha256']==x['source_sha256']
 resolved=next(Path(p)/(x['module']+'.olean') for p in search if (Path(p)/(x['module']+'.olean')).is_file())
 assert sha(resolved)==x['object_sha256']
 suppliers.append(dict(x,first_resolution=str(resolved)))
assert len(suppliers)==len(selected)
gate=next(x for x in modules if x['module']=='PrescribedQuotientAudit')
gd=json.loads(Path(gate['receipt']).read_text());log=Path(gd['log_path']).read_text()
assert 'PRESCRIBED_OPEN_QUOTIENT_FINAL_ALL_OWNED_PRIVATE_GENERATED_STD3_SAFETY_PASS' in log
assert 'PRESCRIBED_OPEN_QUOTIENT_FINAL_EXACT_RAW_OPEN_IMAGE_FRONTIER_SAME_Z_PASS' in log
counts={k:int(v) for k,v in re.findall(r'^MODULE\t([^\t]+)\t(\d+)$',log,re.M)}
assert set(counts)=={x['module'] for x in modules}
assert sum(counts.values())==19
rows=[l.split('\t') for l in log.splitlines() if l.startswith('AUDIT\t')]
assert len(rows)==18 and sum(r[4]=='true' for r in rows)==4 and not any(r[3]=='true' for r in rows)
for p in sorted((base/'build').glob('*.json')):
 d=json.loads(p.read_text());assert sha(d['source_snapshot'])==d['source_sha256']==d['source_sha256_after']
 assert sha(d['log_path'])==d['log_sha256']
assert final['receipts']==9 and final['successful_attempts']==8 and final['failed_attempts']==1
pids=[p for p in [54849,54851,54853] if subprocess.run(['ps','-p',str(p)],capture_output=True).returncode==0]
assert not pids,('original writer is still live',pids)
pins={'pinned_at':now,'scope':str(base),'author_commit':author_commit,'owned_modules':modules,'selected_direct_suppliers':suppliers,
 'final_verification':{'path':str(base/'FINAL_VERIFICATION.json'),'sha256':sha(base/'FINAL_VERIFICATION.json')},
 'target_freeze':{'path':str(base/'TARGET_FREEZE.json'),'sha256':sha(base/'TARGET_FREEZE.json')},
 'frozen_spec_commit':'cccbbc58b54fbfabc5714853ceea321c6ea99051','original_assembly_commit':'3e75e436fa58be9d234a82d2be260f919646261b'}
(own/'SOURCE_PINS.json').write_text(json.dumps(pins,indent=2)+'\n')
result={'verdict':'PASS','scope':'Exact unchanged original prescribed open nonlinear quotient target and expanded raw/SAME-Z consumers','reviewed_at':now,
 'author_scope':str(base),'author_contract':'4ffbc621d2a12e4cdd7b235580c7601426f86462',
 'author_commit':author_commit,'author_commit_status':'Host-sealed commit; all eight current sources also byte-matched to this exact Git snapshot after original writer exited',
 'writer_check':{'absent_pids':[54849,54851,54853],'no_writer_stopped_by_reviewer':True},
 'independence':{'implementation_independent':True,'entire_dependency_proof_independent':False,
  'prior_involvement':['Upstream zero-disk packet author','Global-collision successor specification','Separate incoming-meridian route'],
  'current_quotient_proof_authorship':False},
 'checks':{'frozen_target_byte_equal':True,'raw_signature_exact':True,'same_z_signature_only_removes_quotient_premise':True,
 'actual_EqvGen_not_H_kernel_definition':True,'same_H_u_d_X':True,'open_entire_parameter_product_and_actual_image':True,
 'actual_homeomorphism_with_arbitrary_representative_inverse':True,'zero_section_and_whole_frontier_retained':True,
 'native_interior_required_only_on_original_compact_S':True,'no_global_Boundaryless_or_new_success_premise':True},
 'verification':{'method':'Selected source reading and existing official435 receipt/object/source/log bindings; no Lean rerun',
 'all_owned_declarations_including_audit':19,'mathematical_modules':7,'audit_modules':1,'internal_generated':4,'private':0,
 'accepted_warnings':warnings,'attempts':9,'successful_attempts':8,'preserved_failures':1,
 'axiom_allowlist':['propext','Classical.choice','Quot.sound'],'owned_unsafe_partial_implementedBy_axiom_rejected_by_actual_gate':True,
 'no_dependency_rebuild':True,'source_pins':'SOURCE_PINS.json'},
 'limits':['Not a re-audit of all suppliers','Not standard signed-kink model equivalence','Not full physical attaching-pair parameterization','Not sphere-intersection removal/embedded disk/DET','Not Casson standardness/product or original Poincare proof'],
 'concrete_defects':[],'review_scope_git_commit_authorized':True}
assert warnings==0
(own/'REVIEW.json').write_text(json.dumps(result,indent=2)+'\n')
print('REVIEW PASS; selected owned modules',len(modules),'suppliers',len(suppliers),'all19; no writer; warnings',warnings)
