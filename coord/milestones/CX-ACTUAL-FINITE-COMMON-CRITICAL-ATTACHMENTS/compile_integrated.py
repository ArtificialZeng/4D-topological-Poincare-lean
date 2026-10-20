"""Fresh scoped integration build: sixteen exact integrated mathematical sources."""
import datetime,hashlib,json,os,re,subprocess,time
from pathlib import Path
I=Path(__file__).resolve().parents[3];M=Path(__file__).resolve().parent;B=M/'integration-build';O=B/'objects'
B.mkdir(exist_ok=True);O.mkdir(exist_ok=False)
two=I/'research/git_codex/actual_two_common_critical_attachments';supplier=I/'research/git_codex/actual_native_regular_slab_products';finite=I/'research/git_codex/actual_finite_common_critical_attachments';pairs=finite
source_groups=[
 ('47bc746a059cd2f57b1ff3d2a1489db330442332',two,['TwoCommonCriticalModel','TwoCommonCriticalTraces','TwoCommonCriticalDeep','AllStrataRegularGap','ActualTwoCommonCriticalAttachments']),
 ('202f637e58ebd3d5ef42d7a046fcfe36c4e0fd24',supplier,['ActualStaticSlabField','ActualNativeSlabProductsSupplier']),
 ('e3b61b69e07261c7f4657417fea35a66a0fe700c',finite/'ordering',['AllCommonValueOrder','AllCommonValueBuffers']),
 ('e3b61b69e07261c7f4657417fea35a66a0fe700c',finite,['CommonRealizedStage','CommonCrossingProducer','CommonStageAttachment','CommonFiniteSequence','CommonFiniteIteration']),
 ('2a07cc9797cebe20410a75bd682e8b3540fbb8a6',finite,['CommonFiniteGapGeometry','ActualCommonFiniteData'])]
e=json.loads((pairs/'environment.json').read_text());own=['/actual_two_common_critical_attachments/','/actual_native_regular_slab_products/','/actual_finite_common_critical_attachments/','/actual_finite_common_critical_attachments_peer/','/controlled_deep_pair_scale/objects','/controlled_all_strata_attachment/objects','/controlled_all_strata_attachment_peer/objects']
prior=I/'coord/milestones/CX-ACTUAL-RELATIVE-ALL-CELL-ATTACHMENT/integration-build/objects'
assert (prior/'ActualRelativeAllCellAttachment.olean').is_file()
prefixes=[str(O),str(prior)]+[p for p in e['LEAN_PATH'].split(':') if not any(part in p for part in own)]
env=dict(os.environ,LEAN_PATH=':'.join(prefixes));records=[]
sha=lambda data:hashlib.sha256(data).hexdigest()
def compile_one(source,root,name,author=None):
 data=source.read_bytes();relative=source.relative_to(I).as_posix()
 if author:
  exact=subprocess.check_output(['git','show',author+':'+relative],cwd=I);assert data==exact,relative
  assert subprocess.check_output(['git','show','HEAD:'+relative],cwd=I)==data
 cmd=[e['lean'],'--root='+str(root),str(source),'-o',str(O/(name+'.olean'))]
 start=time.monotonic();p=subprocess.run(cmd,cwd=I,env=env,capture_output=True,text=True);out=p.stdout+p.stderr
 log=B/(name+'.txt');log.write_text(out)
 row={'module':name,'source':relative,'source_sha256':sha(data),'original_source_commit':author,'command':cmd,'cwd':str(I),'exit_code':p.returncode,'seconds':time.monotonic()-start,'log':log.relative_to(I).as_posix(),'log_sha256':sha(log.read_bytes()),'warnings':len(re.findall(r'\bwarning:',out)),'source_unchanged_after':source.read_bytes()==data}
 (B/(name+'.json')).write_text(json.dumps(row,indent=2)+'\n');records.append(row)
 print(name,'exit',p.returncode,'warnings',row['warnings'],flush=True)
 assert p.returncode==0 and row['warnings']==0 and row['source_unchanged_after'],out[:5000]
 return out
for author,directory,names in source_groups:
 for name in names:compile_one(directory/(name+'.lean'),directory,name,author)
audit=(pairs/'Audit.lean').read_text();start=audit.index('  let targets : Array Name :=');stop=audit.index('  let allowed : Array Name :=',start)
allnames=[n for _,_,names in source_groups for n in names]
audit=audit[:start]+'  let targets : Array Name := #['+', '.join('`'+n for n in allnames)+']\n'+audit[stop:]
audit=audit.replace('if count < 100 then','if count != 255 then')
auditfile=M/'IntegratedFiniteAttachmentAudit.lean';auditfile.write_text(audit)
out=compile_one(auditfile,M,'IntegratedFiniteAttachmentAudit');count=int(re.search(r'COUNT\s+(\d+)',out).group(1));assert count==255
receipt={'level':'L2','status':'PASS_SCOPED_INTEGRATED_SOURCE_BUILD','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'integrated_head_at_start':subprocess.check_output(['git','rev-parse','HEAD'],cwd=I,text=True).strip(),'compiler':subprocess.check_output([e['lean'],'--version'],text=True).strip(),'mathlib_pin':'56a005855ea17e0b0958f73ec801ae140b0a1679','original_proof_commits':[g[0] for g in source_groups],'independent_peer_commit':'9dfb756f70dd6f058d42082d0488df711a56eb86','own_author_object_banks_excluded':own,'own_fresh_objects':str(O),'mathematical_source_count':16,'all_owned_declaration_count':count,'allowed_transitive_axioms':['propext','Classical.choice','Quot.sound'],'all_owned_standard_axioms_only':True,'owned_axiom_unsafe_partial_implementedBy_rejected':True,'inherited_dependency_objects_reused':True,'full_canonical_main_build':False,'human_expert_semantic_confirmation':False,'full_original_theorem_proved':False,'scope':'Actual original F, all three strata and every distinct critical value in a finite regular-endpoint slab; actual regular products supplied internally; literal recursively accumulated endpoint provenance; existential finite depth only, not proper countable gluing or cancellation.','records':records}
(B/'environment.json').write_text(json.dumps({'lean':e['lean'],'LEAN_PATH':env['LEAN_PATH'],'inherited_environment_source':str(pairs/'environment.json')},indent=2)+'\n')
(B/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n');print('SCOPED_PASS',count,flush=True)
