"""Fresh scoped integration build: ten exact integrated mathematical sources."""
import datetime,hashlib,json,os,re,subprocess,time
from pathlib import Path
I=Path(__file__).resolve().parents[3];M=Path(__file__).resolve().parent;B=M/'integration-build';O=B/'objects'
B.mkdir(exist_ok=True);O.mkdir(exist_ok=False)
scales=I/'research/git_codex/controlled_deep_pair_scale';pairs=I/'research/git_codex/controlled_all_strata_attachment'
source_groups=[('bf7b597f2db6b4f04d95b4841b375d5b8e395cf7',scales,['ControlledCompactScales','ControlledEndModelPair','ControlledNativeEndPair','ControlledGlobalDeepPair']),('e6efa5b27c65d39e3b026e10366aa2b38e5e4e75',pairs,['ControlledInteriorFace','ControlledInteriorLiteralPair','ControlledEndSeams','ControlledAllLocalPairs','ControlledAllPasting','ActualRelativeAllCellAttachment'])]
e=json.loads((pairs/'environment.json').read_text());own=['/controlled_deep_pair_scale/objects','/controlled_all_strata_attachment/objects','/controlled_all_strata_attachment_peer/objects']
prefixes=[str(O)]+[p for p in e['LEAN_PATH'].split(':') if not any(part in p for part in own)]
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
audit=audit.replace('if count < 35 then','if count != 129 then')
auditfile=M/'IntegratedRelativeAttachmentAudit.lean';auditfile.write_text(audit)
out=compile_one(auditfile,M,'IntegratedRelativeAttachmentAudit');count=int(re.search(r'COUNT\s+(\d+)',out).group(1));assert count==129
receipt={'level':'L2','status':'PASS_SCOPED_INTEGRATED_SOURCE_BUILD','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'integrated_head_at_start':subprocess.check_output(['git','rev-parse','HEAD'],cwd=I,text=True).strip(),'compiler':subprocess.check_output([e['lean'],'--version'],text=True).strip(),'mathlib_pin':'56a005855ea17e0b0958f73ec801ae140b0a1679','original_proof_commits':[g[0] for g in source_groups],'independent_peer_commit':'f6e8161ee2b27bbbc5bdb6a0fbb580c9f86b2d85','own_author_object_banks_excluded':own,'own_fresh_objects':str(O),'mathematical_source_count':10,'all_owned_declaration_count':count,'allowed_transitive_axioms':['propext','Classical.choice','Quot.sound'],'all_owned_standard_axioms_only':True,'owned_axiom_unsafe_partial_implementedBy_rejected':True,'inherited_dependency_objects_reused':True,'full_canonical_main_build':False,'human_expert_semantic_confirmation':False,'full_original_theorem_proved':False,'scope':'Same original F/A/W, entire original all3 closed-cell adjunction to actual upper sublevel, both directions deep-fixing and both original end traces; one common critical value only.','records':records}
(B/'environment.json').write_text(json.dumps({'lean':e['lean'],'LEAN_PATH':env['LEAN_PATH'],'inherited_environment_source':str(pairs/'environment.json')},indent=2)+'\n')
(B/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n');print('SCOPED_PASS',count,flush=True)
