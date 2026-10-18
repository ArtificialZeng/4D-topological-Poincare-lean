from pathlib import Path
from collections import Counter,deque
import json,hashlib,subprocess,time,os
W=Path(__file__).resolve().parent;P=W.parent/'puncture_centered_tube_peer';R=W.parent/'ds006_inherited_rebuild';T=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean')
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(n,v):(W/n).write_text(json.dumps(v,indent=2)+'\n')
controls={}
def pin(p,h=None):
 p=Path(p);a=sha(p);assert h is None or a==h,('HASH_DRIFT',str(p),h,a);controls[str(p.resolve())]=a;return a
pin(P/'FINAL_REVIEW_FREEZE.json','204f5ba04920e9804ea8c462e939c6784ab087b4d3e258c3381ef00dfc31907b')
pin(R/'FINAL_FREEZE.json','572a9eae38ffd51c1b42d1a8df59b30c02b46e1994b6819ef6b16085a75ff71e')
for f in [P/'evidence/actual-loader.json',P/'evidence/inherited-source-object-pairs.json',P/'evidence/fresh-source-object-pairs.json',R/'evidence/fresh-source-object-pairs.json',W/'HeaderScan.lean',Path(__file__),T]:pin(f)
loaded=read(P/'evidence/actual-loader.json');pairs=read(P/'evidence/inherited-source-object-pairs.json');pairs.update(read(P/'evidence/fresh-source-object-pairs.json'));fresh=read(R/'evidence/fresh-source-object-pairs.json');assert len(loaded)==6376 and set(loaded)==set(pairs) and len(fresh)==277
for m,p in loaded.items():
 row=pairs[m];assert Path(p).resolve()==Path(row['physical_object']).resolve(),('SELECTED_MISMATCH',m);pin(p,row['object_sha256'])
(W/'all-old-native-input.tsv').write_text(''.join(m+'\t-\t'+p+'\n' for m,p in loaded.items()))
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','LANG','LC_ALL','TZ'}}
def scan(label,input):
 cmd=[str(T),'--run',str(W/'HeaderScan.lean'),str(W/input)];start=time.monotonic()
 with (W/(label+'.log')).open('wb')as out:r=subprocess.run(cmd,cwd=W,env=env,stdout=out,stderr=subprocess.STDOUT,timeout=300)
 save(label+'-run.json',{'purpose':'Read-only direct import inspection, not mathematical source build','command':cmd,'exit_code':r.returncode,'seconds':time.monotonic()-start,'log_sha256':sha(W/(label+'.log'))});assert r.returncode==0,('HEADER_SCAN_FAILED',label)
 lines=(W/(label+'.log')).read_text().splitlines();modules={};native={};source={}
 for s in lines:
  v=s.split('\t')
  if v[0]=='MODULE':assert v[1]not in modules;modules[v[1]]=int(v[2]);native.setdefault(v[1],[])
  elif v[0]in{'SOURCE','NATIVE'}:
   assert len(v)==6;(source if v[0]=='SOURCE'else native).setdefault(v[1],[]).append({'module':v[2],'isMeta':v[3]=='true','isExported':v[4]=='true','importAll':v[5]=='true'})
  elif s.strip():raise AssertionError(('UNEXPECTED_HEADER_OUTPUT',s))
 assert all(len(native[m])==c for m,c in modules.items());return modules,native,source
modules,headers,_=scan('all-old-native','all-old-native-input.tsv');assert set(modules)==set(loaded)
graph={m:[x['module']for x in deps]for m,deps in headers.items()};missing={m:[d for d in deps if d not in graph]for m,deps in graph.items()if any(d not in graph for d in deps)};assert not missing,missing
reverse={m:[]for m in graph}
for m,deps in graph.items():
 for d in deps:reverse[d].append(m)
def closure(roots,g):
 seen=set(roots);q=deque(roots)
 while q:
  for n in g[q.popleft()]:
   if n not in seen:seen.add(n);q.append(n)
 return seen
terminal='PunctureCenteredTube';anc=closure([terminal],graph);changed=set(fresh);assert changed<=set(loaded);rev=closure(changed,reverse);affected=rev&anc;downstream=affected-changed
# Full dependency-first order; retain native header order for a deterministic trace.
order=[];temp=set();done=set()
def visit(m):
 if m in done:return
 assert m not in temp,('CYCLE',m);temp.add(m)
 for d in graph[m]:visit(d)
 temp.remove(m);done.add(m);order.append(m)
for m in loaded:visit(m)
order=[m for m in order if m in affected];neworder=[m for m in order if m in downstream]
rows={}
for m in affected:
 row=pairs[m];src=Path(row['source']);pin(src,row['source_sha256']);p=Path(*m.split('.')).with_suffix('.lean');sp=src.parts
 assert tuple(sp[-len(p.parts):])==p.parts,('SOURCE_MODULE_IDENTITY',m,str(src))
 root=src.parents[len(p.parts)-1];out=W/'source-snapshots'/p;out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(src.read_bytes())
 rows[m]={k:row[k]for k in ['source','source_sha256','physical_object','object_sha256']};rows[m].update({'selected_old_object':loaded[m],'source_snapshot':str(out.relative_to(W)),'compile_root':str(root),'role':'FRESH277_ALREADY_BUILT_STRICT_FAIL_DISPOSITION_PENDING'if m in changed else 'AFFECTED_RECOMPILE_CANDIDATE','origin':row.get('origin','PRIOR_CENTERED_PEER_TARGET'),'prior_receipt':row.get('prior_receipt',str(P/'FINAL_REVIEW_FREEZE.json')),'direct_imports':headers[m],'affected_imports':[d for d in graph[m]if d in affected],'external_unchanged_imports':[d for d in graph[m]if d not in affected]})
 if m in changed:
  assert fresh[m]['source_sha256']==row['source_sha256'];pin(fresh[m]['source'],fresh[m]['source_sha256']);pin(fresh[m]['physical_object'],fresh[m]['object_sha256']);rows[m]['new_reference_binding']={k:fresh[m][k]for k in ['source','source_sha256','physical_object','object_sha256']}
(W/'affected-source-input.tsv').write_text(''.join(m+'\t'+rows[m]['source']+'\t'+loaded[m]+'\n'for m in order));am,ah,sourceheaders=scan('affected-source-native','affected-source-input.tsv');assert set(am)==affected
comparison={m:{'equal':sourceheaders.get(m,[])==headers[m],'source':sourceheaders.get(m,[]),'native':headers[m]}for m in order};source_mismatches={m:c for m,c in comparison.items()if not c['equal']}
external=set(d for m in affected for d in graph[m]if d not in affected)
externalbindings={m:{k:pairs[m][k]for k in ['source','source_sha256','physical_object','object_sha256']}for m in sorted(external)}
for m,row in externalbindings.items():pin(row['source'],row['source_sha256'])
for p,h in controls.items():assert sha(p)==h,('DRIFT_AFTER_ANALYSIS',p)
save('all-old-native-direct-imports.json',headers);save('affected-source-native-comparison.json',comparison);save('affected-source-bindings.json',rows);save('external-unchanged-direct-bindings.json',externalbindings);save('recompile-topological-order.json',neworder);save('affected-topological-order.json',order);save('hashes-before-after.json',controls)
summary={'status':'IMPACT_ANALYSIS_ONLY_NO_BUILD_AUTHORIZED','old_centered_actual_loader':len(loaded),'all_old_main_objects_hash_matched':True,'native_direct_imports_missing_from_old_loader':missing,'public_theorem_targets':['Poincare4D.PunctureCenteredTube.exists_centered_puncture_chart','Poincare4D.PunctureCenteredTube.exists_original_point_omission','Poincare4D.PunctureCenteredTube.exists_original_neighborhood_omission'],'common_owner_module':terminal,'terminal_native_ancestor_modules':len(anc),'fresh_reference_modules':len(changed),'affected_including_fresh277':len(affected),'affected_to_recompile_after_reusing_fresh277':len(downstream),'fresh277_outside_terminal_ancestors':sorted(changed-anc),'reverse_affected_auditor_only_not_terminal':sorted(rev-anc),'external_unchanged_direct_inputs':len(external),'affected_current_source_native_header_mismatches':list(source_mismatches),'affected_source_main_rows_with_existing_evidence':len(rows),'source_snapshots_created':len(rows),'downstream_by_origin':dict(Counter(rows[m]['origin']for m in downstream)),'downstream_order':neworder,'all_controlled_input_hashes_fixed':True,'controlled_input_hashes':len(controls),'new_mathematical_source_builds':0,'git_mutations':False,'old_receipts_reclassified':False}
save('impact-summary.json',summary);print(json.dumps(summary,indent=2),flush=True)
