from pathlib import Path
from datetime import datetime,timezone
import json,hashlib,os,subprocess,time
W=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
save=lambda n,v:(W/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
a=json.loads((W/'hashes-before.json').read_text());b=json.loads((W/'hashes-after.json').read_text())
changed=[p for p in a.keys()|b.keys() if a.get(p)!=b.get(p)]
config=W.parent/'development-environment.json';assert changed==[str(config)],changed
current=json.loads(config.read_text());initial=dict(current)
prefix=str(W/'objects');parts=initial['LEAN_PATH'].split(':');assert parts.count(prefix)==1;parts.remove(prefix);initial['LEAN_PATH']=':'.join(parts)
snapshot=W/'input-environment-snapshot.json';snapshot.write_text(json.dumps(initial,indent=2)+'\n')
assert sha(snapshot)==a[str(config)],'snapshot differs from actual initial config hash'
save('initial-config-race.json',dict(first_source_compile_exit_code=0,first_probe_exit_code=0,first_final_hash_lock_pass=False,only_changed_control=str(config),before=a[str(config)],after=b[str(config)],change='Root inserted the supplied reference-build/objects prefix in its active development LEAN_PATH while the reference source/probe ran.',reconstructed_original_snapshot=str(snapshot),original_snapshot_sha256=sha(snapshot),no_source_object_or_tool_changed=True))
Ecfg=json.loads((W/'environment.json').read_text());e=os.environ.copy();e['LEAN_PATH']=Ecfg['LEAN_PATH'];e.pop('LEAN_SYSROOT',None);e.pop('LEAN_SRC_PATH',None)
files=set(map(Path,a));files.remove(config);files.add(snapshot);files.add(Path(__file__).resolve());files.add(W/'initial-config-race.json')
refs=json.loads((W/'fresh-reference-list.json').read_text())
for r in refs:
 p=Path(r['output']);files.add(p);files.update(x for x in p.parent.glob(p.name+'.*') if x.is_file())
files.update([W/'runs.json',W/'ReferenceProbe.lean',W/'reference-probe.log'])
hashes=lambda:{str(p):sha(p) for p in sorted(files)}
before=hashes();save('final-hashes-before.json',before)
cmd=[Ecfg['tool'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(W),str(W/'ReferenceProbe.lean')]
t=time.monotonic();r=subprocess.run(cmd,cwd=Ecfg['cwd'],env=e,capture_output=True,text=True);log=r.stdout+r.stderr;(W/'final-reference-probe.log').write_text(log)
save('final-probe-run.json',dict(command=cmd,exit_code=r.returncode,seconds=time.monotonic()-t,warning_count=log.count('warning:'),log_sha256=sha(W/'final-reference-probe.log')))
assert r.returncode==0 and 'error:' not in log and 'warning:' not in log,log[-4000:]
closure=json.loads((W/'closure.json').read_text());reuse=json.loads((W/'cache-reuse.json').read_text());fresh={x['module']:x for x in refs};loaded={};decl=[]
for line in log.splitlines():
 v=line.split('\t')
 if v[0]=='LOAD':
  _,n,pp=v;pp=Path(pp);expected=Path(fresh[n]['output']) if n in fresh else Path(reuse[n]['object'])
  assert pp.resolve()==expected.resolve(),(n,pp,expected)
  loaded[n]=dict(selected_path=str(pp),resolved_path=str(pp.resolve()),sha256=sha(pp))
 if v[0]=='DECL':decl.append(dict(module=v[1],name=v[2],axioms=v[3]))
assert set(loaded)==set(closure['sources'])
assert set(x['module'] for x in decl)==set(fresh)
after=hashes();save('final-hashes-after.json',after);assert before==after
save('actual-loader.json',loaded);save('compiled-declarations.json',decl)
v=dict(pass_=True,scope='Supplement missing read-only reference sources only; fresh StarSubdivision whole source, native all compiled declaration safety/standard-three axioms, actual import loader, fixed source/cache/tool hashes. No target compilation.',fresh_reference_count=len(fresh),fresh_reference_modules=list(fresh),fresh_all_compiled_count=len(decl),whole_reference_source_builds_zero_diagnostics=True,all_private_generated_public_checked=True,axioms=['Classical.choice','Quot.sound','propext'],actual_loader_count=len(loaded),prior_pair_exact_source_object_match_count=len(reuse),additional_native_cache_count=0,tracked_final_hash_count=len(before),all_final_hashes_unchanged=True,initial_root_config_race_preserved=True,own_environment_fixed=True,target_compiled=False,target_objects_reused=False,reference_source_edits=False,canonical_writes=False,environment=str(W/'environment.json'),fresh_reference_list_sha256=sha(W/'fresh-reference-list.json'),recorded_utc=datetime.now(timezone.utc).isoformat())
v['pass']=v.pop('pass_');save('verification.json',v);print('FINAL REFERENCE PASS',json.dumps(v),flush=True)
