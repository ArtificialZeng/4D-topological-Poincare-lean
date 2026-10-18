"""After successful real Lake build, audit its actual native objects, not overlay."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, subprocess, time

EV=Path(__file__).resolve().parent;ROOT=EV.parent.parents[3];FORMAL=ROOT/'stable435/formal'
LAKE=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lake'
P=json.loads((EV/'promotion.json').read_text())
suffix='compatibility' if (EV/'lake-build-compatibility.json').exists() else 'initial'
build=json.loads((EV/('lake-build-'+suffix+'.json')).read_text());assert build['exit_code']==0
old=json.loads((EV/'old-canonical-hashes.json').read_text())
research=json.loads((EV/'research-input-hashes.json').read_text())
mods={x['module'] for x in P['sources']};compat=set(P['compatibility_prerequisites'])
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
src=(EV/'AllCanonicalDeclarations.lean').read_text()
src=src.replace('  let allowed : Array Name :=',
    '  let compat : Array Name := #['+', '.join('`'+m for m in sorted(compat))+']\n  let allowed : Array Name :=')
src=src.replace('if m.toString.startsWith "Poincare4D." then',
                'if m.toString.startsWith "Poincare4D." || compat.contains m then')
src+='\nopen Lean Elab Command in\nrun_cmd do\n  liftIO <| IO.println s!"ENV\\t{← IO.getEnv \"LEAN_PATH\"}"\n'
audit=EV/'AllDefaultDeclarations.lean';audit.write_text(src)
env=os.environ.copy()
for k in ['LEAN_PATH','LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(k,None)
env['PATH']=str(LAKE.parent)+':'+env.get('PATH','')
cmd=[str(LAKE),'env','lean','-DmaxHeartbeats=8000000','--root='+str(EV),str(audit)]
st=time.monotonic();r=subprocess.run(cmd,cwd=FORMAL,env=env,capture_output=True,text=True)
log=r.stdout+r.stderr;(EV/'default-native-audit.log').write_text(log)
assert r.returncode==0,log
assert 'warning:' not in log
loaded={l.split('\t')[1]:l.split('\t')[2] for l in log.splitlines() if l.startswith('LOAD\t')}
actualenv=[l for l in log.splitlines() if l.startswith('ENV\t')];assert len(actualenv)==1
assert '/research/' not in actualenv[0]
for m in mods|compat|{'Poincare4D'}:
    base=FORMAL/'.lake/build/lib/lean' if m not in compat else ROOT/'stable435/differential-geometry/.lake/build/lib/lean'
    q=base/Path(*m.split('.')).with_suffix('.olean')
    assert Path(loaded[m]).resolve()==q.resolve(),(m,loaded[m],q)
    assert not q.is_symlink(),('No copied overlay object is allowed',q)
decl=[]
for l in log.splitlines():
    if l.startswith('DECL\t'):
        _,m,n,i,pr,ax=l.split('\t')
        decl.append(dict(module=m,name=n,internal=i=='true',private=pr=='true',
                         axioms=[a.strip() for a in ax.strip('[]').split(',') if a.strip()]))
canon=[d for d in decl if d['module'].startswith('Poincare4D.')]
olddecl=json.loads((EV/'compiled-declarations.json').read_text())
assert {d['name']:sorted(d['axioms']) for d in canon}=={d['name']:sorted(d['axioms']) for d in olddecl}
assert all(sha(ROOT/p)==h for p,h in old.items())
assert all(sha(ROOT/p)==h for p,h in research.items())
assert all(sha(ROOT/x['promoted'])==x['promoted_sha256'] for x in P['sources'])
objects={}
for m in sorted(mods|compat|{'Poincare4D'}):
    q=Path(loaded[m]);family=set([q]+list(q.parent.glob(q.name+'.*'))+list(q.parent.glob(q.stem+'.ir*'))+list(q.parent.glob(q.stem+'.ilean')))
    objects[m]={str(p):sha(p) for p in sorted(family) if p.is_file()}
save=lambda n,v:(EV/n).write_text(json.dumps(v,indent=2)+'\n')
save('default-native-loader.json',loaded);save('default-native-compiled-declarations.json',decl)
save('default-native-object-hashes.json',objects)
v=dict(**{'pass':True},recorded_utc=datetime.now(timezone.utc).isoformat(),command=cmd,
       exit_code=r.returncode,seconds=time.monotonic()-st,actual_environment=actualenv[0],
       actual_loader_count=len(loaded),all_canonical_compiled_count=len(canon),
       compatibility_compiled_count=sum(d['module'] in compat for d in decl),
       native_canonical_names_and_axioms_equal_fresh_overlay=True,
       axioms=sorted({a for d in decl for a in d['axioms']}),
       all_old_canonical_and_research_and_promoted_sources_unchanged=True,
       all_new_and_compat_native_objects_real_files_in_default_build=True,
       scope='Actual default Lake environment,108 new canonical/native source-built objects+3 source-built original-name compatibility modules; all691canonical and compatibility declarations/private/generated. No research object fallback.')
save('default-native-verification.json',v)
print('DEFAULT NATIVE PASS',len(canon),v['compatibility_compiled_count'],len(loaded),flush=True)
