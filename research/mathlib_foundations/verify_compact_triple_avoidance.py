"""Fresh Mathlib-only author checks on official 4.35 and 4.36-rc1."""
from pathlib import Path
import datetime, hashlib, json, os, re, subprocess
ROOT=Path(__file__).resolve().parents[2]; HERE=Path(__file__).resolve().parent
SOURCE=HERE/'CompactTripleAvoidance.lean'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def clean(s):
 out=[];i=0;depth=0;quoted=False
 while i<len(s):
  if not depth and quoted:
   if s[i]=='\\':i+=2
   elif s[i]=='"':quoted=False;out.append(' ');i+=1
   else:
    if s[i]=='\n':out.append('\n')
    i+=1
  elif not depth and s[i]=='"':quoted=True;out.append(' ');i+=1
  elif s[i:i+2]=='/-':depth+=1;i+=2
  elif depth and s[i:i+2]=='-/':depth-=1;i+=2
  elif depth:
   if s[i]=='\n':out.append('\n')
   i+=1
  elif s[i:i+2]=='--':
   j=s.find('\n',i)
   if j<0:break
   out.append('\n');i=j+1
  else:out.append(s[i]);i+=1
 assert depth==0
 return ''.join(out)
queries=re.findall(r'^\s*theorem\s+([^\s({:]+)',clean(SOURCE.read_text()),re.M)
assert len(queries)==2 and all(q.startswith('IsCompact.') for q in queries)
forbidden=re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe|set_option)\b',clean(SOURCE.read_text()))
assert not forbidden
initial=sha(SOURCE)
versions=[('435',ROOT/'toolchains/lean-4.35.0-darwin_aarch64',json.loads((HERE/'environment.json').read_text())['LEAN_PATH']),('436',ROOT/'toolchains/lean-4.36.0-rc1-darwin_aarch64',json.loads((HERE/'verification-436/verification.json').read_text())['lean_path'])]
results=[]
for label,tool,base in versions:
 ev=HERE/('triple-avoidance-'+label);obj=ev/'objects';obj.mkdir(parents=True,exist_ok=True)
 for p in obj.glob('*'):p.unlink()
 paths=[p for p in base.split(':') if '/.lake/build/lib/lean' in p or p==str(tool/'lib/lean')]
 assert all('differential-geometry' not in p and 'Poincare' not in p for p in paths)
 assert str(HERE) not in paths and all(str(HERE) not in p for p in paths)
 env=os.environ.copy();env['LEAN_PATH']=':'.join([str(obj)]+paths);env['PATH']=str(tool/'bin')+':'+env['PATH']
 roots=list(dict.fromkeys([Path(p.split('/.lake/build/lib/lean')[0]) for p in paths if '/.lake/build/lib/lean' in p]+[tool/'src/lean',tool/'src/lean/lake']))
 seen=set();unresolved=set()
 def resolve(mod):
  rel=Path(*mod.split('.')).with_suffix('.lean')
  return next((p/rel for p in roots if (p/rel).is_file()),None)
 def visit(p):
  p=p.resolve()
  if p in seen:return
  seen.add(p)
  for line in clean(p.read_text()).splitlines():
   line=line.strip()
   if not line or line in ['module','prelude']:continue
   m=re.fullmatch(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
   if not m:break
   for mod in m[1].split():
    found=resolve(mod)
    if found:visit(found)
    else:unresolved.add(mod)
 visit(SOURCE);visit(resolve('Init'));header_count=len(seen)
 for d in roots:
  for n in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
   if (d/n).is_file():seen.add((d/n).resolve())
 audit=ev/'AxiomAudit.lean';audit.write_text('import CompactTripleAvoidance\n\n'+''.join('#print axioms '+q+'\n#check @'+q+'\n' for q in queries))
 configuration=ev/'environment.json';configuration.write_text(json.dumps({'LEAN_PATH':env['LEAN_PATH'],'source_search_paths':list(map(str,roots)),'author_research_objects_excluded':True},indent=2)+'\n')
 seen.update([Path(__file__).resolve(),audit.resolve(),configuration.resolve(),(tool/'lean-toolchain').resolve()] if (tool/'lean-toolchain').is_file() else [Path(__file__).resolve(),audit.resolve(),configuration.resolve()])
 hashes=lambda:{str(p.relative_to(ROOT)):sha(p) for p in sorted(seen)}
 before=hashes();(ev/'source-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
 runs=[]
 for stage,p in [('whole-source',SOURCE),('all-public-axioms',audit)]:
  cmd=[str(tool/'bin/lean'),'--root='+str(p.parent),str(p)]
  if p==SOURCE:cmd+=['-o',str(obj/'CompactTripleAvoidance.olean')]
  r=subprocess.run(cmd,cwd=ROOT/'stable435/formal',env=env,text=True,capture_output=True);log=r.stdout+r.stderr
  (ev/(stage+'.log')).write_text(log);runs.append({'stage':stage,'command':cmd,'exit_code':r.returncode,'diagnostic_bytes':len(log.encode()),'warnings':log.count('warning:')});print(label,stage,r.returncode,'bytes',len(log.encode()),flush=True)
  if r.returncode:print(log,flush=True);break
 log=(ev/'all-public-axioms.log').read_text() if (ev/'all-public-axioms.log').is_file() else ''
 reported=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",log,re.M)
 axioms=sorted({a.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for a in group.split(',') if a.strip()})
 after=hashes();(ev/'source-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
 passed=len(runs)==2 and all(r['exit_code']==0 and r['warnings']==0 for r in runs) and runs[0]['diagnostic_bytes']==0 and reported==queries and set(axioms)<={'propext','Classical.choice','Quot.sound'} and before==after and sha(SOURCE)==initial and not unresolved and not forbidden
 record={'pass':passed,'source_count':1,'sources':{str(SOURCE.relative_to(ROOT)):sha(SOURCE)},'public_count':2,'all_public_queries':queries,'axioms':axioms,'runs':runs,'official_toolchain':subprocess.check_output([str(tool/'bin/lean'),'--version'],text=True).strip(),'actual_import_header_sources':header_count,'transitive_source_hash_count':len(before),'hashes_unchanged':before==after,'forbidden_tokens':forbidden,'unresolved_imports':sorted(unresolved),'strict_mathlib_only_environment':True,'author_research_objects_excluded':True,'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
 (ev/'verification.json').write_text(json.dumps(record,indent=2)+'\n');results.append({'version':label,'pass':passed,'evidence':str((ev/'verification.json').relative_to(ROOT))});print(label,'PASS',passed,'headers',header_count,'tracked',len(before),flush=True)
 if not passed:break
freeze={'status':'final_author_pass_frozen' if len(results)==2 and all(r['pass'] for r in results) else 'gate_incomplete','sources':{str(SOURCE.relative_to(ROOT)):sha(SOURCE)},'public_count':2,'all_public_queries':queries,'versions':results,'scope':'Uniform compact nonzero-data stability and actual two-moving-source mixed triple avoidance; no derivatives or regularity of the perturbation.'}
(HERE/'CompactTripleAvoidance-freeze.json').write_text(json.dumps(freeze,indent=2)+'\n');print(json.dumps(freeze,indent=2),flush=True)
raise SystemExit(0 if freeze['status']=='final_author_pass_frozen' else 1)
