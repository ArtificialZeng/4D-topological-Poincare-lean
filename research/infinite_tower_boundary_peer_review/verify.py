from pathlib import Path
import re,json,hashlib,subprocess,os,datetime
root=Path(__file__).resolve().parents[2]
work=Path(__file__).resolve().parent; ev=work/'evidence'; ev.mkdir(exist_ok=True)
names=['InfiniteTowerBoundary','InfiniteTowerInterior']
author=root/'research/infinite_tower_boundary'
files=[author/(n+'.lean') for n in names]
objects=work/'objects';objects.mkdir(exist_ok=True)
search=[author,root/'research/finite_tower_boundary',root/'research/infinite_actual_tower',root/'stable435/formal',root/'stable435/differential-geometry']+sorted((root/'stable435/formal/.lake/packages').iterdir())+[root/'toolchains/lean-4.35.0-darwin_aarch64/src/lean']
import importlib.util
spec=importlib.util.spec_from_file_location('canonicalverify',root/'research/build435stable/verify-current.py');canonicalverify=importlib.util.module_from_spec(spec);spec.loader.exec_module(canonicalverify)
seen=set()
def visit(f):
 f=f.resolve()
 if f in seen:return
 seen.add(f)
 for imports in re.findall(r'^\s*(?:public\s+)?import\s+([^\n]+)',canonicalverify.without_comments(f.read_text()),re.M):
  for mod in imports.split('--')[0].split():
   if not re.fullmatch(r'[\w.]+',mod):continue
   p=Path(*mod.split('.')).with_suffix('.lean')
   for base in search:
    if (base/p).is_file():visit(base/p);break
for f in files:visit(f)
def hashes():return {str(f.relative_to(root)):hashlib.sha256(f.read_bytes()).hexdigest() for f in sorted(seen)}
assert all(not re.search(r'\b(?:sorry|admit|axiom|sorryAx)\b',canonicalverify.without_comments(f.read_text())) for f in files)
freeze=json.loads((author/'evidence/verification.json').read_text())['source_sha256']
assert all(hashlib.sha256((author/f).read_bytes()).hexdigest()==h for f,h in freeze.items())
before=hashes();(ev/'source-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
decls=[]; by_file={}
for f in files:
 ns=''; local=[]
 for line in f.read_text().splitlines():
  if m:=re.match(r'namespace (\S+)',line):ns=m.group(1)
  if m:=re.match(r'(?:@\[[^]]*\]\s*)?(?:noncomputable )?(?:def|abbrev|theorem|lemma|instance)\s+(\w+)',line):local.append(ns+'.'+m.group(1))
 by_file[f.name]=local;decls+=local
(ev/'declarations.json').write_text(json.dumps(by_file,indent=2)+'\n')
(ev/'AxiomAudit.lean').write_text(''.join('import '+n+'\n' for n in names)+'\n'+'\n'.join('#print axioms '+x for x in decls)+'\n')
env=os.environ.copy();env['LEAN_PATH']=':'.join(map(str,[objects,root/'research/finite_tower_boundary_peer_review/objects',root/'research/infinite_actual_tower_peer_review/objects',author,root/'research/finite_tower_boundary',root/'research/infinite_actual_tower']))
lake=str(root/'toolchains/lean-4.35.0-darwin_aarch64/bin/lake');cwd=root/'stable435/formal'
version=subprocess.run([str(root/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'),'--version'],capture_output=True,text=True).stdout.strip()
results=[]
for f in files:
 cmd=[lake,'env','lean','--root='+str(author),'-o',str(objects/(f.stem+'.olean')),str(f)]
 p=subprocess.run(cmd,cwd=cwd,env=env,capture_output=True,text=True);log=p.stdout+p.stderr
 (ev/(f.stem+'-build.log')).write_text(log)
 results.append({'source':str(f.relative_to(root)),'command':cmd,'exit_code':p.returncode,'diagnostic_bytes':len(log.encode()),'warnings':log.count('warning:'),'errors':log.count('error:')})
 if p.returncode:print(json.dumps(results[-1],indent=2));print(log);raise SystemExit(p.returncode)
cmd=[lake,'env','lean',str(ev/'AxiomAudit.lean')]
p=subprocess.run(cmd,cwd=cwd,env=env,capture_output=True,text=True);log=p.stdout+p.stderr
(ev/'axioms.log').write_text(log)
after=hashes();(ev/'source-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
reports=re.findall(r'(?:depends on axioms|does not depend on any axioms)',log)
axs=set()
for m in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log):axs.update(x.strip() for x in m.split(',') if x.strip())
valid=p.returncode==0 and len(reports)==len(decls) and axs<={'propext','Classical.choice','Quot.sound'} and 'sorryAx' not in log and before==after and all(x['diagnostic_bytes']==0 for x in results)
meta={'toolchain':version,'builds':results,'public_declarations':len(decls),'public_declarations_by_file':{k:len(v) for k,v in by_file.items()},'axiom_command':cmd,'axiom_exit_code':p.returncode,'axiom_report_count':len(reports),'axioms':sorted(axs),'sorryAx_found':'sorryAx' in log,'transitive_source_hash_count':len(before),'hashes_unchanged':before==after,'pass':valid,'forbidden_tokens':[],'reviewer':'root independent complete-source review; no source authorship or edits','fresh_objects_only':True,'source_hashes':{str(f.relative_to(root)):after[str(f.relative_to(root))] for f in files},'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
(ev/'verification.json').write_text(json.dumps(meta,indent=2)+'\n')
print(json.dumps({k:v for k,v in meta.items() if k not in ['builds','axiom_command']},indent=2))
raise SystemExit(0 if valid else 1)
