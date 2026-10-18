from pathlib import Path
import re,json,hashlib,subprocess,os,datetime
root=Path(__file__).resolve().parents[2]
work=Path(__file__).resolve().parent; ev=work/'evidence'; ev.mkdir(exist_ok=True)
names=['ActualAttachmentAtlas']
files=[work/(n+'.lean') for n in names]
search=[work,root/'research/actual_attachment_edge',root/'research/actual_attachment_interior',root/'research/actual_attachment_offtrace',root/'research/attachment_manifold_route',root/'research/attachment_interior_model',root/'research/attachment_edge_atlas',root/'research/restricted_adjunction_coordinates',root/'research/plumbing_corner',root/'research/plumbing_outer_faces',root/'research/compact_plumbing_manifold',root/'research/compact_atlas_models',root/'research/halfspace_collar',root/'research/compact_collar_atlas',root/'research/compact_plumbing_atlas',root/'stable435/formal',root/'stable435/differential-geometry',root/'stable435/formal/.lake/packages/mathlib']
seen=set()
def visit(f):
 f=f.resolve()
 if f in seen:return
 seen.add(f)
 for imports in re.findall(r'^\s*(?:public\s+)?import\s+([^\n]+)',f.read_text(),re.M):
  for mod in imports.split('--')[0].split():
   if not re.fullmatch(r'[\w.]+',mod):continue
   p=Path(*mod.split('.')).with_suffix('.lean')
   for base in search:
    if (base/p).is_file():visit(base/p);break
for f in files:visit(f)
def hashes():return {str(f.relative_to(root)):hashlib.sha256(f.read_bytes()).hexdigest() for f in sorted(seen)}
before=hashes();(ev/'source-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
decls=[]; by_file={}
for f in files:
 ns=''; local=[]
 for line in f.read_text().splitlines():
  if m:=re.match(r'namespace (\S+)',line):ns=m.group(1)
  if m:=re.match(r'(?:@\[[^]]*\]\s*)?(?:noncomputable )?(?:def|abbrev|theorem|lemma|instance)\s+(\w+)',line):local.append(ns+'.'+m.group(1))
 by_file[f.name]=local;decls+=local
(ev/'declarations.json').write_text(json.dumps(by_file,indent=2)+'\n')
(ev/'AxiomAudit.lean').write_text('import ActualAttachmentAtlas\n\n'+'\n'.join('#print axioms '+x for x in decls)+'\n')
env=os.environ.copy();env['LEAN_PATH']=':'.join(map(str,search[:15]))
lake=str(root/'toolchains/lean-4.35.0-darwin_aarch64/bin/lake');cwd=root/'stable435/formal'
version=subprocess.run([str(root/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'),'--version'],capture_output=True,text=True).stdout.strip()
results=[]
for f in files:
 cmd=[lake,'env','lean','--root='+str(work),'-o',str(f.with_suffix('.olean')),str(f)]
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
meta={'toolchain':version,'builds':results,'public_declarations':len(decls),'public_declarations_by_file':{k:len(v) for k,v in by_file.items()},'axiom_command':cmd,'axiom_exit_code':p.returncode,'axiom_report_count':len(reports),'axioms':sorted(axs),'sorryAx_found':'sorryAx' in log,'transitive_source_hash_count':len(before),'hashes_unchanged':before==after,'pass':valid,'source_hashes':{str(f.relative_to(root)):after[str(f.relative_to(root))] for f in files},'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
(ev/'verification.json').write_text(json.dumps(meta,indent=2)+'\n')
print(json.dumps({k:v for k,v in meta.items() if k not in ['builds','axiom_command']},indent=2))
raise SystemExit(0 if valid else 1)
