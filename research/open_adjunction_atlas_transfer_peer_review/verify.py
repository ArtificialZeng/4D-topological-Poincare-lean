from pathlib import Path
import os,re,json,subprocess,hashlib,datetime
root=Path(__file__).resolve().parents[2];ev=Path(__file__).resolve().parent
src=root/'research/open_adjunction_atlas_transfer/OpenAdjunctionAtlasTransfer.lean'
expected='c2d9389eada2382e80776087bb3e22bf6454acf47e0e9bd64c79f808bc607168'
search=[root/'stable435/formal',root/'stable435/differential-geometry',root/'stable435/formal/.lake/packages/mathlib']
seen=set()
def visit(p):
 p=p.resolve()
 if p in seen:return
 seen.add(p)
 for line in re.findall(r'^\s*(?:public\s+)?import\s+([^\n]+)',p.read_text(),re.M):
  for m in line.split('--')[0].split():
   if not re.fullmatch('[\\w.]+',m):continue
   tail=Path(*m.split('.')).with_suffix('.lean')
   for base in search:
    f=base/tail
    if f.is_file():visit(f);break
visit(src)
for name in ['lean-toolchain','lakefile.lean','lake-manifest.json']:
 p=root/'stable435/formal'/name
 if p.is_file():seen.add(p)
def hashes():return {str(p.relative_to(root)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(seen)}
b=hashes();(ev/'hashes-before.json').write_text(json.dumps(b,indent=2)+'\n')
keys=['Poincare4D.OpenAdjunctionAtlasTransfer.'+m.group(1) for m in re.finditer(r'^(?:@\[[^]]*\]\s*)?(?:abbrev|def|theorem)\s+(\w+)',src.read_text(),re.M)]
(ev/'declarations.json').write_text(json.dumps(keys,indent=2)+'\n');(ev/'AxiomAudit.lean').write_text('import OpenAdjunctionAtlasTransfer\n'+'\n'.join('#print axioms '+k for k in keys)+'\n')
env=os.environ.copy();env['LEAN_PATH']=str(ev);lake=str(root/'toolchains/lean-4.35.0-darwin_aarch64/bin/lake');cwd=root/'stable435/formal'
cmd=[lake,'env','lean','--root='+str(src.parent),'-o',str(ev/'OpenAdjunctionAtlasTransfer.olean'),str(src)]
p=subprocess.run(cmd,cwd=cwd,env=env,capture_output=True,text=True);out=p.stdout+p.stderr;(ev/'source-check.log').write_text(out)
acmd=[lake,'env','lean',str(ev/'AxiomAudit.lean')];q=subprocess.run(acmd,cwd=cwd,env=env,capture_output=True,text=True);log=q.stdout+q.stderr;(ev/'axioms.log').write_text(log)
a=hashes();(ev/'hashes-after.json').write_text(json.dumps(a,indent=2)+'\n');axs=set()
for z in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log):axs.update(x.strip() for x in z.split(',') if x.strip())
n=len(re.findall('depends on axioms|does not depend on any axioms',log));h=b[str(src.relative_to(root))]
ok=p.returncode==q.returncode==0 and out=='' and n==len(keys)==9 and axs<={'propext','Classical.choice','Quot.sound'} and 'sorryAx' not in log and b==a and h==expected
v={'source_sha256':h,'expected_frozen_hash_match':h==expected,'fresh_source_command':cmd,'fresh_source_exit_code':p.returncode,'diagnostic_bytes':len(out.encode()),'all_public_queries':len(keys),'axiom_reports':n,'axiom_command':acmd,'axiom_exit_code':q.returncode,'axioms':sorted(axs),'hashes_unchanged':b==a,'recursively_resolved_source_and_config_count':len(b),'pass':ok,'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()}
(ev/'verification.json').write_text(json.dumps(v,indent=2)+'\n');print(json.dumps(v,indent=2));raise SystemExit(0 if ok else 1)
