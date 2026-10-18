"""Save a recovery snapshot of an actually verified canonical partial baseline."""
from pathlib import Path
import hashlib,json,os,re,shutil,sys,tarfile
r=Path(__file__).resolve().parents[1];g=r/'research/build435stable';d=json.loads((g/'main-verification.json').read_text())
n=int(sys.argv[1]);assert d['verification_passed'] and d['module_count']==n
assert all(hashlib.sha256((r/f).read_bytes()).hexdigest()==h for f,h in d['sources'].items())
tag=sys.argv[2] if len(sys.argv)>2 else ''
assert not tag or re.fullmatch(r'[a-z0-9]+(?:-[a-z0-9]+)*',tag)
w=r/'research/checkpoints'/('stable-'+str(n)+('-'+tag if tag else ''));w.mkdir(exist_ok=True)
assert not (w/'snapshot.json').exists(),'Snapshot already exists; preserve its frozen archive.'
for name in ['main-verification.json','main-build.log','main-axioms.log','AxiomAudit.lean','verify-current.py','warnings.json']:
 shutil.copy2(g/name,w/name)
for f in g.glob('*integration.json'):shutil.copy2(f,w/f.name)
for f in g.glob('integrate-*.py'):shutil.copy2(f,w/f.name)
for name in ['checkpoint.md','STATUS.md']:shutil.copy2(r/name,w/name)
shutil.copy2(r/'research/reference-reuse/current-reuse.json',w/'current-reuse.json')
a=w/'formal-sources.tar.gz';formal=r/'stable435/formal'
with tarfile.open(a,'w:gz') as t:
 for base,dirs,files in os.walk(formal):
  dirs[:]=[x for x in dirs if x not in ['.lake','.git']]
  for name in sorted(files):
   f=Path(base)/name;rel=f.relative_to(formal)
   if f.suffix=='.lean' or rel.parts[0]=='third_party' or name in ['lakefile.toml','lake-manifest.json','lean-toolchain','README.md']:
    t.add(f,arcname=str(Path('formal')/rel))
jobs=re.findall(r'Build completed successfully \((\d+) jobs\)',(g/'main-build.log').read_text())
record={'local_modules':n,'vendor_modules':d['vendored_reference_module_count'],'axiom_queries':d['axiom_check_count'],'build_jobs':int(jobs[-1]),'source_hashes':len(d['sources']),'archive_sha256':hashlib.sha256(a.read_bytes()).hexdigest(),'scope':'Verified auxiliary recovery snapshot; full original theorem remains incomplete.','original_endpoint_proved':False,'submitted':False}
(w/'snapshot.json').write_text(json.dumps(record,indent=2)+'\n');print(json.dumps(record,indent=2))
