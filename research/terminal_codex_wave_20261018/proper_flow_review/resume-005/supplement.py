"""Read the fresh target's unaugmented native loader and all five signatures."""
from pathlib import Path
import hashlib, json, os, subprocess

R = Path(__file__).resolve().parent
E = R / 'evidence'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
cfg = json.loads((E / 'environment.json').read_text())
sources = json.loads((E / 'source-resolution.json').read_text())
expected = set()
def visit(n):
    if n in expected: return
    expected.add(n)
    for m in sources[n]['imports']: visit(m)
visit('SourceReparametrization')
names = ['familyTotalHomeomorph','exists_source_homeomorph_family','isOpenEmbedding_total',
         'exists_euclidean_source_homeomorph_family','exists_inverse_agreement_neighborhood']
query = 'import SourceReparametrization\n'
query += '\n'.join('#check @CompactIsotopySource.' + n for n in names) + '\n'
query += '''open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
'''
(E / 'math-loader-signatures.input').write_text(query)
env = os.environ.copy()
for n in ['LEAN_SYSROOT','LEAN_SRC_PATH']: env.pop(n,None)
env['LEAN_PATH'] = cfg['LEAN_PATH']
cmd = [cfg['tool'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--stdin']
q = subprocess.run(cmd,input=query,cwd=cfg['cwd'],env=env,capture_output=True,text=True)
log = q.stdout + q.stderr
(E / 'math-loader-signatures.log').write_text(log)
assert q.returncode==0 and 'warning:' not in log and 'error:' not in log, log
actual={}
for line in log.splitlines():
    if line.startswith('LOAD\t'):
        _,n,p=line.split('\t')
        assert n not in actual
        actual[n]=dict(selected_path=p,physical_object=str(Path(p).resolve()),sha256=sha(p))
assert set(actual)==expected
old=json.loads((E/'cache-provenance.json').read_text())
for n,d in actual.items():
    if n=='SourceReparametrization':
        assert d['selected_path']==d['physical_object']==str(R/'objects/SourceReparametrization.olean')
    else:
        c=old[n]
        assert d==dict(selected_path=c['selected_path'],physical_object=c['physical_object'],sha256=c['object_sha256'])
(E/'math-loader-provenance.json').write_text(json.dumps(actual,indent=2)+'\n')
(E/'math-loader-verification.json').write_text(json.dumps(dict(status='PASS',
    actual_mathematical_loader_count=len(actual),real_recursive_math_headers=len(expected),
    header_loader_exact=True,reader_added_modules=sorted(set(sources)-expected),
    reader_added_count=len(set(sources)-expected),command=cmd,exit_code=q.returncode,
    target_fallbacks=[],same_selected_physical_objects=True),indent=2)+'\n')
print('MATH LOADER AND ALL FIVE SIGNATURES PASS',len(actual),'modules;',len(set(sources)-expected),'reader-only modules')
