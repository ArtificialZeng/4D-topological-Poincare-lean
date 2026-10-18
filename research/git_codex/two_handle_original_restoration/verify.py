"""Scoped author fresh2/all-owned gate; old objects are read-only exact reuse."""
from pathlib import Path
import datetime as dt
import hashlib
import json
import os
import subprocess

W = Path(__file__).resolve().parent
ROOT = W.parents[2]
PEER = ROOT / 'research/git_codex/two_handle_compression_peer'
GEOM = ROOT / 'research/git_codex/two_handle_geometry_peer'
OLD = ROOT / 'research/git_codex/original_cubical_handle_restoration/evidence'
MODS = ['TwoHandleGermTransport', 'OriginalCubicalTwoHandleRestoration']
OUT = W / 'evidence'; OUT.mkdir(exist_ok=False)
OBJ = OUT / 'objects'; OBJ.mkdir()
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()

# Revalidate exact prior peer artifacts, without compiling/auditing their old closure.
checked = {}
for folder in [PEER, GEOM]:
    manifest = folder / 'FINAL_FREEZE.json'
    data = json.loads(manifest.read_text())
    checked[str(manifest)] = sha(manifest)
    for name, row in data['files'].items():
        p = Path(name); p = p if p.is_absolute() else folder / p
        wanted = row if isinstance(row, str) else row['sha256']
        assert sha(p) == wanted, ('old peer freeze drift', str(p))
        checked[str(p)] = wanted
cfg = json.loads((PEER / 'evidence/environment.json').read_text())
cfg.update(cwd=str(W), LEAN_PATH=str(OBJ) + ':' + cfg['LEAN_PATH'],
           scope='AUTHOR fresh2/all-owned actual original p2 germ restoration; explicit unproved hmodel input',
           formal_prerequisites_all_accepted=False)
assert str(W / 'development/objects') not in cfg['LEAN_PATH']
for prefix in cfg['LEAN_PATH'].split(':')[1:]:
    for m in MODS:
        assert not (Path(prefix) / (m + '.olean')).exists(), ('author target fallback', prefix, m)
(OUT / 'environment.json').write_text(json.dumps(cfg, indent=2) + '\n')
env = os.environ.copy(); env['LEAN_PATH'] = cfg['LEAN_PATH']; env.pop('LEAN_SYSROOT', None)
tool = Path(cfg['tool'])
runs = []
def run(argv, name, body=None):
    start = dt.datetime.now(dt.timezone.utc).isoformat()
    p = subprocess.run(argv, cwd=W, env=env, input=body, text=True, capture_output=True, timeout=240)
    text = p.stdout + p.stderr
    log = OUT / name; log.write_text(text)
    runs.append(dict(argv=argv, started_utc=start, exit_code=p.returncode, log=str(log), log_sha256=sha(log)))
    assert p.returncode == 0, (name, p.returncode, text[-3000:])
    return p

prior = run([str(tool), '--stdin'], 'prior-loader.log', '''import FlatSourceOpenTransport
import TwoHandleCollarCompression
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
''')
loader = dict(line.split('\t', 2)[1:] for line in prior.stdout.splitlines() if line.startswith('LOAD\t'))
assert not set(MODS).intersection(loader)
assert 'LashofHandleContract' in loader
assert not any(m.endswith('.LashofHandleContract') for m in loader)
assert not set(['SampleCollarRegions', 'TwoHandleInitialPatch', 'TwoHandleTwoStageExtension',
                'ParameterLocalGermExtension', 'FixedFactorizationChartExtension']).intersection(loader)
old_map = json.loads((PEER / 'evidence/old-object-lock.json').read_text())
transport_map = json.loads((OLD / 'reused-prerequisite-objects.json').read_text())
expected = {}
for m, row in old_map.items():
    expected[m] = (row['physical_object'], row['sha256_before'], str(PEER / 'evidence/old-object-lock.json'))
for m, row in transport_map.items():
    if m not in expected:
        expected[m] = (row['physical_object'], row['sha256'], str(OLD / 'reused-prerequisite-objects.json'))
expected['TwoHandleCollarCompression'] = (str(PEER / 'evidence/objects/TwoHandleCollarCompression.olean'),
                                        sha(PEER / 'evidence/objects/TwoHandleCollarCompression.olean'),
                                        str(PEER / 'FINAL_FREEZE.json'))
old_lock = {}
for m, p in loader.items():
    assert m in expected, ('unbound old module', m, p)
    target, digest, provenance = expected[m]
    assert Path(p).resolve() == Path(target).resolve(), ('old object identity differs', m, p, target)
    assert sha(p) == digest, ('old object hash differs', m)
    old_lock[m] = dict(selected_object=p, physical_object=str(Path(p).resolve()), sha256=digest,
                       exact_prior_manifest=provenance)
(OUT / 'old-object-lock.json').write_text(json.dumps(old_lock, indent=2) + '\n')

direct = json.loads((PEER / 'evidence/direct-source-object-provenance.json').read_text())
transport = json.loads((OLD / 'direct-source-provenance.json').read_text())['FlatSourceOpenTransport']
direct['FlatSourceOpenTransport'] = transport
direct['TwoHandleCollarCompression'] = dict(source=str(ROOT / 'research/git_codex/two_handle_compression/TwoHandleCollarCompression.lean'),
    source_sha256=json.loads((PEER / 'FINAL_FREEZE.json').read_text())['source_sha256'],
    selected_object=loader['TwoHandleCollarCompression'], object_sha256=sha(loader['TwoHandleCollarCompression']),
    role='read-only independent peer object, not rebuilt')
for m, row in direct.items():
    assert sha(row['source']) == row['source_sha256'], ('direct old source drift', m)
    assert sha(loader[m]) == row['object_sha256'], ('direct old object drift', m)
    checked[row['source']] = row['source_sha256']
(OUT / 'direct-source-object-provenance.json').write_text(json.dumps(direct, indent=2) + '\n')
checked.update({str(W / (m + '.lean')): sha(W / (m + '.lean')) for m in MODS})
for p in [tool, W/'TARGET.md', W/'verify.py', W/'SOURCE_FREEZE.json', OUT/'environment.json',
          PEER/'evidence/old-object-lock.json', OLD/'reused-prerequisite-objects.json', OLD/'direct-source-provenance.json']:
    checked[str(p)] = sha(p)
(OUT / 'hashes-before.json').write_text(json.dumps(checked, indent=2) + '\n')
for m in MODS:
    result = run([str(tool), '--root='+str(W), str(W/(m+'.lean')), '-o', str(OBJ/(m+'.olean'))], m+'.log')
    assert result.stdout + result.stderr == '', ('whole-source diagnostics', m)
audit = '''import OriginalCubicalTwoHandleRestoration
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let owners : Array Name := #[`TwoHandleGermTransport, `OriginalCubicalTwoHandleRestoration]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if owners.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Unsafe target declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check LashofTwoHandleGermTransport.exists_straightened_front
#check LashofTwoHandleGermTransport.restore_handle_extension
#check LashofOriginalCubicalTwoHandleRestoration.CubicalIndexTwoHandleInput
#check LashofOriginalCubicalTwoHandleRestoration.identity_input_data
#check LashofOriginalCubicalTwoHandleRestoration.cubicalIndexTwoHandle_of_modelFamilyExtension
'''
(OUT / 'AllOwned.lean').write_text(audit)
result = run([str(tool), '--stdin'], 'all-owned.log', audit)
actual = dict(line.split('\t',2)[1:] for line in result.stdout.splitlines() if line.startswith('LOAD\t'))
rows = [line.split('\t')[1:] for line in result.stdout.splitlines() if line.startswith('DECL\t')]
assert rows and set(actual) == set(loader) | set(MODS)
for m in MODS:
    assert actual[m] == str(OBJ/(m+'.olean')), ('target fallback', m, actual[m])
for m, p in loader.items(): assert actual[m] == p, ('old loader changed', m)
for m, row in old_lock.items(): assert sha(row['physical_object']) == row['sha256'], ('old hash drift', m)
for p, h in checked.items(): assert sha(p) == h, ('control/source drift', p)
(OUT / 'hashes-after.json').write_text(json.dumps({p:sha(p) for p in checked}, indent=2)+'\n')
(OUT / 'actual-loader.json').write_text(json.dumps(actual, indent=2)+'\n')
(OUT / 'all-owned.json').write_text(json.dumps(rows, indent=2)+'\n')
(OUT / 'runs.json').write_text(json.dumps(runs, indent=2)+'\n')
counts = {m:sum(row[0]==m for row in rows) for m in MODS}
v = dict(status='AUTHOR_FRESH2_ALL_OWNED_PASS_CONDITIONAL_P2_MODEL_INPUT', pass_=True,
    mathematical_scope='Actual arbitrary-germ straightening and original-source restoration; explicit hmodel -> original p2 contract. hmodel remains unproved here.',
    sources={m:sha(W/(m+'.lean')) for m in MODS}, tool_version=subprocess.check_output([str(tool),'--version'],text=True).strip(),
    tool_sha256=sha(tool), fresh_whole_sources=2, whole_source_diagnostics='', all_owned_count=len(rows),
    all_owned_by_module=counts, public_count=sum(row[2]=='false' and row[3]=='false' for row in rows),
    only_standard_three_axioms=True, strict_safety=True, private_generated_included=True,
    actual_loader_count=len(actual), old_main_objects_reused=len(loader), old_selected_paths_and_hashes_unchanged=True,
    controls_and_direct_sources_unchanged=True, control_count=len(checked), old_closure_rebuilt=False,
    all_old_companions_comprehensively_rehashed=False, old_compat_transport_peer_acceptance_claimed=False,
    single_flat_contract_identity=True, sample_model_extension_objects_loaded=False,
    full_p2_B_S2_or_Poincare_claimed=False, git_operations=False, finished_utc=dt.datetime.now(dt.timezone.utc).isoformat())
v['pass'] = v.pop('pass_')
(OUT / 'verification.json').write_text(json.dumps(v, indent=2)+'\n')
print(json.dumps({k:v[k] for k in ['status','pass','all_owned_count','all_owned_by_module','public_count','actual_loader_count']},indent=2))
