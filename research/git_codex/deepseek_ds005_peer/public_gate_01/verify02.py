"""Independent four-source DS005 gate; exact frozen reference banks, no author targets."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess, time

W = Path(__file__).resolve().parent
REPO = W.parents[3]
BASE = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
CORE = REPO / 'research/git_codex/contractible_enclosing_core_peer'
NEWMAN = REPO / 'research/git_codex/newman_reference_build'
TOOL = BASE / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
read = lambda p: json.loads(Path(p).read_text())
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
controls = {}
def pin(p, expected=None):
    p = Path(p).resolve(strict=True)
    if str(p) in controls:
        assert expected is None or controls[str(p)] == expected
        return
    h = sha(p)
    assert expected is None or h == expected, ('hash mismatch', str(p), expected, h)
    controls[str(p)] = h

pin(CORE/'FINAL_REVIEW_FREEZE.json', 'b9284ef55f966f7fe9107093bcf4a6cfa056f89dd250c82aa275e437ae3ebebd')
pin(NEWMAN/'FINAL_FREEZE.json', 'cd0849bdd4ad12fa6b1d29c0246bb9207dddf3e5544faf137aef3796804ffb05')
cf = read(CORE/'FINAL_REVIEW_FREEZE.json')
nf = read(NEWMAN/'FINAL_FREEZE.json')
known = {}
for p, f in cf['files'].items():
    pin(CORE/p, f['sha256'])
    known[str((CORE/p).resolve())] = f['sha256']
for f in nf['artifacts']:
    pin(NEWMAN/f['path'], f['sha256'])
    known[str((NEWMAN/f['path']).resolve())] = f['sha256']
for bank in [CORE/'evidence', NEWMAN/'build-01']:
    before, after = read(bank/'hashes-before.json'), read(bank/'hashes-after.json')
    assert before == after
    for p,h in before.items():
        if p in known: assert known[p] == h
        known[p] = h

# Prefer the independently rebuilt core objects throughout, then add only new
# Newman reference modules. Never use any DS author/development main object.
bank = {}
def add(rows, provenance):
    for m,r in rows.items():
        row = {'source': r['source'], 'source_sha256': r['source_sha256'],
               'physical_object': r['physical_object'],
               'object_sha256': r.get('object_sha256', r.get('sha256_before')),
               'provenance': provenance}
        if m in bank:
            assert (row['source_sha256'], row['object_sha256']) == (bank[m]['source_sha256'], bank[m]['object_sha256']), ('bank discrepancy',m)
        else: bank[m] = row
add(read(CORE/'evidence/inherited-source-object-pairs.json'), 'Frozen core peer inherited source/main bank; not freshly rebuilt here')
add(read(CORE/'evidence/fresh-source-object-pairs.json'), 'Frozen NONAUTHOR core peer fresh75 source/main bank; not reviewed as own core here')
add(read(NEWMAN/'build-01/inherited-source-object-pairs.json'), 'Frozen Newman inherited bank; exact source/main reuse')
add(read(NEWMAN/'build-01/fresh-source-object-pairs.json'), 'Frozen verbatim Newman reference fresh108 source/main bank')

capture = read(W/'SOURCE_CAPTURE.json')
order = ['Assembly','Calibration','DS005','Concrete']
refmodule = 'DifferentialGeometry.Topology.Engulfing.ProtectedPolyhedron'
refroot = BASE/'stable435/differential-geometry'
refsource = refroot/Path(*refmodule.split('.')).with_suffix('.lean')
pin(refsource, 'f4ac48e535ba4685b9aff3f9b439222a61c60b3ebd62881d44de349bc86da3c9')
assert set(capture) == set(order)
assert all(m not in bank for m in order)
E = W/'evidence02'; E.mkdir(exist_ok=False)
O = E/'objects'; O.mkdir()
save = lambda n,x: (E/n).write_text(json.dumps(x,indent=2)+'\n')
aliases, companions, pairs = {}, {}, {}
for m,row in bank.items():
    rel = Path(*m.split('.'))
    source, main = Path(row['source']), Path(row['physical_object'])
    pin(source,row['source_sha256']); pin(main,row['object_sha256'])
    assert '/deepseek/' not in str(main) and '/development/' not in str(main)
    a = O/rel.with_suffix('.olean'); a.parent.mkdir(parents=True,exist_ok=True); a.symlink_to(main)
    aliases[str(a)] = str(main.resolve(strict=True))
    pairs[m] = dict(row, selected_object=str(a), physical_object=str(main.resolve(strict=True)))
    for suffix in ['.olean.private','.olean.server','.ir','.ir.sig','.ilean']:
        cp = main.with_suffix(suffix)
        if cp.is_file():
            ph = known.get(str(cp.resolve(strict=True)))
            assert ph is not None, ('unbound native companion',str(cp))
            pin(cp,ph); companions[str(cp.resolve(strict=True))] = ph
            a = O/rel.with_suffix(suffix); a.symlink_to(cp)
            aliases[str(a)] = str(cp.resolve(strict=True))
for m in order:
    pin(capture[m]['source'],capture[m]['sha256'])
    assert not (O/(m+'.olean')).exists()
for p in [TOOL,Path(__file__),W/'SOURCE_CAPTURE.json']: pin(p)
save('inherited-source-object-pairs.json',pairs)
save('native-companion-bindings.json',companions)
save('namespace-aliases.json',aliases)
save('source-order.json',[refmodule]+order)
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
env.update(LEAN_PATH=str(O),PYTHONDONTWRITEBYTECODE='1')
version=subprocess.check_output([str(TOOL),'--version'],env=env,text=True).strip()
assert 'version 4.35.0,' in version and 'eb6cafb7290e8bd5f2937522d8d804f58f02bafc' in version
save('environment.json',{'tool':str(TOOL),'tool_version':version,'cwd':str(W/'sources'),'LEAN_PATH':str(O),'fresh_target_modules':order,'fresh_reference_modules':[refmodule],'all_fresh_mains_initially_absent':True,'inherited_bank_modules':len(bank),'source_banks':[str(CORE),str(NEWMAN)],'author_DS_target_or_mixed_cache_fallback':False,'reviewer_is_core_author':True,'core_independent_review':str(CORE/'FINAL_REVIEW_FREEZE.json'),'TubeBridge_excluded':True})
reader=E/'all-owned-reader.txt'
reader.write_text('''import Concrete
import Lean
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[`Assembly, `Calibration, `DS005, `Concrete, `DifferentialGeometry.Topology.Engulfing.ProtectedPolyhedron]
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\\t{m}\\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Forbidden axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\\t{owner}\\t{n}\\t{n.isInternalDetail}\\t{isPrivateName n}\\t{axs.toList}"
#check DSCellEngulfing.exists_contractible_cell_engulfing_retaining_compact
#check DSCellEngulfing.concrete_fixture_nonidentity
#check DSCalibration.calibration_nonidentity
#print axioms DSCellEngulfing.exists_contractible_cell_engulfing_retaining_compact
#print axioms DSCellEngulfing.concrete_fixture_nonidentity
''')
pin(reader); pin(E/'environment.json')
save('hashes-before.json',controls)
runs=[]
def run(label,p,out=None,root=None):
    argv=[str(TOOL),'-DautoImplicit=false','-DmaxHeartbeats=8000000']+(['--root='+str(root or W/'sources'),str(p),'-o',str(out)] if out else ['--stdin'])
    t=time.monotonic()
    r=subprocess.run(argv,cwd=W/'sources',env=env,input=None if out else p.read_text(),capture_output=True,text=True,timeout=300)
    output=r.stdout+r.stderr; log=E/(label+'.log'); log.write_text(output)
    runs.append({'label':label,'argv':argv,'exit_code':r.returncode,'seconds':time.monotonic()-t,'source_sha256':sha(p),'object_sha256':sha(out) if out and out.exists() else None,'log_sha256':sha(log),'diagnostic_bytes':len(output.encode())})
    save('runs.json',runs)
    print(label,r.returncode,len(output.encode()),round(time.monotonic()-t,2),flush=True)
    assert r.returncode==0 and not re.search(r'error:|sorryAx|declaration uses .sorry.',output),output[-16000:]
    return output
refout=O/Path(*refmodule.split('.')).with_suffix('.olean');refout.parent.mkdir(parents=True,exist_ok=True)
assert not refout.exists()
run('fresh-'+refmodule,refsource,refout,refroot)
for m in order: run('fresh-'+m,Path(capture[m]['source']),O/(m+'.olean'))
audit=run('native-all-owned',reader)
actual,decls={},[]
for line in audit.splitlines():
    if line.startswith('LOAD\t'):
        _,m,p=line.split('\t'); assert m not in actual; actual[m]=p
    elif line.startswith('DECL\t'):
        _,m,n,internal,private,axs=line.split('\t')
        decls.append({'module':m,'name':n,'internal':internal=='true','private':private=='true','axioms':axs})
assert set(actual).issubset(set(bank)|set(order)|{refmodule}) and set(order).issubset(actual)
for m,p in actual.items():
    assert p==str(O/Path(*m.split('.')).with_suffix('.olean')),(m,p)
    if m in bank:
        assert Path(p).is_symlink() and str(Path(p).resolve(strict=True))==pairs[m]['physical_object']
    else: assert not Path(p).is_symlink()
assert len({d['name'] for d in decls})==len(decls)
counts={m:sum(d['module']==m for d in decls) for m in [refmodule]+order}
assert {m:counts[m] for m in order}=={'Assembly':2,'Calibration':36,'DS005':1,'Concrete':1},counts
assert counts[refmodule] > 0
for a,p in aliases.items(): assert Path(a).is_symlink() and str(Path(a).resolve(strict=True))==p
after={p:sha(p) for p in controls};save('hashes-after.json',after);assert after==controls
save('actual-loader.json',actual)
save('all-owned.json',decls)
fresh={m:{'source':capture[m]['source'],'source_sha256':capture[m]['sha256'],'selected_object':actual[m],'physical_object':str(Path(actual[m]).resolve(strict=True)),'object_sha256':sha(actual[m]),'commit':capture[m]['commit'],'role':'INDEPENDENT_FRESH_TARGET'} for m in order}
fresh[refmodule]={'source':str(refsource),'source_sha256':sha(refsource),'selected_object':str(refout),'physical_object':str(refout),'object_sha256':sha(refout),'role':'UNCHANGED_REFERENCE_WHOLE_SOURCE_FRESHLY_COMPILED'}
save('fresh-source-object-pairs.json',fresh)
save('actual-source-object-pairs.json',{m:(fresh[m] if m in fresh else pairs[m]) for m in actual})
v={'status':'INDEPENDENT_DS005_FRESH4_PLUS_REFERENCE1_STRICT_PASS','finished_utc':datetime.now(timezone.utc).isoformat(),'fresh_module_count':5,'fresh_targets':4,'fresh_references':1,'all_owned':len(decls),'target_owned':40,'counts':counts,'ordinary_public':sum(not d['internal'] and not d['private'] for d in decls),'internal_including_private':sum(d['internal'] for d in decls),'private':sum(d['private'] for d in decls),'all_private_generated_included':True,'strict_safety':True,'standard_three_transitive_axioms_only':True,'actual_loader_count':len(actual),'actual_inherited_imports':len(actual)-5,'available_inherited_pairs':len(bank),'native_companion_bindings':len(companions),'alias_count':len(aliases),'hash_controls':len(controls),'hashes_fixed':True,'fresh_mains_initially_absent':True,'no_DS_author_target_or_development_fallback':True,'TubeBridge_excluded':True,'reviewer_authored_core_and_relies_on_distinct_core_peer':True,'whole_library_rebuild':False,'zero_diagnostic_source_runs':sum(r['diagnostic_bytes']==0 for r in runs[:5]),'source_runs_with_diagnostics':[r['label'] for r in runs[:5] if r['diagnostic_bytes']],'runs':runs}
save('verification.json',v)
print(json.dumps({k:v[k] for k in ['status','counts','actual_loader_count','hash_controls','source_runs_with_diagnostics']},indent=2),flush=True)
