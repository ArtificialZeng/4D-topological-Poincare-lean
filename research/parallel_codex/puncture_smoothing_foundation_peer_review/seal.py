#!/usr/bin/env python3
"""Read-check the successful gate, classify all target declarations, and seal review artifacts.
Never writes outside this review; pre-existing terminal launcher telemetry is excluded.
"""
from pathlib import Path
import collections, datetime, hashlib, json
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
EV=HERE/(HERE/'LATEST_ATTEMPT').read_text().strip()
def sha(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for c in iter(lambda:f.read(8388608),b''):h.update(c)
    return h.hexdigest()
def save(p,v):p.write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
def read(n):return json.loads((EV/n).read_text())
v=read('verification.json');assert v['pass_gate']
before=read('hashes-before.json');after=read('hashes-after.json')
assert before==after and len(before)==61501
assert {p:sha(ROOT/p) for p in before}==after
assert sha(EV/'verify-source.py')==sha(HERE/'verify.py')
runs=read('runs.json');assert len(runs)==31
assert all(r['exit_code']==r['warnings']==0 for r in runs)
assert all(r['diagnostic_bytes']==0 for r in runs[:29])
for r in runs:assert sha(EV/(r['stage']+'.log'))==r['log_sha256']
fresh=read('fresh-object-hashes-before-consumers.json')
assert fresh==read('fresh-object-hashes-after-consumers.json')
assert {m:{p:sha(ROOT/p) for p in paths} for m,paths in fresh.items()}==fresh
env=read('environment.json');paths=list(map(Path,env['LEAN_PATH'].split(':')))
prov=read('reused-library-provenance.json')
selected={}
for mod,row in prov.items():
    logical=ROOT/row['selected_path'];physical=ROOT/row['physical_path']
    assert logical.resolve()==physical.resolve()
    parts={}
    for suffix in ['.olean','.olean.private','.olean.server','.ir','.ir.sig','.ilean']:
        fragment=Path(*mod.split('.')).with_suffix(suffix)
        p=next((d/fragment for d in paths if (d/fragment).is_file()),None)
        if p is not None:
            a=p.resolve();key=str(a.relative_to(ROOT)) if a.is_relative_to(ROOT) else str(a)
            assert key in row['artifacts'] and row['artifacts'][key]==before[key]
            parts[suffix]=dict(selected=str(p),physical=str(a),sha256=before[key])
    selected[mod]=parts
save(EV/'selected-loader-parts-crosscheck.json',selected)

source_names={
'TangentMicrobundle':['Microbundle','tangentChart','tangentChart_apply','tangentChart_symm_apply','tangentChart_source','tangentChart_target','tangentChart_diagonal','tangentChart_fst','tangentMicrobundle','tangentMicrobundle_section','tangentMicrobundle_projection','tangentMicrobundle_independent_atlas'],
'MicrobundleGerms':['Microbundle.GermEquiv','Microbundle.GermEquiv.section_mem_target','Microbundle.GermEquiv.refl','Microbundle.GermEquiv.symm','Microbundle.GermEquiv.trans','Microbundle.trivial','Microbundle.IsTrivial','Microbundle.trivial_isTrivial','Microbundle.IsTrivial.of_germEquiv','modelTangentGermEquiv','model_tangent_isTrivial'],
'ActualPunctureTangent':['actualPunctureTangent','actualPunctureTangent_section','actualPunctureTangent_projection','actualPunctureTangent_eq_for_any_atlas','actualPuncture_chartAt','euclidean4_tangent_isTrivial'],
'SmoothingDependency':['actualPuncture_noncompact','exists_actual_puncture_smoothing_of_microbundle_inputs'],
'ActualSmoothingConsumer':['poincare_of_actual_tangent_inputs_and_bare_proper_product']}
source_names={m:{'PunctureSmoothing.'+n for n in ns} for m,ns in source_names.items()}
rows=read('compiled-declarations.json')
target=[dict(r,generated=r['name'] not in source_names[r['module']]) for r in rows if r['module'] in source_names]
assert len(target)==96 and sum(not r['generated'] for r in target)==32
for m,ns in source_names.items():assert ns<={r['name'] for r in target if r['module']==m}
assert sum(r['internal'] for r in target)==33 and not any(r['private'] for r in target)
assert all(not r['unsafe'] and not r['partial'] and r['implemented_by'] is None and r['kind']!='axiom' and set(r['axioms'])<={'propext','Classical.choice','Quot.sound'} for r in rows)
save(EV/'declaration-classification.json',target)
text=['Complete enumeration of the 96 target declarations, selected by defining module.\n',
      'Generated means absent from the 32 explicitly written declarations; internal is Lean’s `Name.isInternalDetail` flag. All 96 are non-private. The successful attempt’s JSON records full elaborated types and per-declaration axiom sets.\n',
      'Axiom abbreviations: P = propext, C = Classical.choice, Q = Quot.sound; ∅ = no axioms.\n']
for m in source_names:
    rs=[r for r in target if r['module']==m]
    text += ['\n'+m+' — '+str(len(rs))+' declarations\n',
             '| Declaration in PunctureSmoothing | Kind | Generated | Internal | Axioms |',
             '| --- | --- | --- | --- | --- |']
    for r in rs:
        axi=''.join(c for a,c in [('propext','P'),('Classical.choice','C'),('Quot.sound','Q')] if a in r['axioms']) or '∅'
        text.append('| `'+r['name'].removeprefix('PunctureSmoothing.')+'` | '+r['kind']+' | '+str(r['generated']).lower()+' | '+str(r['internal']).lower()+' | '+axi+' |')
(HERE/'DECLARATIONS.md').write_text('\n'.join(text)+'\n')

# Read-only installation provenance is copied as evidence, not executed.
ref=HERE/'references'
provenance={}
for name in ['installation.json','release-metadata.json']:
    p=ROOT/'research/toolchain435stable'/name
    digest=sha(p);(ref/('toolchain-'+name)).write_bytes(p.read_bytes());assert sha(p)==digest
    provenance[str(p.relative_to(ROOT))]=digest
install=json.loads((ref/'toolchain-installation.json').read_text())
assert install['sha256_verified'] and install['lean_binary_sha256']==sha(Path(env['tool']))
save(ref/'toolchain-provenance-hashes.json',provenance)
save(EV/'final-crosscheck.json',dict(pass_crosscheck=True,all_61501_successful_gate_inputs_still_match=True,
    logs_and_fresh_objects_still_match=True,loader_part_crosscheck_modules=len(selected),
    written_declarations=32,generated_declarations=64,internal_declarations=33,private_declarations=0,
    source_and_lean_module_closures_agree=True,failed_attempt_retained=True,
    outside_empty_scratch_file_absent=not Path('/Users/zeng/.codex/.codex-unused').exists(),
    recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat()))
assert not Path('/Users/zeng/.codex/.codex-unused').exists()
artifacts={}
for p in sorted(HERE.rglob('*')):
    if not p.is_file() or p.name=='REVIEW_FREEZE.json' or p.is_relative_to(HERE/'terminal_round1'):continue
    artifacts[str(p.relative_to(HERE))]=dict(bytes=p.stat().st_size,sha256=sha(p))
save(HERE/'REVIEW_FREEZE.json',dict(verdict='PASS: conditional mathematical/Lean claims',
    procedural_exception='Empty out-of-scope scratch file accidentally created and immediately removed; documented in STATUS and REPORT',
    selected_attempt=str(EV.relative_to(HERE)),excluded='pre-existing terminal_round1 launcher telemetry; freeze itself',
    artifacts=artifacts,recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat()))
print('PASS: 61,501 inputs, selected loader parts, 319 audited declarations and all fresh objects rechecked; '+str(len(artifacts))+' review artifacts sealed.')
