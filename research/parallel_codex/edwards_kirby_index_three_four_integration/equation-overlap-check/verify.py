"""Read existing accepted equation metadata and compare with actual native owner."""
from pathlib import Path
import hashlib,json,os,subprocess
ROOT=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
EV=Path(__file__).resolve().parent
P4=ROOT/'research/parallel_codex/edwards_kirby_index_four_independent/fresh'
TOOL=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
def parse(kind):
 text=(EV/(kind+'.log')).read_text()
 assert all(l.startswith(('META\t','LOAD\t')) for l in text.splitlines())
 metas=[json.loads(l.split('\t',1)[1]) for l in text.splitlines() if l.startswith('META\t')];assert len(metas)==1
 return metas[0],{l.split('\t')[1]:l.split('\t')[2] for l in text.splitlines() if l.startswith('LOAD\t')}
raw,rawloader=parse('accepted_top')
a=load(P4/'actual-loader.json')['TopIndexHandleDeformation']
target=Path(rawloader['TopIndexHandleDeformation']).resolve()
assert str(target)==a['physical_path'] and sha(target)==a['sha256']
# Initial metadata driver stopped after this successful query because the prior
# receipt calls this field physical_path rather than resolved_path. No proof or
# canonical source was touched and no repeated accepted-target query is needed.
body=(EV/'accepted_top.lean').read_text().split('\n',1)[1]
module='Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.MultiCoordinateSupportedFamily'
query=EV/'old_native.lean';query.write_text('import '+module+'\n'+body)
env=os.environ.copy()
for k in ['LEAN_PATH','LEAN_SYSROOT','LEAN_SRC_PATH']:env.pop(k,None)
command=[str(TOOL.with_name('lake')),'env','lean',str(query)]
p=subprocess.run(command,cwd=ROOT/'stable435/formal',env=env,capture_output=True,text=True)
(EV/'old_native.log').write_text(p.stdout+p.stderr);assert p.returncode==0
native,loader=parse('old_native')
nativeobject=ROOT/'stable435/formal/.lake/build/lib/lean'/Path(*module.split('.')).with_suffix('.olean')
assert Path(loader[module]).resolve()==nativeobject
for k in ['name','type_expr','value_expr','level_params','axioms','internal','private']:
 assert raw[k]==native[k],('DIFFERENT EQUATION CONTENT: STOP',k)
assert raw['name']=='MultiCoordinateBlock.carrier.eq_1' and raw['internal'] and not raw['private']
assert raw['owner']=='TopIndexHandleDeformation' and native['owner']==module
assert set(raw['axioms'])<={'propext','Classical.choice','Quot.sound'}
source=ROOT/'research/terminal_codex_wave_20261018/parametric_compactification/resume-008/TopIndexHandleDeformation.lean'
assert 'carrier.eq_1' not in source.read_text(),'Check explicit source declaration before accepting overlap'
receipt=dict(isolated_loads={'accepted_top':dict(metadata=raw,actual_loader=rawloader,selected_object=str(target),selected_sha256=sha(target),query_sha256=sha(EV/'accepted_top.lean'),log_sha256=sha(EV/'accepted_top.log')),
 'old_native':dict(metadata=native,actual_loader=loader,selected_object=str(nativeobject),selected_sha256=sha(nativeobject),query_sha256=sha(query),log_sha256=sha(EV/'old_native.log'),command=command,exit_code=p.returncode)},
 full_type_value_levels_axioms_exactly_equal=True,equation_lemma_is_generated_internal=True,
 no_user_explicit_declaration_overlap=True,old_owner_to_preserve=native['owner'],
 type_expr_sha256=hashlib.sha256(raw['type_expr'].encode()).hexdigest(),
 value_expr_sha256=hashlib.sha256(raw['value_expr'].encode()).hexdigest(),
 canonical_sources_modified=False,proof_sources_modified=False,final_native_owner_count_not_yet_measured=True,
 initial_successful_raw_query_metadata_label_adaptation='physical_path in prior peer receipt; original driver stopped before native comparison; this driver preserves and uses its zero-diagnostic raw query log.')
receipt['pass']=True;(EV/'verification.json').write_text(json.dumps(receipt,indent=2)+'\n')
print('EXACT GENERATED EQUATION OVERLAP PASS',receipt['type_expr_sha256'],receipt['value_expr_sha256'],flush=True)
