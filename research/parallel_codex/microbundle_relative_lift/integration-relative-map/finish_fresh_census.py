"""Correct the module-count postcondition without rerunning successful Lean jobs.
ConditionalReduction is an old import-only module and owns no declarations.
The actual module count must be checked using loader IDs, not nonempty owners.
"""
from pathlib import Path
from datetime import datetime,timezone
import json,hashlib
EV=Path(__file__).resolve().parent;W=EV.parent;ROOT=W.parents[2];FORMAL=ROOT/'stable435/formal'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
save=lambda n,v:(EV/n).write_text(json.dumps(v,indent=2)+'\n')
failed=json.loads((EV/'verification.json').read_text());assert failed['pass'] is False
assert 'len({d' in failed['error'] and '==697' in failed['error']
runs=json.loads((EV/'runs.json').read_text());assert len(runs)==8 and all(r['exit_code']==0 for r in runs)
assert all(r['diagnostic_bytes']==0 for r in runs if r['stage']!='all-canonical-declarations')
log=(EV/'all-canonical-declarations.log').read_text();assert 'warning:' not in log and 'error:' not in log
P=json.loads((EV/'promotion.json').read_text());mods={x['module'] for x in P['sources']}
old=json.loads((EV/'old-canonical-hashes.json').read_text());oldmods={str(Path(p).relative_to('stable435/formal').with_suffix('')).replace('/','.') for p in old}
loaded={l.split('\t')[1]:l.split('\t')[2] for l in log.splitlines() if l.startswith('LOAD\t')}
assert len(oldmods|mods)==697 and oldmods|mods<=set(loaded)
for m in mods|{'Poincare4D'}:assert Path(loaded[m])==EV/'fresh-objects'/Path(*m.split('.')).with_suffix('.olean')
assert not {x['original_module'] for x in P['sources']}.intersection(loaded)
decl=[]
for l in log.splitlines():
 if l.startswith('DECL\t'):
  _,m,n,i,p,ax=l.split('\t');decl.append(dict(module=m,name=n,internal=i=='true',private=p=='true',axioms=[x.strip() for x in ax.strip('[]').split(',') if x.strip()]))
assert (oldmods|mods)-{d['module'] for d in decl}=={'Poincare4D.Freedman.ConditionalReduction'}
assert all(set(d['axioms'])<={'propext','Classical.choice','Quot.sound'} for d in decl)
new=[d for d in decl if d['module'] in mods];pub=[d for d in new if not(d['internal'] or d['private'])]
assert len(decl)==16230 and len(new)==83 and len(pub)==19
before=json.loads((EV/'hashes-before.json').read_text());after={p:sha(Path(p)) for p in before};assert before==after
assert all(str(Path(p).resolve())==t for p,t in json.loads((EV/'readonly-overlay.json').read_text()).items())
save('verification-census-guard.json',failed)
save('hashes-after.json',after);save('actual-loader.json',loaded);save('compiled-declarations.json',decl);save('new-declarations.json',new)
v=dict(**{'pass':True},phase='fresh6+umbrella allcanonical PASS;defaultLake pending',recorded_utc=datetime.now(timezone.utc).isoformat(),fresh_source_count=7,promoted_sources=6,old_canonical_sources=691,canonical_modules=697,nonempty_canonical_declaration_owners=696,import_only_canonical_module='Poincare4D.Freedman.ConditionalReduction',all_canonical_compiled_count=len(decl),new_compiled_count=len(new),new_public_count=len(pub),actual_loader_count=len(loaded),scope_hash_count=len(before),source_and_old_native_artifact_hashes_unchanged=True,axioms=sorted({x for d in decl for x in d['axioms']}),all_new_sources_zero_diagnostics=True,all_new_native_declarations_checked=True,old_sources_or_libraries_rebuilt=False,author_target_fallback=False,postprocessor_correction='Initial script checked nonempty declaration owners against697source modules; old ConditionalReduction is import-only. Loader verifies697modules,696nonemptyowners. All8 Lean invocations had already exited0; no proof/source/object was changed or substituted.',runs=runs)
save('verification.json',v);print('FRESH FINAL PASS697modules/696owners',len(decl),len(new),len(pub),len(loaded))
