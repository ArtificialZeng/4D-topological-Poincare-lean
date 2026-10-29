#!/usr/bin/env python3
"""A real native-jet supplier only; full GL2/original comparison remain UNSUPPLIED."""
from pathlib import Path
import json,hashlib,re,subprocess
root=Path(__file__).resolve().parent.parent
h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
mods=['NativeFreeBoundaryJetTarget','NormalizedMarkedComparisonTarget','OriginalMarkedComparisonTarget','NativeFreeBoundaryJetCore','AuditNativeFreeBoundaryJet']
final=[]
for m in mods:
 p=sorted((root/'build').glob(m+'-*.json'))[-1];d=json.loads(p.read_text())
 assert d['exit_code']==0 and not d.get('watchdog_reason')
 for k,f in [('source_sha256',root/'source'/(m+'.lean')),('source_sha256_after',root/'source'/(m+'.lean')),('source_snapshot_sha256',Path(d['source_snapshot'])),('log_sha256',Path(d['log_path'])),('olean_sha256',Path(d['olean_path'])),('environment_sha256',root/'environment/environment.json'),('environment_sha256_after',root/'environment/environment.json'),('environment_sha256',Path(d['environment_snapshot'])),('wrapper_sha256',root/'environment/build.py')]:assert h(f)==d[k],(m,k)
 assert not re.search(r'warning:|error:|sorryAx',Path(d['log_path']).read_text()),m
 final.append(dict(module=m,receipt=str(p),source_sha256=d['source_sha256'],olean_sha256=d['olean_sha256'],warnings=0))
for m,s in [('NativeFreeBoundaryJetTarget','6108889289faeef657ba94bb6ec6e9939df591da'),('NormalizedMarkedComparisonTarget','6108889289faeef657ba94bb6ec6e9939df591da'),('OriginalMarkedComparisonTarget','edb5fa547a445187a7707a8db5423706ad4a96b6')]:
 p='research/git_codex/'+root.name+'/source/'+m+'.lean';assert subprocess.check_output(['git','show',s+':'+p],cwd=root)==(root/'source'/(m+'.lean')).read_bytes()
log=Path(json.loads(sorted((root/'build').glob('AuditNativeFreeBoundaryJet-*.json'))[-1].read_text())['log_path']).read_text()
g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+) STD3',log);assert g
assert 'SUPPLIED nativeFreeBoundaryJetTarget' in log
assert 'UNSUPPLIED normalizedMarkedComparisonTarget' in log and 'UNSUPPLIED originalSameCapMarkedComparisonPairTarget' in log
v=dict(status='AUTHOR_COMPILED_NATIVE_JET_LEAF_ONLY',all_owned=f'ALL{g[1]}/private{g[2]}/generated{g[3]}/closure{g[4]}/std3/no_unsafe',final_zero_warning_modules=final,actual_supplier_count=len(re.findall(r'^USES ',log,re.M)),native_actual_G_jet_supplied=True,normalized_marked_comparison_target_supplied=False,original_marked_comparison_pair_target_supplied=False,full_task_complete=False,original_poincare_complete=False,scope_note='ALL counts include raw output-record projections; only literal native jet producer is supplied. No GL2/reading/integer/zero/Whitney/DET completion is licensed.',preceding_original_marked_section_proof='9ae5c87b06ba8392c90240afc5e3c1fff9e0eee1',preceding_scoped_semantic_review='32a7785f7a75beaa2b19d0ea0467b68c5dab0c91')
(root/'NATIVE_JET_PARTIAL_VERIFICATION.json').write_text(json.dumps(v,indent=2)+'\n')
print(v['all_owned'],len(final),'ZEROwarning modules;',v['actual_supplier_count'],'actual native-jet suppliers; FULL COMPARISON UNSUPPLIED')
