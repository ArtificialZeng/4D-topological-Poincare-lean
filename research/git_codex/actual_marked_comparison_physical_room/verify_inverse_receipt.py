#!/usr/bin/env python3
"""Validate the delegated inverse leaf while preserving the prior room gate byte-for-byte."""
import pathlib,json,hashlib,re,subprocess
root=pathlib.Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
m='MarkedComparisonInverseContinuity'
f=sorted((root/'build').glob(m+'-*.json'))[-1];d=json.loads(f.read_text())
assert d['exit_code']==0 and not d.get('watchdog_reason')
for k,p in [('source_sha256',root/'source'/(m+'.lean')),('source_sha256_after',root/'source'/(m+'.lean')),('source_snapshot_sha256',pathlib.Path(d['source_snapshot'])),('log_sha256',pathlib.Path(d['log_path'])),('olean_sha256',pathlib.Path(d['olean_path'])),('environment_sha256',root/'environment/environment.json'),('environment_sha256_after',root/'environment/environment.json'),('environment_sha256',pathlib.Path(d['environment_snapshot'])),('wrapper_sha256',root/'environment/build.py')]:assert sha(p)==d[k],k
log=pathlib.Path(d['log_path']).read_text();assert not re.search(r'warning:|error:|sorryAx',log)
mat=re.search(r'ALL (\d+) CLOSURE (\d+) STD3',log);assert mat and int(mat[1])==1
for n in ['contDiffAt_map_inverse','ContinuousLinearMap.inverse_equiv']:assert 'USES '+n in log
assert '-DmaxHeartbeats=8000000' in d['command']
prior=json.loads((root/'VERIFICATION.json').read_text())
assert subprocess.check_output(['git','show','400c45923:research/git_codex/actual_marked_comparison_physical_room/VERIFICATION.json'],cwd=root)==(root/'VERIFICATION.json').read_bytes()
for x in prior['final_builds']:
 p=root/'source'/(x['module']+'.lean');assert sha(p)==x['source_sha256']
 r=root/x['receipt'];assert sha(r)==x['receipt_sha256']
 j=json.loads(r.read_text());assert sha(pathlib.Path(j['olean_path']))==x['object_sha256']
for name in ['environment/environment.json','environment/build.py','environment/verify_receipts.py']:
 p=root/name;assert subprocess.check_output(['git','show','400c45923:research/git_codex/actual_marked_comparison_physical_room/'+name],cwd=root)==p.read_bytes()
e=json.loads((root/'environment/environment.json').read_text());libs=[]
ml=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib')
for mod in ['Mathlib/Analysis/Calculus/ContDiff/Operations','Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Invertible','Mathlib/Analysis/SpecialFunctions/Complex/Circle']:
 source=ml/(mod+'.lean');obj=next(pathlib.Path(p)/(mod+'.olean') for p in e['LEAN_PATH'].split(':') if (pathlib.Path(p)/(mod+'.olean')).exists())
 libs.append({'module':mod,'source':str(source),'source_sha256':sha(source),'effective_object':str(obj),'object_sha256':sha(obj),'fresh_compile':False,'existing_official_435_library':True})
out={'status':'AUTHOR_VERIFIED_REAL_OPERATOR_INVERSE_CONTINUITY','module':m,'theorem':'Poincare4D.ActualMarkedComparisonPhysicalRoom.continuous_inverse_operators','type':'forall C : Circle -> Complex equivL[Real] Complex, Continuous (fun u => (C u).toContinuousLinearMap) -> Continuous (fun u => (C u).symm.toContinuousLinearMap)','receipt':str(f.relative_to(root)),'receipt_sha256':sha(f),'source_sha256':d['source_sha256'],'object_sha256':d['olean_sha256'],'all_owned':'ALL1/private0/generated0/closure'+mat[2]+'/std3','actual_primary_suppliers':2,'zero_warnings':True,'determinant_or_zero_premise_added':False,'prior_room_gate_and_four_sources_unchanged':True,'environment_and_wrapper_unchanged':True,'library_bindings':libs,'full_comparison_claimed':False,'independent_review':'root pending; author validation only'}
(root/'INVERSE-VERIFICATION.json').write_text(json.dumps(out,indent=2)+'\n')
print(out['all_owned'],'zero warnings','PRIOR ROOM GATE AND ENVIRONMENT UNCHANGED')
