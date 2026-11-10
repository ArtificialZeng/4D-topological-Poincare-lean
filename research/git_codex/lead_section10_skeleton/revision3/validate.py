#!/usr/bin/env python3
"""R3 artifact/preservation validation only. Original theorem INCOMPLETE."""
import datetime,hashlib,json,pathlib,re,subprocess
ROOT=pathlib.Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
baseline=json.loads((ROOT/'revision3/PRESERVATION.json').read_text())
for n,h in baseline['files'].items():
 p=ROOT/n
 assert p.is_file() and sha(p)==h, 'Earlier file changed: '+n
modules=['Section10CanonicalR3','Section10PhasesR3','Section10ActionR3',
 'Section10SkeletonTargetR3','Section10SkeletonR3','Section10SupplierImportsR3','Section10SkeletonAuditR3']
accepted=[];attempts=[]
for m in modules:
 paths=sorted((ROOT/'build').glob(m+'-*.json'));assert paths,m
 data=[json.loads(p.read_text()) for p in paths]; d=data[-1]; src=ROOT/'source'/(m+'.lean')
 assert sum(x['exit_code']!=0 for x in data)<3,m+' struck out'
 assert d['exit_code']==0 and d['watchdog_kill'] is None,m
 assert sha(src)==d['source_sha256']==d['source_sha256_after']==d['source_snapshot_sha256']
 for field,key in [('source_snapshot','source_snapshot_sha256'),('olean_path','olean_sha256'),('log_path','log_sha256')]:
  assert sha(pathlib.Path(d[field]))==d[key],m+' '+field
 assert sha(ROOT/'environment/environment.json')==d['environment_sha256']
 s=src.read_text(); assert 'INCOMPLETE' in s
 assert not re.search(r'\b(sorry|admit)\b|^\s*axiom\s',s,re.M),m
 assert 'warning: declaration uses' not in pathlib.Path(d['log_path']).read_text()
 accepted.append({'module':m,'receipt':str(paths[-1].relative_to(ROOT)),
  'exit_code':0,'source_sha256':sha(src),'olean_sha256':d['olean_sha256'],
  'receipt_sha256':sha(paths[-1]),'peak_rss_kb':d['peak_rss_kb']})
 attempts += [{'receipt':str(p.relative_to(ROOT)),'exit_code':x['exit_code']} for p,x in zip(paths,data)]
audit=pathlib.Path(d['log_path']).read_text()
assert 'SECTION10_R3_ALL_OWNED_SAFE_STD3_AND_BINDINGS_PASS' in audit
count=int(re.search(r'R3_ALL_OWNED_COUNT (\d+)',audit).group(1))
assert audit.count('NODE_R3 Poincare4D.Section10SkeletonR3.')==12
suppliers=json.loads((ROOT/'revision3/SUPPLIERS.json').read_text())['staged']
for item in suppliers:
 d=json.loads(pathlib.Path(item['receipt']).read_text())
 assert d['exit_code']==0
 assert d['source_sha256']==item['source_sha256']==sha(pathlib.Path(d['source_snapshot']))
 assert d['olean_sha256']==item['olean_sha256']==sha(pathlib.Path(item['local_object']))
 # The immutable accepted snapshot is authoritative; later external WIP is read-only.
probes=json.loads((ROOT/'revision3/PROBES.json').read_text())['runs']
assert len(probes)==4
need={'BoundaryForgeRejectedR3':['Type mismatch',"'change' tactic failed"],
 'TracePassRejectedR3':['BhandleTrace','passBasis'],
 'SelectionReturnRejectedR3':['Type mismatch','transport_eq'], 'RegressionGuardsR3':[]}
for p in probes:
 assert p['exit_code']==p['expected_exit']
 folder=ROOT/p['archive'];log=(folder/'log.txt').read_text()
 assert 'killed=None' in log
 assert 'exit='+str(p['expected_exit']) in log
 assert 'unexpected token' not in log
 for text in need[p['name']]:assert text in log,(p['name'],text)
 source=ROOT/'dev/probe'/(p['name']+'.lean')
 assert sha(source)==sha(folder/(source.name+'.txt'))
e=json.loads((ROOT/'environment/environment.json').read_text())
version=subprocess.run([e['lean'],'--version'],capture_output=True,text=True,check=True).stdout.strip()
assert 'version 4.35.0' in version
out={'status':'R3_COMPILED_CONDITIONAL_SKELETON_REMAINING_GEOMETRY_DESIGN_OPEN',
 'original_theorem_complete':False,'no_geometric_node_proved':True,
 'earlier_files_preserved':len(baseline['files']),'all_earlier_files_unchanged':True,
 'all_owned_r3_declarations_audited':count,'node_solver_statements_printed':12,
 'staged_supplier_modules':len(suppliers),'lean_version':version,
 'accepted':accepted,'all_official_attempts':attempts,'probes':probes,
 'scope':str(ROOT),'validated_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'docs':{n:sha(ROOT/n) for n in ['SKELETON_R3.md','revision3/REPORT.md','revision3/HANDOFF.md']}}
(ROOT/'revision3/VALIDATION_R3.json').write_text(json.dumps(out,indent=2)+'\n')
print('R3_ARTIFACT_AND_PRESERVATION_PASS',len(baseline['files']),count,len(suppliers),'ORIGINAL_THEOREM_INCOMPLETE')
