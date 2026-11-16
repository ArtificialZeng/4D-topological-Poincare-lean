"""Final receipt and type-log verification; does not launch Lean."""
from pathlib import Path
import datetime,hashlib,json,re,subprocess,sys
root=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
check=subprocess.run([sys.executable,str(root/'dev/check_receipts5.py')],cwd=root,text=True,capture_output=True)
assert check.returncode==0,check.stdout+check.stderr
rows=[]
for m in ['PCTSFinal','PCTSAudit5']:
    ps=sorted((root/'build').glob(m+'-*.json'))
    assert len(ps)==1 and ps[0].name==m+'-001.json',m
    p=ps[0];r=json.loads(p.read_text());src=root/'source'/(m+'.lean')
    assert r['exit_code']==0 and r['watchdog_kill'] is None,m
    assert sha(src)==r['source_sha256']==r['source_sha256_after']==r['source_snapshot_sha256'],m
    assert sha(r['source_snapshot'])==r['source_snapshot_sha256'],m
    for pk,hk in [('olean_path','olean_sha256'),('log_path','log_sha256'),('environment','environment_sha256')]:
        assert sha(r[pk])==r[hk],(m,pk)
    lines=len(src.read_text().splitlines());assert lines<=300,m
    assert r['peak_rss_kb']<=8*1048576,m
    assert (datetime.datetime.fromisoformat(r['finished_at'])-datetime.datetime.fromisoformat(r['started_at'])).total_seconds()<240,m
    probes=[];start=datetime.datetime.fromisoformat(r['started_at']).timestamp()
    for d in sorted((root/'dev/probe/runs').glob('*-'+m)):
        sp=d/(m+'.lean.txt');lp=d/'log.txt'
        if sp.exists() and sha(sp)==sha(src) and lp.exists() and 'exit=0 killed=None' in lp.read_text():
            assert lp.stat().st_mtime<start,(m,'probe order')
            probes.append(d.name)
    assert probes,(m,'missing successful pre-build probe')
    rows.append({'module':m,'official_attempt':'001','exit_code':0,'watchdog_kill':None,
      'receipt':str(p),'receipt_sha256':sha(p),'source_sha256':sha(src),'olean_sha256':r['olean_sha256'],
      'peak_rss_kb':r['peak_rss_kb'],'lines':lines,'matching_successful_prior_probes':probes})
r=json.loads((root/'build/PCTSAudit5-001.json').read_text());log=Path(r['log_path']).read_text()
m=re.search(r'PCTS5_AUDIT_INJECTIVITY_ONLY_GLUE_PASS modules=(\d+) owned=(\d+) theorems=(\d+) closure=(\d+) axioms=\[propext,\s*Quot.sound,\s*Classical.choice\]',log)
assert m and 'ORIGINAL_POINCARE_INCOMPLETE' in log
counts=dict(zip(['proof_modules','owned_declarations','theorems','closure_declarations'],map(int,m.groups())))
counts['axioms']=['propext','Quot.sound','Classical.choice']
types=log[log.index('PCTS5_FINAL_TYPE '):log.index('PCTS5_AUDIT_INJECTIVITY_ONLY_GLUE_PASS')]
assert types.count('PCTS5_FINAL_TYPE ')==9
(root/'FINAL_TYPES5.txt').write_text(types)
b=json.loads((root/'INPUT_BINDINGS5.json').read_text())
v={'status':'COMPLETE_ACCEPTED_THEOREM_COMPOSITION','original_theorem_complete':False,
 'certified_and_ordinary_A2_hypothesis':'PCA2.FundamentalInjectivityProduced junctionSmallTarget_holds',
 'remaining_case_variant':'PCA2.RemainingInjectionCases junctionSmallTarget_holds',
 'three_case_variant_exact_fields':['core_other','cone_local','cone_far'],
 'outside_field_discharged_by':'PCA2.outsideDiagonal_of_gamma PCA2.outsideGammaInjective_holds',
 'new_mathematics_or_case_producers_claimed':False,'independent_dependency_rebuild_or_semantic_review_claimed':False,
 'accepted_prior_nonenvironment_inputs_unchanged':True,
 'authorized_environment_transition':b['authorized_environment_transition'],
 'input_binding_count':len(b['inputs']),'import_graph_modules_bound':len(b['import_graph_modules_bound']),
 'cumulative_audit':counts,'input_bindings5_sha256':sha(root/'INPUT_BINDINGS5.json'),
 'check_receipts5_sha256':sha(root/'dev/check_receipts5.py'),'verify5_sha256':sha(__file__),
 'final_types5_sha256':sha(root/'FINAL_TYPES5.txt'),
 'probe_runs_preserved':len(list((root/'dev/probe/runs').iterdir())),'modules':rows}
(root/'VERIFICATION5.json').write_text(json.dumps(v,indent=2)+'\n')
print(check.stdout.strip())
print('PCTS5_FINAL_VERIFIED: 2 modules official 001 exit 0; nine exact types printed; '+str(counts))
