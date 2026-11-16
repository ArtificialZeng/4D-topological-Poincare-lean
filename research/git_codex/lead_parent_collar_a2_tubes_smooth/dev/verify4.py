"""Verify final continuation-4 receipts without launching Lean."""
from pathlib import Path
import datetime, hashlib, json, re, subprocess, sys
root = Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
check = subprocess.run([sys.executable, str(root/'dev/check_receipts4.py')], cwd=root, text=True, capture_output=True)
assert check.returncode == 0, check.stdout + check.stderr
mods = ['PCTSEdgePreflight','PCTSEdgeSmooth','PCTSEdgeDeriv','PCTSEdgeCoords',
        'PCTSEdgeMembership','PCTSEdgeFormula','PCTSPortInverse','PCTSEdgeInvertible',
        'PCTSEdgeCompat','PCTSInteger','PCTSOutsideEdge','PCTSConeBoth',
        'PCTSPiecePackages','PCTSSmoothAll','PCTSMain4','PCTSAudit4']
rows = []
for m in mods:
    receipts = sorted((root/'build').glob(m+'-*.json'))
    assert len(receipts) == 1 and receipts[0].name == m+'-001.json', m
    p = receipts[0]
    r = json.loads(p.read_text())
    src = root/'source'/(m+'.lean')
    assert r['exit_code'] == 0 and r['watchdog_kill'] is None, m
    assert sha(src) == r['source_sha256'] == r['source_sha256_after'] == r['source_snapshot_sha256'], m
    assert sha(r['source_snapshot']) == r['source_snapshot_sha256'], m
    for pathkey, hashkey in [('olean_path','olean_sha256'),('log_path','log_sha256'),('environment','environment_sha256')]:
        assert sha(r[pathkey]) == r[hashkey], (m,pathkey)
    assert r['peak_rss_kb'] <= 8*1048576, m
    lines = len(src.read_text().splitlines())
    assert lines <= 300, m
    assert not re.search(r'\b(?:sorry|admit|sorryAx|native_decide|implemented_by)\b|^\s*(?:axiom|unsafe\s+def|partial\s+def)\b', src.read_text(), re.M), m
    probes = []
    start = datetime.datetime.fromisoformat(r['started_at']).timestamp()
    for d in sorted((root/'dev/probe/runs').glob('*-'+m)):
        snap = d/(m+'.lean.txt')
        log = d/'log.txt'
        if snap.exists() and sha(snap) == sha(src) and log.exists() and re.search(r'exit=0 killed=None',log.read_text()):
            assert log.stat().st_mtime <= start, (m,'probe after official')
            probes.append(d.name)
    assert probes, (m,'missing successful pre-build probe')
    rows.append({'module':m,'official_attempt':'001','exit_code':0,'watchdog_kill':None,
                 'receipt':str(p),'receipt_sha256':sha(p),'source_sha256':sha(src),
                 'olean_sha256':r['olean_sha256'],'peak_rss_kb':r['peak_rss_kb'],
                 'lines':lines,'matching_successful_prior_probes':probes})
audit = json.loads((root/'build/PCTSAudit4-001.json').read_text())
log = Path(audit['log_path']).read_text()
m = re.search(r'PCTS4_AUDIT_SMOOTHNESS_PRODUCER_PASS modules=(\d+) owned=(\d+) theorems=(\d+) closure=(\d+) axioms=\[propext,\s*Quot.sound,\s*Classical.choice\]',log)
assert m and 'NO_ORIGINAL_POINCARE_COMPLETION' in log, 'audit marker missing'
counts = dict(zip(['proof_modules','owned_declarations','theorems','closure_declarations'],map(int,m.groups())))
counts['axioms'] = ['propext','Quot.sound','Classical.choice']
out = {'status':'COMPLETE_CONDITIONAL_SCOPED_GOAL','original_theorem_complete':False,
       'smoothNegProduced_of_inj_proved':True,
       'smooth_hypotheses':['hJ : junctionSmallTarget','hI : PCA2.FundamentalInjectivityProduced hJ'],
       'A2_hypotheses':['hJ : junctionSmallTarget','hI : PCA2.FundamentalInjectivityProduced hJ','hE : PCA2.EmbProduced hJ'],
       'annular_input_removed':True,'smooth_input_removed':True,'hJ_only_producer_claimed':False,
       'independent_new_semantic_review_or_dependency_rebuild':False,
       'accepted_inputs_unchanged':True,'cumulative_audit':counts,
       'input_binding_count':len(json.loads((root/'INPUT_BINDINGS4.json').read_text())),
       'input_bindings4_sha256':sha(root/'INPUT_BINDINGS4.json'),
       'check_receipts4_sha256':sha(root/'dev/check_receipts4.py'),
       'verify4_sha256':sha(__file__),
       'probe_runs_preserved':len(list((root/'dev/probe/runs').iterdir())),
       'modules':rows}
(root/'VERIFICATION4.json').write_text(json.dumps(out,indent=2)+'\n')
print(check.stdout.strip())
print('PCTS4_FINAL_VERIFIED: 16 new modules; all official 001 exit 0; matching successful prior probes; '+str(counts))
