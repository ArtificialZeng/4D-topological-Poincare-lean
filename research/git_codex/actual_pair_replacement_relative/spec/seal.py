from pathlib import Path
import json,hashlib,datetime,re,subprocess
root=Path(__file__).resolve().parent.parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
freeze=json.loads((root/'spec/FREEZE.json').read_text())
assert all(sha(root/p)==v for p,v in freeze['source_sha256'].items())
final=[]
for s in sorted((root/'source').glob('*.lean')):
 receipts=sorted((root/'build').glob(s.stem+'-*.json'));assert receipts,s
 p=receipts[-1]; d=json.loads(p.read_text());assert d['exit_code']==0,(p,d['exit_code'])
 assert d['source_sha256']==sha(s)==d['source_sha256_after']==d['source_snapshot_sha256']
 assert sha(Path(d['source_snapshot']))==sha(s)
 log=Path(d['log_path']);assert sha(log)==d['log_sha256']
 assert not re.search(r'(?i)warning|sorryAx|error:',log.read_text()),log
 final.append(dict(module=s.stem,receipt=str(p.relative_to(root)),exit_code=0,source_sha256=sha(s),log_sha256=sha(log),warnings=0,peak_rss_bytes=d['peak_rss_bytes']))
gate=(root/'build/AuditPairRelative-001.log').read_text()
assert 'ACTUAL_PAIR_RELATIVE_STD3_SAFETY_EXACT_RAW_PASS' in gate
m=re.search(r'ALL\s+(\d+)\s+PRIVATE\s+(\d+)\s+GENERATED\s+(\d+)',gate);assert m
record=dict(task='CX-ACTUAL-PAIR-REPLACEMENT-RELATIVE',verified_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),status='AUTHOR_COMPILED_STD3_SAFETY_EXACT_RAW_PASS',final_receipts=final,owned_declarations=int(m[1]),private=int(m[2]),generated=int(m[3]),standard_axioms=['propext','Classical.choice','Quot.sound'],frozen_target_unchanged=True,retains_original_X2_by_compiled_projection=True,new_hypotheses=[],independent_semantic_review='pending assembled finite cancellation milestone',original_theorem_complete=False,remaining=['Final X→oldLower assembly with both individual ends and common deep threshold','Original psi/Psi suppliers and single-cell/gap normalization','Infinite Casson, embedded framed Whitney, DET, countable proper cancellation, SAME-W product'])
(root/'VERIFICATION.json').write_text(json.dumps(record,indent=2)+'\n')
print('PASS',len(final),'final / ALL',m[1])
