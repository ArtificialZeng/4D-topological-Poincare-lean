from pathlib import Path
from datetime import datetime,timezone
import json,hashlib,subprocess,os,time
W=Path(__file__).resolve().parent;E=W/'evidence'
read=lambda p:json.loads(Path(p).read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert not (W/'FINAL_REVIEW_FREEZE.json').exists()
v=read(E/'verification.json');assert v['status']=='INDEPENDENT_DS016_FRESH1_ALL27_STRICT_STD3_PASS'
controls=read(E/'hashes-after.json');assert controls==read(E/'hashes-before.json')
for p,h in controls.items():assert sha(p)==h,('final input drift',p)
for p,h in read(E/'fresh-native-after-audit.json').items():assert sha(p)==h
for p,q in read(E/'namespace-aliases.json').items():assert str(Path(p).resolve(strict=True))==q
# Read-only real parser/native-header confirmation, with no source recompilation.
H=W/'HeaderScan.lean';H.write_bytes((W.parent/'radial_family_joint_bank/HeaderScan.lean').read_bytes())
fresh=read(E/'fresh-source-object-pairs.json')['PushOffConjugation'];input=W/'header-input.tsv';input.write_text('PushOffConjugation\t'+fresh['source']+'\t'+fresh['physical_object']+'\n')
env={k:x for k,x in os.environ.items()if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','LANG','LC_ALL','TZ'}};environment=read(E/'environment.json');env['LEAN_PATH']=environment['LEAN_PATH'];cmd=[environment['tool'],'--run',str(H),str(input)];start=time.monotonic()
log=W/'header-source-native.log'
with log.open('wb')as out:r=subprocess.run(cmd,cwd=W,env=env,stdout=out,stderr=subprocess.STDOUT,timeout=60)
assert r.returncode==0,log.read_text()
source=[];native=[]
for line in log.read_text().splitlines():
 s=line.split('\t')
 if s[0]in{'SOURCE','NATIVE'}:(source if s[0]=='SOURCE'else native).append(s[2:])
assert source==native
post={'status':'SOURCE_NATIVE_FRESH_HEADERS_AND_FINAL_HASHES_FIXED','at':datetime.now(timezone.utc).isoformat(),'controlled_input_hashes':len(controls),'source_native_header_equal':True,'header_reader_argv':cmd,'header_reader_exit':r.returncode,'header_reader_seconds':time.monotonic()-start,'header_log_sha256':sha(log),'no_source_recompile_at_finalization':True}
for p,h in controls.items():assert sha(p)==h
for p,h in read(E/'fresh-native-after-audit.json').items():assert sha(p)==h
(W/'FINAL_POSTCHECK.json').write_text(json.dumps(post,indent=2)+'\n')
result=dict(v,proof_author='DeepSeek; model explicitly documented by root runtime intake',reviewer='Codex internal nonauthor /root/proper_joint_review',
 raw_verification_sha256=sha(E/'verification.json'),report_sha256=sha(W/'REPORT.md'),author_final_sha256=read(W/'SOURCE_FREEZE.json')['author_final_sha256'],
 semantic_review_pass=True,source_native_fresh_headers_equal=True,no_source_repair=True,no_Git_or_shared_mutation=True,whole_hole_or_total_regular_family_producer_claimed=False)
(W/'verification.json').write_text(json.dumps(result,indent=2)+'\n')
files={}
for p in sorted(W.rglob('*')):
 if p.is_symlink()or p.name=='FINAL_REVIEW_FREEZE.json'or'__pycache__'in p.parts:continue
 if p.is_file():files[str(p.relative_to(W))]={'sha256':sha(p),'bytes':p.stat().st_size}
f={'status':result['status'],'verification_sha256':sha(W/'verification.json'),'regular_files':len(files),'files':files,'root_acceptance_claimed':False,'proof_author':'DeepSeek','reviewer_is_source_author':False}
(W/'FINAL_REVIEW_FREEZE.json').write_text(json.dumps(f,indent=2)+'\n')
print(json.dumps({'regular_files':len(files),'verification_sha256':sha(W/'verification.json'),'raw_verification_sha256':sha(E/'verification.json'),'final_freeze_sha256':sha(W/'FINAL_REVIEW_FREEZE.json')},indent=2))
