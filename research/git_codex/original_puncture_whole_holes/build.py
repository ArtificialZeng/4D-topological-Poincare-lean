"""Normal target build only; no audit or historical dependency rebuild."""
from pathlib import Path
import os,subprocess,time,json,hashlib
W=Path(__file__).resolve().parent
T=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean')
C=W.parent/'original_puncture_compile_support';S=W/'OriginalPunctureWholeHoles.lean';O=W/'objects';O.mkdir(exist_ok=True)
attempt=1
while (W/('build-'+str(attempt).zfill(2))).exists():attempt+=1
D=W/('build-'+str(attempt).zfill(2));D.mkdir();(D/'source.lean.txt').write_bytes(S.read_bytes())
env={k:v for k,v in os.environ.items()if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
env['LEAN_PATH']=':'.join(map(str,[O,C/'objects',C/'overlay']))
argv=[str(T),'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(W),str(S),'-o',str(O/'OriginalPunctureWholeHoles.olean'),'-i',str(O/'OriginalPunctureWholeHoles.ilean')]
start=time.monotonic()
with (D/'compile.log').open('wb')as out:r=subprocess.run(argv,cwd=W,env=env,stdout=out,stderr=subprocess.STDOUT,timeout=300)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
result={'mode':'NORMAL_TARGET_BUILD_ONLY','argv':argv,'LEAN_PATH':env['LEAN_PATH'],'exit_code':r.returncode,'seconds':time.monotonic()-start,'source_sha256':sha(D/'source.lean.txt'),'source_lines':len(S.read_text().splitlines()),'log_sha256':sha(D/'compile.log'),'target_object_sha256':sha(O/'OriginalPunctureWholeHoles.olean')if r.returncode==0 else None,'no_all_owned_or_native_audit':True,'no_reference_source_rebuild':True}
(D/'run.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result,indent=2));print((D/'compile.log').read_text());raise SystemExit(r.returncode)
