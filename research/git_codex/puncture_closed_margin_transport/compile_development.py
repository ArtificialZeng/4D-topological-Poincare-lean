from pathlib import Path
import os,subprocess,json,hashlib,sys
w=Path(__file__).resolve().parent;d=w/'development'/sys.argv[1]
assert not d.exists();(d/'objects').mkdir(parents=True)
s=w/'sources/PunctureClosedMargin.lean';(d/s.name).write_bytes(s.read_bytes())
T='/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
env={k:v for k,v in os.environ.items()if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','TMP','TEMP','LANG','LC_ALL','LC_CTYPE','TZ'}}
env['LEAN_PATH']=str(w.parent/'centered_fresh_reference_gate/fresh_gate_02/objects')
a=[T,'-DautoImplicit=false','-DmaxHeartbeats=4000000','--root='+str(s.parent),str(s),'-o',str(d/'objects/PunctureClosedMargin.olean'),'-i',str(d/'objects/PunctureClosedMargin.ilean')]
(d/'command.json').write_text(json.dumps({'argv':a,'LEAN_PATH':env['LEAN_PATH']},indent=2)+'\n')
with(d/'compile.log').open('wb')as log:r=subprocess.run(a,env=env,stdout=log,stderr=subprocess.STDOUT)
(d/'receipt.json').write_text(json.dumps({'actual_exit_code':r.returncode,'source_sha256':hashlib.sha256(s.read_bytes()).hexdigest(),'output_bytes':(d/'compile.log').stat().st_size,'log_sha256':hashlib.sha256((d/'compile.log').read_bytes()).hexdigest(),'role':'DEVELOPMENT_NOT_FORMAL'},indent=2)+'\n')
print(r.returncode);print((d/'compile.log').read_text())
sys.exit(r.returncode)
