from pathlib import Path
import subprocess,os,json,hashlib,time,sys
w=Path(__file__).resolve().parents[1];s=w/'sources/RadialCuspProducer.lean';a=w/'development'/sys.argv[1];a.mkdir();snap=a/s.name;snap.write_bytes(s.read_bytes())
t=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean')
env=dict(os.environ);env['LEAN_PATH']='/Users/zeng/Lean4D-worktrees/codex/research/git_codex/deepseek_ds006_peer/gate_01/evidence/objects'
cmd=[str(t),'-DautoImplicit=false','-DmaxHeartbeats=8000000','--root='+str(w/'sources'),str(s),'-o',str(a/'RadialCuspProducer.olean')]
start=time.monotonic();p=subprocess.run(cmd,env=env,text=True,capture_output=True,timeout=300);out=p.stdout+p.stderr;(a/'compile.log').write_text(out)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
info={'command':cmd,'exit_code':p.returncode,'seconds':time.monotonic()-start,'source_sha256':sha(s),'snapshot_sha256':sha(snap),'log_sha256':sha(a/'compile.log'),'LEAN_PATH':env['LEAN_PATH']};(a/'attempt.json').write_text(json.dumps(info,indent=2)+'\n');print(json.dumps(info,indent=2));print(out)
