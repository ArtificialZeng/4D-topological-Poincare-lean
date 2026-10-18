import os,json,pathlib,subprocess,hashlib,time
w=pathlib.Path(__file__).resolve().parent
r=w.parents[2]
b=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
lean=b/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
prefix=[r/'research/git_codex/pure_end_corridor_consumer/formal_01/objects',r/'research/git_codex/punctured_radial_stem_family/formal_01/objects',r/'research/git_codex/pure_end_corridor_consumer/formal_01/old_objects']
i=1
while (w/f'dev_{i:02}').exists():i+=1
out=w/f'dev_{i:02}';out.mkdir()
s=out/'PuncturedRegularRayFamily.lean';s.write_bytes((w/'sources/PuncturedRegularRayFamily.lean').read_bytes())
env={**os.environ,'LEAN_PATH':':'.join(map(str,prefix))}
cmd=[str(lean),'-o',str(out/'PuncturedRegularRayFamily.olean'),str(s)]
t=time.time();p=subprocess.run(cmd,env=env,cwd=out,capture_output=True,text=True)
(out/'compile.log').write_text(p.stdout+p.stderr)
rec={'command':cmd,'LEAN_PATH':env['LEAN_PATH'],'source_sha256':hashlib.sha256(s.read_bytes()).hexdigest(),'exit':p.returncode,'seconds':time.time()-t}
(out/'run.json').write_text(json.dumps(rec,indent=2)+'\n')
print(json.dumps(rec));print(p.stdout+p.stderr)
