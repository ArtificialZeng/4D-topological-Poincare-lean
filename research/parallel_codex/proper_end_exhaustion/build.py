from pathlib import Path
import json,os,subprocess,sys
w=Path(__file__).resolve().parent;root=w.parents[2]
tool=root/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
peer=root/'research/parallel_codex/actual_product_consumer_peer_review/evidence/environment.json'
base=json.loads(peer.read_text())['LEAN_PATH'].split(':')
base.insert(0,str(root/'research/parallel_codex/proper_end_transport_peer_review/evidence/objects'))
env=os.environ.copy();env['LEAN_PATH']=':'.join([str(w/'objects')]+base)
(w/'evidence/environment.json').write_text(json.dumps({'LEAN_PATH':env['LEAN_PATH'],'reused_independent_environment':str(peer.relative_to(root)),'new_source_object_prefix':str(w/'objects'),'old_proofs_recompiled':False},indent=2)+'\n')
for name in sys.argv[1:]:
 p=w/name;cmd=[str(tool),'--root='+str(w),str(p),'-o',str(w/'objects'/(p.stem+'.olean'))]
 r=subprocess.run(cmd,cwd=w,env=env,capture_output=True,text=True)
 (w/'evidence'/(p.stem+'.log')).write_text(r.stdout+r.stderr)
 print(p.name,r.returncode,flush=True)
 if r.stdout or r.stderr:print(r.stdout+r.stderr,flush=True)
 if r.returncode:sys.exit(r.returncode)
