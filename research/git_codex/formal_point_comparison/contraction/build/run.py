import hashlib,json,os,pathlib,subprocess,sys,time
w=pathlib.Path(__file__).resolve().parent.parent
c=pathlib.Path('/Users/zeng/Lean4D-worktrees/codex/research/git_codex')
e=json.loads((c/'formal_closed_pasting/environment.json').read_text())
env=os.environ.copy()
env['LEAN_PATH']=str(w/'build/objects')+':'+e['LEAN_PATH']+':'+str(c/'formal_disk_comparison/evidence/objects')
module='AmbientFormalContraction'; source=w/(module+'.lean')
cmd=[e['tool'],'-DautoImplicit=false','--root='+str(w),str(source),'-o',str(w/'build/objects'/ (module+'.olean'))]
t=time.monotonic();r=subprocess.run(cmd,cwd=w,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
(w/'build'/(sys.argv[1]+'.log')).write_text(r.stdout)
(w/'build'/(sys.argv[1]+'.json')).write_text(json.dumps(dict(command=cmd,LEAN_PATH=env['LEAN_PATH'],source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),exit_code=r.returncode,seconds=time.monotonic()-t),indent=2))
print(r.stdout);print('EXIT',r.returncode)
