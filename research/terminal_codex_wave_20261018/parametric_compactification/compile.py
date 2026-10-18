import json, os, pathlib, subprocess, sys
root=pathlib.Path(__file__).resolve().parent
record=pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/parallel_codex/edwards_kirby_periodization/cylinder-strip-development/environment.json')
e=json.loads(record.read_text())
source=sys.argv[1] if len(sys.argv)>1 else 'ParametricRadialCompactification.lean'
log=root/'logs'/(pathlib.Path(source).stem+'.log')
env=dict(os.environ, LEAN_PATH=str(root/'objects')+':'+e['LEAN_PATH'])
cmd=[e['tool'], '-o', str(root/'objects'/(pathlib.Path(source).stem+'.olean')), str(root/source)]
(root/'environment.json').write_text(json.dumps({'tool':e['tool'],'cwd':str(root),'native_project':e['cwd'],'LEAN_PATH':env['LEAN_PATH'],'command':cmd,'reference_environment':str(record)},indent=2)+'\n')
p=subprocess.run(cmd,cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
log.write_text(p.stdout)
print(p.stdout,end='')
print('EXIT',p.returncode)
sys.exit(p.returncode)
