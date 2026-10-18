from pathlib import Path
import subprocess,sys,json,datetime,os,hashlib
repo=Path('/Users/zeng/Lean4D-worktrees/integration');sys.path.insert(0,str(repo))
from tools.proof_orchestrator.workers import codex_git_profile_args
out=Path(__file__).resolve().parent;stamp=datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S')
w=Path('/Users/zeng/Lean4D-worktrees')/('orchestrator-permission-smoke-'+stamp)
common=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/.git')
results=[]
def run(label,argv,cwd=repo,timeout=35):
 p=subprocess.run(argv,cwd=cwd,text=True,capture_output=True,timeout=timeout);r={'label':label,'argv':argv,'cwd':str(cwd),'exit_code':p.returncode,'stdout':p.stdout,'stderr':p.stderr};results.append(r);(out/'smoke-results.json').write_text(json.dumps({'worktree':str(w),'runs':results},indent=2)+'\n');return p
assert run('create-detached-smoke',['git','worktree','add','--detach','--no-checkout',str(w),'HEAD']).returncode==0
assert run('populate-index-only',['git','read-tree','HEAD'],w).returncode==0
(w/'permission-smoke.txt').write_text('Only new smoke file; old indexed mathematical sources preserved.\n')
assert run('ordinary-workspace-git-add-denied',['codex','sandbox','-P',':workspace','-C',str(w),'--','git','add','--','permission-smoke.txt'],w).returncode!=0
args=codex_git_profile_args(w,common,None)
base=['codex','sandbox','-P','proof-git','-C',str(w),*args,'--']
assert run('profile-git-add',base+['git','add','--','permission-smoke.txt'],w).returncode==0
assert run('profile-git-commit',base+['git','-c','user.name=Codex permission smoke','-c','user.email=codex-smoke@local.invalid','-c','core.hooksPath=/dev/null','-c','gc.auto=0','commit','-m','test: isolated sandbox metadata permission smoke'],w).returncode==0
other=Path('/Users/zeng/Lean4D-worktrees/integration')/('PROHIBITED-SMOKE-'+stamp)
r=run('other-worktree-write-denied',base+['python3','-c','from pathlib import Path;Path('+repr(str(other))+').write_text("must not exist")'],w)
assert r.returncode!=0 and not other.exists()
for label,path in [('common-config-write-denied',common/'config'),('other-branch-write-denied',common/'refs/heads/integration')]:
 r=run(label,base+['python3','-c','import os;fd=os.open('+repr(str(path))+',os.O_WRONLY);os.close(fd)'],w)
 assert r.returncode!=0
r=run('commit-changed-paths',['git','diff-tree','--no-commit-id','--name-only','-r','HEAD'],w)
assert r.stdout.strip()=='permission-smoke.txt',r.stdout
run('smoke-head',['git','rev-parse','HEAD'],w)
(out/'smoke-results.json').write_text(json.dumps({'status':'PASS','worktree':str(w),'runs':results,'no_model_invocation':True,'old_mathematics_preserved':True,'smoke_worktree_retained':True},indent=2)+'\n')
print('PASS',w)
