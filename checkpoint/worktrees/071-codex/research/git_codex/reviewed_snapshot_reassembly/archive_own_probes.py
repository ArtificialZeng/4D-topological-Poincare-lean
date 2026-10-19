"""Archive only three terminated, unaccepted probes created by this task.
Preserve every tracked byte/index and stage patch in durable Git checkpoints;
require no unstaged, untracked or ignored files. Never touch a kernel receipt.
"""
from pathlib import Path
import hashlib, json, os, shutil, stat, subprocess, sys
ROOT=Path('/Users/zeng/Lean4D-worktrees/integration')
sys.path.insert(0,str(ROOT/'tools'))
from proof_orchestrator.core import Engine
from proof_orchestrator import validation as v
NAMES=('reviewed-snapshot-1tcp0zeu','reviewed-snapshot-5k4qhfru','reviewed-snapshot-kdr3x8ut')
def physical_tracked_snapshot(w):
    flags=v._git(w,'ls-files','-v','-z').stdout.split(b'\0')
    assert all(not row or row[:2]==b'H ' for row in flags), 'Hidden index flags forbidden'
    algorithm=v._git(w,'rev-parse','--show-object-format').stdout.decode().strip()
    assert algorithm in {'sha1','sha256'}
    checked_parents=set(); rows=[]
    for row in v._git(w,'ls-files','--stage','-z').stdout.split(b'\0'):
        if not row: continue
        entry, raw_path=row.split(b'\t',1)
        mode, oid, stage=entry.decode().split()
        assert stage=='0' and mode in {'100644','100755','120000'}
        rel=raw_path.decode();v._relative(rel);p=w/rel
        for i in range(len(Path(rel).parts)):
            parent=w.joinpath(*Path(rel).parts[:i])
            if parent not in checked_parents:
                assert stat.S_ISDIR(parent.lstat().st_mode), str(parent)
                checked_parents.add(parent)
        st=p.lstat()
        if mode=='120000':
            assert stat.S_ISLNK(st.st_mode), rel
            data=os.fsencode(os.readlink(p))
        else:
            assert stat.S_ISREG(st.st_mode), rel
            assert bool(st.st_mode & stat.S_IXUSR)==(mode=='100755'), rel
            data=p.read_bytes()
        digest=hashlib.new(algorithm,b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
        assert digest==oid, ('Physical tracked bytes differ from index',rel)
        rows.append({'path':rel,'git_mode':mode,'oid':oid,'physical_mode':stat.S_IMODE(st.st_mode)})
    return rows
e=Engine(ROOT/'coord/orchestrator/config.json')
with e.lock():
    assert not e.state['jobs'], 'Active orchestration jobs; defer archive'
    for name in NAMES:
        run=e.runtime/name; w=run/'worktree'
        assert w.is_dir() and not w.is_symlink()
        assert not (run/'receipt.json').exists(), 'Never archive accepted/kernel gate worktrees'
        assert not (run/'objects').exists()
        assert v._common(w)==v._common(ROOT)
        assert not v._git(w,'diff','--name-only').stdout
        assert not v._git(w,'ls-files','--others','--exclude-standard').stdout
        assert not v._git(w,'ls-files','--others','--ignored','--exclude-standard').stdout
        physical=physical_tracked_snapshot(w)
        (run/'preserved-physical-tracked.json').write_text(json.dumps(physical,indent=2)+'\n')
        head=v._git(w,'rev-parse','HEAD').stdout.decode().strip()
        tree=v._git(w,'write-tree').stdout.decode().strip()
        patch=v._git(w,'diff','--cached','--binary','--full-index','--no-ext-diff','--no-textconv').stdout
        (run/'preserved-staged.patch').write_bytes(patch)
        idx=Path(v._git(w,'rev-parse','--git-path','index').stdout.decode().strip())
        if not idx.is_absolute(): idx=w/idx
        shutil.copy2(idx,run/'preserved.index')
        env=v._env();env.update(GIT_AUTHOR_NAME='Codex proof engineer',GIT_AUTHOR_EMAIL='codex@local.invalid',GIT_COMMITTER_NAME='Codex proof engineer',GIT_COMMITTER_EMAIL='codex@local.invalid')
        p=subprocess.run(['git','--no-replace-objects','-C',str(w),'commit-tree',tree,'-p',head],input=('Preserve unaccepted terminated probe '+name+'\n').encode(),env=env,capture_output=True,check=True,timeout=60)
        snapshot=p.stdout.decode().strip();ref='refs/checkpoints/unaccepted-probes/'+name
        v._git(ROOT,'update-ref',ref,snapshot,'0'*40)
        record={'original_head':head,'original_index_tree':tree,'snapshot_commit':snapshot,'durable_ref':ref,'original_path':str(w),'staged_patch_sha256':hashlib.sha256(patch).hexdigest(),'index_sha256':hashlib.sha256((run/'preserved.index').read_bytes()).hexdigest(),'unstaged_untracked_ignored_files':0,'kernel_receipt_existed':False,'mathematical_acceptance':False,'removed_checkout':False}
        f=run/'archive.json';f.write_text(json.dumps(record,indent=2)+'\n')
        assert physical_tracked_snapshot(w)==physical
        # The destination commit has exactly the current index and filesystem tree.
        v._git(w,'switch','--detach',snapshot)
        assert not v._git(w,'status','--porcelain','-z').stdout
        assert v._git(w,'rev-parse','HEAD^{tree}').stdout.decode().strip()==tree
        assert physical_tracked_snapshot(w)==physical
        v._git(ROOT,'worktree','remove',str(w))  # clean checkout; no force or history deletion
        record['removed_checkout']=True;f.write_text(json.dumps(record,indent=2)+'\n')
        (run/'RESTORE.md').write_text('All tracked bytes remain at '+ref+'. The original staged/unstaged state can be restored by creating this exact worktree path at '+head+' and applying preserved-staged.patch with git apply --index. No kernel receipt was removed.\n')
        print(json.dumps(record),flush=True)
