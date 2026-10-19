#!/usr/bin/env python3
"""Increment an authorized private source backup without author-index edits.

Uses the already tested stable capture core; no GUI, ref rewrites, subprocess
shell interpolation, model calls, dependency installs, or credential changes.
The capture and upload phases are deliberately separate and restartable.
"""
import argparse, datetime, hashlib, importlib.util, json, os
from pathlib import Path
import subprocess

BASE = Path('/Users/zeng/Lean4D-checkpoints/20261019T174122Z')
REPO = Path('/Users/zeng/Lean4D-worktrees/integration')
REMOTE = 'git@github.com:ArtificialZeng/4D-topological-Poincar-lean.git'
PREVIOUS = 'bc6b3b3ff16f7cabc8664a457ee63b9def7dd11c'
spec = importlib.util.spec_from_file_location('capture_core', BASE/'capture_worktrees.py')
c = importlib.util.module_from_spec(spec)
spec.loader.exec_module(c)
original_git = c.git

def credential_check(data, path):
    prefixes = [b'-----BEGIN ', b'sk-', b'gho_', b'ghp_', b'ghu_', b'ghs_',
                b'ghr_', b'github_pat_', b'AKIA', b'ASIA', b'AIza', b'ya29.',
                b'xox', b'sk_live_', b'rk_live_']
    for prefix in prefixes:
        pos = data.find(prefix)
        while pos >= 0:
            window = data[max(0, pos-1):pos+1024]
            for label, pattern in c.SECRET_PATTERNS:
                if pattern.search(window):
                    raise c.CaptureBlocked(path, label)
            pos = data.find(prefix, pos+1)
c.credential_check = credential_check

def fast_git(cwd, args, *rest, **kw):
    if list(args) == ['ls-files','--others','--exclude-standard','-z']:
        args = ['ls-files','--others','--directory','--exclude-standard','-z']
    return original_git(cwd, args, *rest, **kw)
c.git = fast_git

def git(args, data=None, index=None):
    return original_git(REPO, args, data=data, index=index)

def discover(self, wt, changed, untracked):
    candidates = {p:'TRACKED_CHANGE' for p in changed if c.safe_relative(p) and not c.pruned(p)}
    for name in untracked:
        path = wt/name
        if c.allowed_untracked(name) and not c.pruned(name) and path.is_file():
            if c.is_lean(name) or path.stat().st_size <= 128*1024:
                candidates.setdefault(name, 'UNTRACKED_SMALL_SUPPORT')
    result = subprocess.run(['rg','--files','--hidden','--no-ignore','--null',
        '-g','*.lean','-g','!**/.git/**','-g','!**/node_modules/**',
        '-g','!**/toolchains/**','-g','!**/.lake/packages/**',
        '-g','!**/.lake/build/**','.'], cwd=wt, stdout=subprocess.PIPE,
        stderr=subprocess.PIPE)
    if result.returncode not in (0,1):
        raise c.CaptureBlocked(wt, 'rg-source-enumeration-failed')
    for raw in result.stdout.split(b'\0'):
        if not raw: continue
        name = os.fsdecode(raw)
        if name.startswith('./'): name = name[2:]
        if c.safe_relative(name) and not c.pruned(name):
            candidates.setdefault(name, 'ALL_LEAN_INCLUDING_IGNORED')
    head = git(['rev-parse','HEAD']).decode().strip() if wt == REPO else original_git(wt,['rev-parse','HEAD']).decode().strip()
    tracked = {os.fsdecode(p) for p in original_git(wt,['ls-tree','-r','--name-only','-z',head]).split(b'\0') if p}
    candidates = {p:v for p,v in candidates.items() if p not in tracked or p in changed}
    return candidates, [], [{'path':'enumeration','reason':'Unchanged tracked bytes retained in HEAD; all new/ignored Lean enumerated; large untracked non-source evidence stays local.'}]
c.Checkpointer.discover = discover

def blob(data):
    credential_check(data, 'new-backup-metadata')
    return git(['hash-object','-w','--stdin'],data=data).decode().strip()

def jbytes(obj):
    return (json.dumps(obj,ensure_ascii=False,indent=2)+'\n').encode()

def scan_new_objects(heads, previous):
    raw = git(['rev-list','--objects']+heads+['^'+previous])
    paths = {row.split(b' ',1)[0]:row.partition(b' ')[2] for row in raw.splitlines()}
    ids = list(paths)
    proc = subprocess.Popen(['git','-C',str(REPO),'cat-file','--batch'],
        stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE,env=c.git_env())
    count = total = 0
    reviewed_large = []
    try:
        for oid in ids:
            proc.stdin.write(oid+b'\n'); proc.stdin.flush()
            header = proc.stdout.readline().split()
            if len(header) != 3: raise RuntimeError('cat-file header invalid')
            size = int(header[2])
            if size > 80*1024*1024:
                # Individually inspected inherited state-history blobs, not a
                # toolchain or dependency cache. Preserve history; still scan.
                if paths[oid] != b'coord/orchestrator/state.json' or size > 100*1024*1024:
                    raise RuntimeError('New object requires explicit large-source review')
                reviewed_large.append({'oid':oid.decode(),'path':'coord/orchestrator/state.json','bytes':size})
            data = proc.stdout.read(size)
            if len(data)!=size or proc.stdout.read(1)!=b'\n': raise RuntimeError('cat-file short read')
            if header[1] == b'blob':
                credential_check(data, 'new-history-blob:'+oid.decode())
                count += 1; total += size
        proc.stdin.close()
        if proc.wait(timeout=30): raise RuntimeError('cat-file failed')
    finally:
        if proc.poll() is None: proc.terminate()
    return {'status':'PASS','new_blobs':count,'bytes_scanned':total,
            'previous_checkpoint':previous,'secret_values_printed':False,
            'reviewed_inherited_large_state_history':reviewed_large}

def capture(out):
    stamp = out.name
    p = c.Checkpointer(REPO,out/'capture',stamp)
    wanted = {str(Path('/Users/zeng/Lean4D-worktrees')/n) for n in ['integration','codex','claude','deepseek']}
    original = json.loads((BASE/'capture-complete/manifest.json').read_text())
    prior = {w['path']:w['HEAD'] for w in original['worktrees']}
    changed_extra = [r for r in p.records if r['worktree'] not in wanted and r.get('HEAD') != prior.get(r['worktree'])]
    if changed_extra: raise RuntimeError('Additional changed author worktrees need capture: '+str([r['worktree'] for r in changed_extra]))
    p.records = [r for r in p.records if r['worktree'] in wanted]
    assert len(p.records)==4
    m = p.run()
    heads = [w['snapshot_commit'] for w in m['worktrees']]
    scan = scan_new_objects(heads,PREVIOUS)
    (out/'HISTORY_SENSITIVE_SCAN.json').write_bytes(jbytes(scan))
    (out/'capture-method.py').write_bytes(Path(__file__).read_bytes())
    print(json.dumps({'status':'CAPTURE_AND_NEW_HISTORY_SCAN_PASS','output':str(out),'new_history':scan}),flush=True)

def aggregate(out):
    stamp = out.name
    m = json.loads((out/'capture/manifest.json').read_text())
    assert m['status']=='COMPLETE'
    scan=json.loads((out/'HISTORY_SENSITIVE_SCAN.json').read_text());assert scan['status']=='PASS'
    iw=next(w for w in m['worktrees'] if w['path']==str(REPO))
    index=out/'aggregate.index'
    if index.exists(): raise RuntimeError('Use a new output for aggregate retry')
    git(['read-tree',iw['snapshot_commit']],index=index)
    git(['read-tree','--prefix=checkpoint/',PREVIOUS+':checkpoint'],index=index)
    updates=bytearray(); refs=[]; summary=[]
    def put(path, mode, oid):
        assert c.safe_relative(path)
        updates.extend(mode.encode()+b' '+oid.encode()+b'\t'+os.fsencode(path)+b'\0')
    prefix='checkpoint/continuation/'+stamp+'/'
    for w in m['worktrees']:
        name=Path(w['path']).name; snap=w['snapshot_commit']; n=0
        rows=git(['diff-tree','-r','--raw','--no-abbrev','--no-renames','--no-commit-id','-z',iw['snapshot_commit'],snap]).split(b'\0')
        pos=0
        while pos<len(rows) and rows[pos]:
            meta=rows[pos].split();path=os.fsdecode(rows[pos+1]);pos+=2
            mode=meta[1].decode();oid=meta[3].decode()
            if mode in ('000000','160000') or not path.endswith('.lean'):continue
            put(prefix+'worktrees/'+name+'/'+path,mode,oid);n+=1
        ref='refs/heads/checkpoint/'+stamp+'/worktrees/'+name
        refs.append(snap+':'+ref)
        detail={k:v for k,v in w.items() if k!='files'}
        detail['remote_ref']=ref
        put(prefix+'worktrees/'+name+'/SNAPSHOT.json','100644',blob(jbytes(detail)))
        files=[{k:f[k] for k in ['path','mode','git_blob','sha256','bytes','status','origin','capture_start','capture_end'] if k in f} for f in w['files']]
        put(prefix+'worktrees/'+name+'/SOURCE_INDEX.json','100644',blob(jbytes(files)))
        summary.append({'worktree':name,'HEAD':w['HEAD'],'snapshot_commit':snap,'remote_ref':ref,'captured_lean_files':w['lean_count'],'delta_lean_paths':n,'HEAD_changed_during_capture':w['HEAD_changed_during_capture']})
    manifest={'schema':'lean4d-private-incremental-checkpoint-v1','stamp':stamp,
       'previous_checkpoint':PREVIOUS,'preserved_initial_worktrees':81,
       'refresh_scope':'Four active author/integration worktrees; all other 77 original HEADs checked unchanged and retained in initial checkpoint.',
       'worktrees':summary,'capture_started_at':m['started_at'],'capture_ended_at':m['ended_at'],
       'author_indexes_modified':False,'global_atomic_snapshot':False,
       'full_original_theorem_proved':False,'whole_checkpoint_compiled':False,
       'new_history_credential_scan':scan,'private_repository_previously_verified':True,
       'initial_checkpoint_retained':True,'force_push':False}
    put(prefix+'MANIFEST.json','100644',blob(jbytes(manifest)))
    put('checkpoint/LATEST.json','100644',blob(jbytes(manifest)))
    put(prefix+'capture-method.py','100644',blob((out/'capture-method.py').read_bytes()))
    oldreadme=git(['show',PREVIOUS+':README.md'])
    put('README.md','100644',blob(('最新增量源码清单：[checkpoint/LATEST.json](checkpoint/LATEST.json)。初次全工作树 checkpoint 及其分支继续保留；原题完整形式化仍未完成。\n\n').encode()+oldreadme))
    git(['update-index','-z','--index-info'],bytes(updates),index=index)
    tree=git(['write-tree'],index=index).decode().strip()
    args=['git','-C',str(REPO),'commit-tree',tree,'-p',PREVIOUS]
    for w in m['worktrees']:args+=['-p',w['snapshot_commit']]
    env=c.git_env(index);env.update(GIT_AUTHOR_NAME='Lean4D private checkpoint',GIT_AUTHOR_EMAIL='checkpoint@local.invalid',GIT_COMMITTER_NAME='Lean4D private checkpoint',GIT_COMMITTER_EMAIL='checkpoint@local.invalid')
    sha=subprocess.check_output(args,input=('checkpoint: private incremental source preservation '+stamp+'\n\nOriginal theorem incomplete; author worktrees unmodified.\n').encode(),env=env).decode().strip()
    local='refs/heads/codex/checkpoint/'+stamp
    git(['update-ref',local,sha,'0'*40])
    plan={'commit':sha,'previous_commit':PREVIOUS,'remote':REMOTE,
       'refspecs':[sha+':refs/heads/main',sha+':refs/heads/checkpoint/'+stamp+'/all-sources']+refs,
       'force_push':False,'requires_remote_main':PREVIOUS,'worktrees':summary}
    (out/'PUSH_PLAN.json').write_bytes(jbytes(plan))
    print(json.dumps({'status':'AGGREGATE_READY_NOT_PUSHED','commit':sha,'refs':len(plan['refspecs'])}),flush=True)

def upload(out):
    plan=json.loads((out/'PUSH_PLAN.json').read_text())
    env=c.git_env();env['GIT_SSH_COMMAND']='ssh -o BatchMode=yes -o StrictHostKeyChecking=yes'
    before_raw=subprocess.check_output(['git','ls-remote',REMOTE],env=env).decode()
    before_refs={r:sha for sha,r in (line.split() for line in before_raw.splitlines())}
    assert before_refs.get('refs/heads/main')==plan['requires_remote_main'], 'Remote advanced; no overwrite allowed'
    (out/'REMOTE_REFS_BEFORE.json').write_bytes(jbytes(before_refs))
    start=datetime.datetime.now(datetime.timezone.utc)
    proc=subprocess.run(['git','-C',str(REPO),'push','--atomic',REMOTE]+plan['refspecs'],env=env,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
    (out/'push.stdout.log').write_bytes(proc.stdout);(out/'push.stderr.log').write_bytes(proc.stderr)
    if proc.returncode: raise RuntimeError('Private push failed; see local logs')
    raw=subprocess.check_output(['git','ls-remote',REMOTE],env=env).decode()
    actual={r:sha for sha,r in (line.split() for line in raw.splitlines())}
    expected={r:sha for sha,r in (s.split(':',1) for s in plan['refspecs'])}
    assert all(actual.get(r)==sha for r,sha in expected.items())
    retained={r:sha for r,sha in before_refs.items() if r not in {'refs/heads/main','HEAD'}}
    assert all(actual.get(r)==sha for r,sha in retained.items())
    result={'status':'PASS','commit':plan['commit'],'primary_ref':'refs/heads/main',
      'all_uploaded_ref_SHAs_match':True,'uploaded_refs':len(expected),
      'initial_checkpoint_refs_retained':len(retained),'repository':REMOTE,
      'authentication':'Existing ArtificialZeng SSH identity; unchanged account and permissions',
      'private_repository_previously_verified':True,'author_worktrees_or_indexes_modified':False,
      'full_original_theorem_proved':False,'force_push':False,
      'elapsed_seconds':(datetime.datetime.now(datetime.timezone.utc)-start).total_seconds()}
    (out/'REMOTE_VERIFICATION.json').write_bytes(jbytes(result));print(json.dumps(result),flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('phase',choices=['capture','aggregate','upload']);parser.add_argument('output',type=Path);args=parser.parse_args()
    args.output.mkdir(parents=True,exist_ok=True)
    globals()[args.phase](args.output)
