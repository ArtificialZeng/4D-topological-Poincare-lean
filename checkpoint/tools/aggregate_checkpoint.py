#!/usr/bin/env python3
"""Create an auditable source checkpoint in the existing object database.
No author index/worktree changes. Never push or change an existing ref.
"""
import datetime, hashlib, json, os, pathlib, re, subprocess

REPO = pathlib.Path('/Users/zeng/Lean4D-worktrees/integration')
BASE = pathlib.Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/.git/private-checkpoints')
OUT = pathlib.Path((BASE / 'CURRENT').read_text().strip())
STAMP = OUT.name
ENV = dict(os.environ, GIT_OPTIONAL_LOCKS='0')
for key in ['GIT_INDEX_FILE', 'GIT_DIR', 'GIT_WORK_TREE']:
    ENV.pop(key, None)

def git(args, data=None, index=None):
    env = ENV.copy()
    if index:
        env['GIT_INDEX_FILE'] = str(index)
    p = subprocess.run(['git', '-C', str(REPO)] + args, input=data,
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env)
    if p.returncode:
        raise RuntimeError('git ' + args[0] + ' failed: ' + p.stderr.decode(errors='replace')[:1500])
    return p.stdout

def blob(data):
    return git(['hash-object', '-w', '--stdin'], data).decode().strip()

def jblob(obj):
    return blob((json.dumps(obj, ensure_ascii=False, indent=2) + '\n').encode())

def label(w, n):
    stem = pathlib.Path(w['path']).name
    if '/.git/proof-orchestrator/' in w['path']:
        stem = 'orchestrator-' + pathlib.Path(w['path']).parent.name
    if stem.startswith('g-p-'):
        stem = 'original-project'
    stem = re.sub('[^A-Za-z0-9_.-]', '-', stem)
    return '%03d-%s' % (n, stem)

def main():
    capture_dir = OUT / 'capture-complete'
    m = json.loads((capture_dir / 'manifest.json').read_text())
    assert m['status'] == 'COMPLETE', m['status']
    auth = json.loads((OUT / 'AUTH_AND_SCOPE.json').read_text())
    assert auth['private_verified'] is True
    scan_path = OUT / 'HISTORY_SENSITIVE_SCAN.json'
    scan = json.loads(scan_path.read_text())
    assert not scan['suspect_paths'], 'Sensitive history scan requires resolution'
    wt = [w for w in m['worktrees'] if w['status'] == 'CAPTURED']
    for w in wt:
        if 'files' not in w and w.get('files_manifest'):
            details=json.loads((capture_dir/w['files_manifest']).read_text())
            w['files']=details['files']
    assert len(wt) == m['worktree_count'], 'Missing worktree snapshot'
    iw = next(w for w in wt if w['path'] == str(REPO))
    primary_base = iw['snapshot_commit']
    index = OUT / 'aggregate.index'
    assert not index.exists(), 'Use a new checkpoint output on a retry'
    git(['read-tree', primary_base], index=index)
    updates = bytearray()
    def put(path, mode, sha):
        assert not path.startswith('/') and '..' not in pathlib.PurePosixPath(path).parts
        updates.extend(mode.encode() + b' ' + sha.encode() + b'\t' + path.encode() + b'\0')
    def text(path, text):
        put(path, '100644', blob(text.encode()))
    source_refs = []
    size_cache = {}
    summary = []
    archive = []
    refs = git(['for-each-ref', '--format=%(refname) %(objectname)', 'refs/heads', 'refs/tags']).decode().splitlines()
    for line in refs:
        ref, sha = line.split(' ', 1)
        if ref.startswith('refs/heads/codex/checkpoint/'):
            continue
        kind = 'branches' if ref.startswith('refs/heads/') else 'tags'
        short = ref.split('/', 2)[2]
        dest = 'refs/heads/checkpoint-history/' + STAMP + '/' + kind + '/' + short
        if kind == 'tags':
            dest = 'refs/tags/checkpoint-history/' + STAMP + '/' + short
        archive.append({'local_ref': ref, 'object': sha, 'remote_ref': dest})
    for n, w in enumerate(wt, 1):
        name = label(w, n)
        snap = w['snapshot_commit']
        raw = git(['diff-tree', '--no-commit-id', '-r', '--raw', '--no-abbrev', '--no-renames', '-z', primary_base, snap])
        rows = raw.split(b'\0'); pos = 0; copied = 0; skip = []
        differences = []
        while pos < len(rows) and rows[pos]:
            meta = rows[pos].split(); path = os.fsdecode(rows[pos+1]); pos += 2
            mode, sha, status = meta[1].decode(), meta[3].decode(), meta[4].decode()
            if mode == '000000':
                continue
            suffix = pathlib.PurePosixPath(path).suffix.lower()
            if mode == '160000':
                skip.append({'path':path,'reason':'gitlink; nested provenance in snapshot manifest'})
                continue
            if suffix != '.lean':
                if path.startswith('coord/orchestrator/') or suffix not in {'.md','.json','.py','.sh','.toml','.txt','.yaml','.yml','.patch','.diff'}:
                    skip.append({'path':path,'reason':'supporting artifact retained on source snapshot branch'})
                    continue
                if sha not in size_cache:
                    size_cache[sha] = int(git(['cat-file','-s',sha]).decode())
                size = size_cache[sha]
                if size > 1024*1024:
                    skip.append({'path':path,'reason':'large evidence retained on source snapshot branch'})
                    continue
            put('checkpoint/worktrees/' + name + '/' + path, mode, sha)
            differences.append({'path':path,'git_blob':sha,'mode':mode})
            copied += 1
        lean_tree = git(['ls-tree','-r','--name-only','-z',snap]).split(b'\0')
        lean_count = sum(p.endswith(b'.lean') for p in lean_tree)
        source_ref = 'refs/heads/checkpoint/' + STAMP + '/worktrees/' + name
        source_refs.append({'snapshot_commit':snap,'remote_ref':source_ref})
        details = {
            k:w.get(k) for k in ['path','branch','HEAD','HEAD_after_capture','HEAD_changed_during_capture',
                'snapshot_commit','snapshot_tree','started_at','ended_at','deleted_paths','nested_repositories','skip_reasons']}
        details.update(remote_ref=source_ref, total_lean_paths_in_snapshot=lean_count,
            delta_files_on_primary=copied, delta_excluded_supporting_artifacts=skip,
            source_status='Backup of accepted, author-compiled and draft sources together; not mathematical acceptance',
            source_differences_from_integration= differences)
        put('checkpoint/worktrees/' + name + '/SNAPSHOT.json', '100644', jblob(details))
        files = []
        for f in w['files']:
            files.append({k:f[k] for k in ['path','mode','git_blob','sha256','bytes','status','origin','capture_start','capture_end'] if k in f})
        put('checkpoint/worktrees/' + name + '/SOURCE_INDEX.json','100644',jblob(files))
        summary.append({'label':name,'worktree':w['path'],'branch':w.get('branch'),'original_HEAD':w['HEAD'],
            'snapshot_commit':snap,'remote_ref':source_ref,'lean_paths':lean_count,'captured_current_files':len(files),
            'delta_files_on_primary':copied,'HEAD_changed_during_capture':w['HEAD_changed_during_capture']})
        print('aggregated', n, '/', len(wt), name, lean_count, 'Lean', flush=True)
    top = {'schema':'lean4d-private-checkpoint-v1','stamp_utc':STAMP,
        'target_repository':'https://github.com/ArtificialZeng/4D-topological-Poincar-lean',
        'private_verified':True,'authentication':'Existing ArtificialZeng SSH identity',
        'capture_start':m['started_at'],'capture_end':m['ended_at'],'global_atomic_snapshot':False,
        'author_indexes_modified':False,'original_branches_rewritten':False,
        'full_original_theorem_proved':False,'whole_checkpoint_compiled':False,
        'proof_status':'Accepted modules, author-verified candidates and drafts coexist. See individual milestone receipts and residual premises.',
        'coverage':'All existing common-repository worktree trees plus captured current edits/untracked/ignored Lean, historical exported Lean, and nested repository Lean/config/license sources. Third-party reference sources are included without claiming authorship.',
        'excluded':'Git internals, toolchains, node_modules, .lake/packages and .lake/build caches, credentials; large untracked non-Lean supporting evidence stays local; all Lean retained. Dependency pins/provenance retained.',
        'worktrees':summary,'original_ref_archives':archive,'history_sensitive_scan':scan,
        'source_file_checksum':'Git blob IDs throughout; SHA-256 for newly captured working bytes in per-worktree SOURCE_INDEX.json',
        'restore':'See checkpoint/RESTORE.md. Remote checkpoint source branches preserve normal original file paths.',
        'milestone_semantics':'This backup commit links snapshots for preservation only. It is not proof integration or final-theorem acceptance.'}
    put('checkpoint/MANIFEST.json','100644',jblob(top))
    put('checkpoint/AUTH_AND_SCOPE.json','100644',jblob(auth))
    text('README.md', '''# Freedman 4D Topological Poincaré — private source checkpoint

这是当前 Lean 研究工程的私有备份，包含 Codex、Claude、DeepSeek 的已提交成果、各工作树未提交源码、历史导出版本、审计和依赖来源。**原始四维拓扑庞加莱定理的完整 Lean 形式化尚未完成。**

本次备份没有把草稿、条件归约或“编译通过”提升为原题完成；各模块状态以自己的证明、编译、公理与数学审查记录为准。

- [本次清单与来源](checkpoint/MANIFEST.json)
- [各工作树差异源码和逐文件校验](checkpoint/worktrees/)
- [恢复说明](checkpoint/RESTORE.md)
- [最新详细进展](docs/PROGRESS_20261020_POST_WHITNEY_AUDIT.md)
- [Whitney / DET 接口审计](research/audit_whitney_20261020/REPORT.md)

根目录保留 integration 工作树的快照。`checkpoint/worktrees/` 保存其他工作树相对 integration 的差异；清单所列的 `checkpoint/...` 分支保留每个工作树的完整原始路径。旧本地分支、原 Git 历史及作者未提交修改均未被覆盖。

备份采用逐文件稳定读取，记录捕获时间和校验值；各作者继续研究，因此它不是跨所有工作树的单一瞬间快照。缓存、工具链及凭据不属于源码备份。参考库源码包含时保留其来源，不计为本项目自产成果。
''')
    text('checkpoint/RESTORE.md', '''# Restore this checkpoint

1. Clone the private repository using your existing authorized GitHub identity:

   `git clone git@github.com:ArtificialZeng/4D-topological-Poincar-lean.git`

2. Read `checkpoint/MANIFEST.json`. The root is the integration working-tree snapshot. Each listed remote `checkpoint/<UTC>/worktrees/<label>` branch contains a complete individual working-tree source snapshot with its original file layout. Use a new checkout/worktree when inspecting a source branch; preserve your existing files.
3. `checkpoint/worktrees/<label>/` contains differences from the integration snapshot, `SNAPSHOT.json` records the original branch/HEAD and source provenance, and `SOURCE_INDEX.json` records captured current byte hashes. Historical original refs are preserved under `checkpoint-history/<UTC>/...`.
4. Use official Lean 4.35.0 (compiler commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc) and the pinned Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The preserved project pins and per-module build scripts take precedence if a historical experiment used another toolchain.
5. Download/rebuild the pinned compiler/dependencies and caches separately. Existing scripts contain local absolute paths; adapt those paths on another machine. Preserved source/evidence and dependency pins do not imply a turnkey clean build of every historical experiment.
6. Drafts, failed attempts and conditional theorems are intentionally preserved. A `sorry` in a historical draft is not an accepted theorem. Keep acceptance separate from archival preservation. The complete original Freedman theorem remains unfinished.

No private credentials, .git internals, package/build caches or installed toolchain binaries are copied into the new source payload. Nested reference Lean/config/license sources are included with provenance; unchanged dependency package caches are omitted.
''')
    for name in ['capture_worktrees.py','capture_worktrees_initial.py','capture_resume.py','capture_finish.py','aggregate_checkpoint.py','capture_tests.log','HISTORY_SENSITIVE_SCAN.json','INCREMENTAL_CAPTURE_TEST.json','CAPTURE_METHODS.json']:
        p=OUT/name
        if p.exists():
            put('checkpoint/tools/' + name,'100644',blob(p.read_bytes()))
    p=pathlib.Path('/tmp/lean4d-backup-COVERAGE.json')
    if p.exists():
        put('checkpoint/COVERAGE.json','100644',blob(p.read_bytes()))
    git(['update-index','-z','--index-info'],bytes(updates),index=index)
    tree=git(['write-tree'],index=index).decode().strip()
    parents=list(dict.fromkeys([primary_base]+[w['snapshot_commit'] for w in wt]+[a['object'] for a in archive if a['local_ref'].startswith('refs/heads/')]))
    env=ENV.copy();env.update(GIT_AUTHOR_NAME='Lean4D private checkpoint',GIT_AUTHOR_EMAIL='checkpoint@local.invalid',GIT_COMMITTER_NAME='Lean4D private checkpoint',GIT_COMMITTER_EMAIL='checkpoint@local.invalid')
    args=['git','-C',str(REPO),'commit-tree',tree]
    for sha in parents:args+=['-p',sha]
    p=subprocess.run(args,input=('checkpoint: private all-worktree Lean source backup '+STAMP+'\n\nPreservation only; original theorem incomplete.\n').encode(),stdout=subprocess.PIPE,stderr=subprocess.PIPE,env=env,check=True)
    commit=p.stdout.decode().strip()
    local_ref='refs/heads/codex/checkpoint/'+STAMP
    git(['update-ref',local_ref,commit,'0'*40])
    for n,s in enumerate(source_refs,1):
        git(['update-ref','refs/checkpoints/'+STAMP+'/sources/'+str(n),s['snapshot_commit'],'0'*40])
    plan={'stamp':STAMP,'commit':commit,'tree':tree,'local_ref':local_ref,'worktrees':len(wt),
        'refspecs':[commit+':refs/heads/main',commit+':refs/heads/checkpoint/'+STAMP+'/all-sources']
          +[s['snapshot_commit']+':'+s['remote_ref'] for s in source_refs]
          +[a['object']+':'+a['remote_ref'] for a in archive],
        'remote':'git@github.com:ArtificialZeng/4D-topological-Poincar-lean.git',
        'force_push':False,'requires_remote_still_empty_before_first_push':True}
    (OUT/'PUSH_PLAN.json').write_text(json.dumps(plan,indent=2)+'\n')
    (OUT/'PRIMARY_MANIFEST.json').write_text(json.dumps(top,indent=2)+'\n')
    print(json.dumps({'primary_checkpoint_commit':commit,'tree':tree,'worktrees':len(wt),'ref_count':len(plan['refspecs']),'push_performed':False}),flush=True)

if __name__=='__main__':main()
