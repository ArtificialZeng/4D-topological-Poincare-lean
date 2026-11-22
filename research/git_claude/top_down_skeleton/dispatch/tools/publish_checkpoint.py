#!/usr/bin/env python3
"""Lead tool (2026-11-23): publish branch heads to the PRIVATE GitHub repository as a timestamped checkpoint.

For every branch given:
  * if no blob among the objects it would upload exceeds GitHub's 100 MB file limit, the head is pushed unchanged to
        refs/heads/checkpoint-history/<ts>/branches/<branch>
  * otherwise (GitHub rejects such a push: "GH001: Large files detected ... pre-receive hook declined") a SNAPSHOT
    commit is pushed instead, by the convention of the checkpoints 20261113T175842Z and 20261116T035237Z, to
        refs/heads/checkpoint-history/<ts>/snapshots/<branch>
    tree   = the tree of the head without the oversized files (they stay in the local branch history only)
    parent = the newest snapshot of the branch that is already on the remote
    The snapshot is kept locally under refs/checkpoint-snapshots/<ts>/<branch>. Local history is not touched.

Never forces, never touches the remote main. The full output of every push is kept in push_logs/.
Known oversized files (2026-11-13 on): research/git_codex/lead_placement_contract_r3/FROZEN_TYPES.txt (agent/codex-3,
integration) and research/git_codex/lead_corrected_prefix_comparison/FROZEN_TYPES.txt (agent/codex-desk, integration).

usage: publish_checkpoint.py <ts> <branch> [<branch> ...]
"""
import hashlib, json, os, pathlib, re, subprocess, sys, tempfile, time

REMOTE = 'git@github.com:ArtificialZeng/4D-topological-Poincare-lean.git'
REPO = '/Users/zeng/Lean4D-worktrees/claude'
LIMIT = 100 * 1024 * 1024
HERE = pathlib.Path(__file__).resolve().parent
LOGS = HERE / 'push_logs'
ENV = dict(os.environ, GIT_SSH_COMMAND='ssh -o BatchMode=yes -o ConnectTimeout=30 -o ServerAliveInterval=15 '
                                       '-o ServerAliveCountMax=8')
IDENT = dict(GIT_AUTHOR_NAME='Claude lead (LEAD-011)', GIT_AUTHOR_EMAIL='claude@local.invalid',
             GIT_COMMITTER_NAME='Claude lead (LEAD-011)', GIT_COMMITTER_EMAIL='claude@local.invalid')


def git(*args, stdin=None, env=None, check=True, timeout=3600):
    r = subprocess.run(['git', *args], cwd=REPO, env=env or ENV, input=stdin, capture_output=True, text=True,
                       timeout=timeout)
    if check and r.returncode != 0:
        raise RuntimeError(f'git {" ".join(args[:4])} failed rc={r.returncode}: {(r.stdout + r.stderr)[-800:]}')
    return r


def ls_remote():
    for attempt in range(1, 7):
        r = git('ls-remote', REMOTE, check=False, timeout=180)
        if r.returncode == 0:
            return {l.split('\t')[1]: l.split('\t')[0] for l in r.stdout.splitlines() if '\t' in l}
        time.sleep(10 * attempt)
    raise RuntimeError('ls-remote failed six times: ' + r.stderr[-400:])


def local_commits(shas):
    out = git('cat-file', '--batch-check=%(objectname) %(objecttype)', stdin=''.join(s + '\n' for s in shas)).stdout
    return [l.split()[0] for l in out.splitlines() if l.endswith(' commit')]


def upload_set(commit, known):
    """(objects, oversized blobs {sha: size}) among what a push of `commit` would have to upload."""
    revs = commit + '\n' + ''.join('^' + s + '\n' for s in known)
    names = [l.split(' ', 1)[0] for l in git('rev-list', '--objects', '--stdin', stdin=revs).stdout.splitlines()]
    out = git('cat-file', '--batch-check=%(objectname) %(objecttype) %(objectsize)',
              stdin=''.join(n + '\n' for n in names)).stdout
    big = {}
    for l in out.splitlines():
        sha, typ, size = l.split()
        if typ == 'blob' and int(size) > LIMIT:
            big[sha] = int(size)
    return len(names), big


def sha256_of_blob(sha):
    h = hashlib.sha256()
    p = subprocess.Popen(['git', 'cat-file', 'blob', sha], cwd=REPO, stdout=subprocess.PIPE)
    for chunk in iter(lambda: p.stdout.read(1 << 20), b''):
        h.update(chunk)
    p.wait()
    return h.hexdigest()


def make_snapshot(ts, branch, head, big, remote, known):
    target = f'refs/heads/checkpoint-history/{ts}/snapshots/{branch}'
    local_ref = f'refs/checkpoint-snapshots/{ts}/{branch}'
    have = git('rev-parse', '-q', '--verify', local_ref + '^{commit}', check=False).stdout.strip()
    if have and remote.get(target) == have and f'snapshot of {branch} at {head} ' in git('log', '-1', '--format=%s', have).stdout:
        return have, target, 'already published', []
    prev = prev_ts = None
    if target in remote:                                  # an older snapshot of this same checkpoint: build on it
        prev, prev_ts = remote[target], ts
    else:
        pat = re.compile(r'^refs/heads/checkpoint-history/(\d{8}T\d{6}Z)/snapshots/' + re.escape(branch) + '$')
        older = sorted((m.group(1), sha) for ref, sha in remote.items() for m in [pat.match(ref)] if m and m.group(1) < ts)
        if older:
            prev_ts, prev = older[-1]
    if prev is None:                                      # first snapshot of this branch: nearest published ancestor
        prev, parent_line = nearest_published_ancestor(branch, head, remote)
    else:
        parent_line = f'Parent = the snapshot commit pushed for this branch at checkpoint {prev_ts}. Local history is unchanged.'
    git('cat-file', '-e', prev + '^{commit}')
    removed = []
    for entry in git('ls-tree', '-r', '-z', head).stdout.split('\0'):
        if not entry:
            continue
        meta, path = entry.split('\t', 1)
        sha = meta.split()[2]
        if sha in big:
            removed.append((path, sha, big[sha]))
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(ENV, GIT_INDEX_FILE=os.path.join(tmp, 'index'))
        git('read-tree', head, env=env)
        if removed:
            git('update-index', '--force-remove', '-z', '--stdin', stdin=''.join(p + '\0' for p, _, _ in removed), env=env)
        tree = git('write-tree', env=env).stdout.strip()
    lines = [f'checkpoint {ts}: snapshot of {branch} at {head} without files over GitHub 100 MB limit', '',
             f'Tree = the tree of {head} except for the removed files below, which stay in the local branch history only.',
             parent_line,
             'Removed:']
    lines += [f'- {p} ({size} bytes, sha256 {sha256_of_blob(sha)})' for p, sha, size in removed]
    lines += ['', 'Co-Authored-By: Claude Fable 5.2 <noreply@anthropic.com>', '']
    snap = git('commit-tree', tree, '-p', prev, stdin='\n'.join(lines), env=dict(ENV, **IDENT)).stdout.strip()
    diff = sorted(l for l in git('diff', '--name-status', '--no-renames', head, snap).stdout.splitlines() if l)
    if diff != sorted('D\t' + p for p, _, _ in removed):
        raise RuntimeError(f'{branch}: snapshot tree differs from the head by more than the removed files: {diff[:6]}')
    _, still = upload_set(snap, known)
    if still:
        raise RuntimeError(f'{branch}: snapshot would still upload oversized blobs {list(still)[:3]}')
    git('update-ref', local_ref, snap)
    return snap, target, f'snapshot on {prev[:10]} ({prev_ts or "nearest published ancestor"})', removed


def nearest_published_ancestor(branch, head, remote):
    """Parent for the FIRST snapshot of a branch: the published snapshot of the nearest ancestor of `head` that has one
    (read from the subjects of the snapshot commits on the remote: 'checkpoint <ts>: snapshot of <branch> at <sha> ...')."""
    snapmap = {}
    for ref, sha in remote.items():
        if not re.match(r'^refs/heads/checkpoint-history/\d{8}T\d{6}Z/snapshots/', ref):
            continue
        if git('cat-file', '-e', sha + '^{commit}', check=False).returncode != 0:
            continue
        m = re.match(r'checkpoint (\S+): snapshot of (\S+) at ([0-9a-f]{40}) ', git('log', '-1', '--format=%s', sha).stdout)
        if m:
            snapmap[m.group(3)] = (sha, m.group(1), m.group(2))
    anc = [c for c in snapmap if git('merge-base', '--is-ancestor', c, head, check=False).returncode == 0]
    if not anc:
        raise RuntimeError(f'{branch}: oversized files, no earlier snapshot and no ancestor with a published snapshot')
    top = git('merge-base', '--independent', *anc).stdout.split()
    best = max(top, key=lambda c: int(git('log', '-1', '--format=%ct', c).stdout))
    sha, pts, pbranch = snapmap[best]
    ahead = git('rev-list', '--count', f'{best}..{head}').stdout.strip()
    return sha, (f'Parent = the snapshot {sha} of {pbranch} at {best} (checkpoint {pts}): the nearest ancestor of this head '
                 f'with a published snapshot; this head is {ahead} commits beyond it. This branch had no snapshot of its own '
                 f'before. Local history is unchanged.')


def push(name, commit, target):
    LOGS.mkdir(exist_ok=True)
    log = LOGS / (re.sub(r'[^A-Za-z0-9_.-]', '_', target.split('checkpoint-history/')[-1]) + '.log')
    for attempt in range(1, 9):
        r = git('push', '--no-progress', REMOTE, f'{commit}:{target}', check=False, timeout=3600)
        out = r.stdout + r.stderr
        with open(log, 'a') as f:
            f.write(f'--- attempt {attempt} rc={r.returncode} {time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}\n{out}\n')
        last = out.strip().splitlines()[-1][:160] if out.strip() else ''
        print(f'[{name}] attempt {attempt}: rc={r.returncode} {last}', flush=True)
        if r.returncode == 0:
            return True
        if 'pre-receive hook declined' in out or 'GH001' in out or 'non-fast-forward' in out:
            print(f'[{name}] permanent rejection, not retried; see {log}', flush=True)
            return False
        time.sleep(min(60, 8 * attempt))
    return False


def main():
    ts, branches = sys.argv[1], sys.argv[2:]
    remote = ls_remote()
    known = local_commits(sorted(set(remote.values())))
    result = {}
    for b in branches:
        try:
            head = git('rev-parse', f'refs/heads/{b}^{{commit}}').stdout.strip()
            nobj, big = upload_set(head, known)
            if not big:
                commit, target, how, removed = head, f'refs/heads/checkpoint-history/{ts}/branches/{b}', 'exact head', []
            else:
                commit, target, how, removed = make_snapshot(ts, b, head, big, remote, known)
            print(f'[{b}] head {head[:10]}: {nobj} objects to upload, {len(big)} oversized -> {how}: {commit[:10]} -> {target}', flush=True)
            ok = True if (how == 'already published' or remote.get(target) == commit) else push(b, commit, target)
            result[b] = dict(head=head, mode='snapshot' if big else 'exact', published=commit, ref=target, pushed=ok,
                             removed=[dict(path=p, bytes=s) for p, _, s in removed], note=how)
        except Exception as e:                                             # report, go on with the other branches
            print(f'[{b}] ERROR {e}', flush=True)
            result[b] = dict(error=str(e), pushed=False)
    remote = ls_remote()
    for b, r in result.items():
        if 'ref' in r:
            r['remote'] = remote.get(r['ref'])
            r['match'] = r['remote'] == r['published']
            print('VERIFY', r['ref'], 'MATCH' if r['match'] else 'MISSING/DIFFERENT', r['published'][:10], flush=True)
    out = HERE / f'publish_result_{ts}.json'
    old = json.loads(out.read_text()) if out.exists() else {}
    old.update(result)
    out.write_text(json.dumps(old, indent=1))
    print('ALL_OK' if all(r.get('match') for r in result.values()) else 'NOT_ALL_OK')


if __name__ == '__main__':
    main()
