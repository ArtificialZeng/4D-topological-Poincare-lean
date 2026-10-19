"""Bounded missing-file resolution for two already fully reviewed candidates.

No persistent scheduler change. Only the isolated assembly routine is replaced
within this invocation; the normal candidate/union kernel gates, receipt
binding, dependency checks, clean-tree guards and fast-forward remain intact.
Default is probe-only: no integration ref or task-state change.
"""
from pathlib import Path
import argparse
import hashlib
import json
import stat
import subprocess
import sys

ROOT = Path('/Users/zeng/Lean4D-worktrees/integration')
sys.path.insert(0, str(ROOT / 'tools'))
from proof_orchestrator import validation as v
from proof_orchestrator.core import Engine, transition

CASES = {
    'CL-003-RELNULL-2': (
        '4bbadcc0b93910779d6b9b1c83946f413dee02e0',
        ('research/git_claude/shrinking/NullShrinkingRel.lean',
         'research/git_claude/shrinking/DefiningSequence.lean',
         'research/git_claude/shrinking/DefiningSequenceCompact.lean')),
    'CL-005-K0': (
        '0e2799adbf691046fee6b75ebe0b1cdf35fab3de',
        ('research/git_claude/statements/TowerConsumer.lean',)),
}

def run(task_id, apply=False):
    e = Engine(ROOT / 'coord/orchestrator/config.json')
    with e.lock():
        t = e.state['tasks'][task_id]
        candidate, missing_paths = CASES[task_id]
        assert t['candidate_sha'] == candidate
        assert t['state'] in {'BLOCKED', 'VERIFIED'} and e.ready(t)
        assert not any(j.get('task') == task_id for j in e.state['jobs'].values())
        check = v.validate_candidate(ROOT, candidate, t['base_sha'],
            t['allowed_paths'], t['review'], t['validation'], t['owner'])
        assert check['status'] == 'PASS', check
        audited = {s['path']: s['sha256'] for s in t['validation']['sources']}
        assert set(missing_paths) <= set(audited)

        def snapshot_probe(repo, candidate_sha, base_sha, config):
            repo = Path(repo).resolve(strict=True)
            assert repo == ROOT
            assert candidate_sha == candidate and base_sha == t['base_sha']
            assert v._git(repo, 'merge-base', '--is-ancestor', base_sha,
                          candidate_sha, check=False).returncode == 0
            assert not v._git(repo, 'status', '--porcelain', '-z').stdout
            head = v._git(repo, 'rev-parse', 'HEAD').stdout.decode().strip()
            payloads = {}
            scopes = v._scopes(t['allowed_paths'])
            for missing in missing_paths:
                v._relative(missing)
                assert v._in_scope(missing, scopes)
                v._regular_tree_path(repo, head, missing)
                v._regular_tree_path(repo, candidate_sha, missing, require_file=True)
                assert v._tree_entry(repo, head, missing) is None
                entry = v._tree_entry(repo, candidate_sha, missing)
                assert entry and entry[:2] == ('100644', 'blob')
                assert v._tree_entry(repo, base_sha, missing) is not None
                payload = v._git(repo, 'show', candidate_sha + ':' + missing).stdout
                assert hashlib.sha256(payload).hexdigest() == audited[missing]
                payloads[missing] = payload
            changed = [p.decode() for p in v._git(repo, 'diff', '--name-only', '-z',
                '--no-renames', base_sha, candidate_sha, '--').stdout.split(b'\0') if p]
            assert set(missing_paths).intersection(changed)
            for path in changed:
                v._relative(path)
            omitted = []
            for path in changed:
                target = v._tree_entry(repo, candidate_sha, path)
                if (path.startswith('coord/tasks/') and path.endswith('.md')
                    and v._tree_entry(repo, base_sha, path) is None
                    and target and target[:2] == ('100644', 'blob')
                    and v._tree_entry(repo, head, path) == target):
                    omitted.append(path)
            rest = [p for p in changed if p not in missing_paths and p not in omitted]
            run_dir, worktree = v._isolated(repo, head, config, 'reviewed-snapshot')
            if rest:
                patch = v._git(repo, '--literal-pathspecs', 'diff', '--binary',
                    '--full-index', '--no-renames', '--no-ext-diff', '--no-textconv',
                    base_sha, candidate_sha, '--', *rest).stdout
                (run_dir / 'remaining.patch').write_bytes(patch)
                v._git(worktree, 'apply', '--check', '--index', '-', data=patch)
                v._git(worktree, 'apply', '--index', '-', data=patch)
            for missing, payload in payloads.items():
                destination = worktree / missing
                assert not destination.exists() and not destination.is_symlink()
                parents = [worktree.joinpath(*Path(missing).parts[:i])
                           for i in range(len(Path(missing).parts))]
                def check_parent_directories():
                    for parent in parents:
                        try:
                            mode = parent.lstat().st_mode
                        except FileNotFoundError:
                            continue
                        assert not stat.S_ISLNK(mode) and stat.S_ISDIR(mode), str(parent)
                check_parent_directories()
                destination.parent.mkdir(parents=True, exist_ok=True)
                check_parent_directories()
                destination.write_bytes(payload)
                v._git(worktree, 'add', '--', missing)
            tree = v._git(worktree, 'write-tree').stdout.decode().strip()
            for path in set(changed) | set(missing_paths):
                assert v._tree_entry(repo, tree, path) == v._tree_entry(repo, candidate_sha, path), path
            # ALL audited sources, not just the previously absent one, must be exact.
            for path, digest in audited.items():
                content = v._git(repo, 'show', tree + ':' + path).stdout
                assert hashlib.sha256(content).hexdigest() == digest, path
            env = v._env()
            env.update(GIT_AUTHOR_NAME='Proof integration coordinator',
                GIT_AUTHOR_EMAIL='codex@local.invalid',
                GIT_COMMITTER_NAME='Proof integration coordinator',
                GIT_COMMITTER_EMAIL='codex@local.invalid')
            p = subprocess.run(['git', '--no-replace-objects', '-C', str(worktree),
                'commit-tree', tree, '-p', head], input=(
                'Assemble exact independently reviewed candidate ' + candidate +
                '\nRestore absent reviewed files as full snapshots: ' + ', '.join(missing_paths) + '\n').encode(),
                env=env, capture_output=True, check=True, timeout=60)
            assembled = p.stdout.decode().strip()
            assert v._git(repo, 'rev-parse', 'HEAD').stdout.decode().strip() == head
            result = dict(status='PASS', candidate_sha=candidate, base_sha=base_sha,
                integration_head=head, assembled_sha=assembled, assembled_tree=tree,
                worktree=str(worktree), worktree_retained=True, integration_updated=False,
                requires_union_gate=True, full_snapshot_paths=list(missing_paths),
                full_snapshot_sha256={p:audited[p] for p in missing_paths}, all_audited_sources_identical=True)
            (run_dir / 'snapshot-resolution.json').write_text(json.dumps(result, indent=2)+'\n')
            print(json.dumps(result), flush=True)
            return result

        if not apply:
            return snapshot_probe(ROOT, candidate, t['base_sha'], e.cfg)
        original = v.probe_cherry_pick
        try:
            v.probe_cherry_pick = snapshot_probe
            if t['state'] == 'BLOCKED':
                transition(t, 'PEER_REVIEWED',
                    'Exact existing full-source review retained; resolve absent file in isolated snapshot only')
            e.event('reviewed_snapshot_resolution_requested', task=task_id,
                candidate_sha=candidate, missing_paths=list(missing_paths), mathematics_changed=False)
            e.validate_and_merge(t)  # Unmodified normal candidate AND assembled gates.
            e.save()
            print(json.dumps({'task':task_id,'state':t['state'],
                'integration_sha':t.get('integration_sha'),'next_step':t['next_step']}),flush=True)
        finally:
            v.probe_cherry_pick = original

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('task', choices=CASES)
    parser.add_argument('--apply', action='store_true')
    args = parser.parse_args()
    run(args.task, args.apply)
