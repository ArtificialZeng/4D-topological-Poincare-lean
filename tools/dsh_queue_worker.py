#!/usr/bin/env python3
"""Bounded DeepSeek pull worker with a narrow, trusted host commit step.

The model still runs in dsh_bounded_worker's workspace-write/never sandbox.
Only the host commits an explicit READY_FOR_COMMIT.json manifest. Nothing in
the manifest is executed. Development registration is not proof acceptance.

Manifest (all file names are repository-relative)::

    {"source_files": {"research/task/Proof.lean": "<sha256>"},
     "files": ["research/task/Proof.lean", "research/task/compile.log"],
     "build": {"command": ["lean", "Proof.lean"], "exit_code": 0,
               "cwd": "/absolute/worktree/research/task",
               "finished_at": "2026-10-19T00:00:00Z",
               "log_path": "/absolute/worktree/research/task/compile.log",
               "log_sha256": "<sha256>"},
     "next_step": "Use the compiled candidate at the next development stage"}

The receipt belongs at the one allowed scope's root unless the task explicitly
sets ready_for_commit_path. Invalid or absent handoffs leave all WIP intact and
block this task without automatic retry. Existing staged work is never reset.
"""
import argparse
import contextlib
import copy
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import time
import uuid

from proof_orchestrator.core import Engine, contract_digest, now
from proof_orchestrator.fast_lane import claim_next, lookup, record_author_compiled, release_claim, _log_ok

MAX_FILE = 2 * 1024 * 1024
MAX_TOTAL = 8 * 1024 * 1024
SUFFIXES = {'.lean', '.md', '.txt', '.json', '.log', '.py', '.sh', '.toml', '.yaml', '.yml', '.out', '.err'}
FORBIDDEN = {'.git', '.lake', '.cache', 'cache', 'caches', 'node_modules', '__pycache__',
             'objects', '.venv', 'venv', '.ssh', '.aws', '.codex', '.dsh'}
SECRET_NAME = re.compile(r'(^|[._-])(env|secret|secrets|credential|credentials|password|token|tokens|auth)([._-]|$)', re.I)
SECRET_DATA = re.compile(rb'-----BEGIN [A-Z ]*PRIVATE KEY-----|(?im:^\s*(?:api[_-]?key|access[_-]?token|password)\s*[:=]\s*["\']?\S+)')
SHA256 = re.compile(r'^[0-9a-f]{64}$')


@contextlib.contextmanager
def shared_lock(engine, attempts=100, delay=0.2, sleep=time.sleep):
    """Wait briefly for the existing lock, without retrying its body.

    A root status commit may hold the lock precisely when a worker exits.
    Contention must not strand an author claim or rerun a model/host commit.
    Only __enter__ is retried; any failure after acquisition is propagated.
    """
    for attempt in range(attempts):
        manager = engine.lock()
        try:
            manager.__enter__()
            break
        except BlockingIOError:
            if attempt + 1 == attempts:
                raise
            sleep(delay)
    else:
        raise ValueError('Positive lock-attempt bound required')
    try:
        yield
    except BaseException:
        if not manager.__exit__(*sys.exc_info()):
            raise
    else:
        manager.__exit__(None, None, None)


def git(worktree, *args):
    env = os.environ.copy()
    # Ignore inherited per-process Git redirections; operate on this worktree's
    # actual index and repository. Literal paths cannot become pathspec magic.
    for key in list(env):
        if key.startswith('GIT_'):
            env.pop(key)
    env['GIT_LITERAL_PATHSPECS'] = '1'
    result = subprocess.run(['git', '-c', 'core.hooksPath=/dev/null', '-c', 'commit.gpgSign=false', *args],
                            cwd=worktree, env=env, capture_output=True, timeout=90)
    if result.returncode:
        raise ValueError('Git operation failed: ' + result.stderr.decode(errors='replace')[:2000])
    return result.stdout


def _scope(path, scopes):
    if not isinstance(path, str) or not path or '\\' in path or '\x00' in path:
        return False
    p = PurePosixPath(path)
    if p.is_absolute() or str(p) != path or '..' in p.parts or not p.parts:
        return False
    return any(path == s.rstrip('/').removesuffix('/**')
               or path.startswith(s.rstrip('/').removesuffix('/**') + '/') for s in scopes)


def _read_file(worktree, path, scopes, limit=MAX_FILE):
    if not _scope(path, scopes):
        raise ValueError('Path outside the task scope: ' + str(path))
    parts = PurePosixPath(path).parts
    if (any(p.lower() in FORBIDDEN or SECRET_NAME.search(p) for p in parts)
            or Path(path).suffix.lower() not in SUFFIXES):
        raise ValueError('Not an allowed code/document/build-log path: ' + path)
    current = worktree
    for part in parts:
        current = current / part
        info = current.lstat()
        if stat.S_ISLNK(info.st_mode):
            raise ValueError('Symlink in manifest path: ' + path)
    if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1 or info.st_size > limit:
        raise ValueError('Manifest files must be small regular files: ' + path)
    data = current.read_bytes()
    if len(data) > limit or b'\x00' in data or SECRET_DATA.search(data):
        raise ValueError('Binary, oversized or credential-bearing manifest file: ' + path)
    data.decode('utf-8')
    return data


def _position(worktree, branch, base_sha=None, empty_index=True):
    if Path(git(worktree, 'rev-parse', '--show-toplevel').decode().strip()).resolve() != worktree:
        raise ValueError('Configured directory is not the actual worktree root')
    if git(worktree, 'symbolic-ref', '--short', 'HEAD').decode().strip() != branch:
        raise ValueError('Worker branch changed')
    head = git(worktree, 'rev-parse', 'HEAD').decode().strip()
    if base_sha is not None and head != base_sha:
        raise ValueError('Worker HEAD changed; preserve WIP for manual reconciliation')
    if empty_index and git(worktree, 'diff', '--cached', '--name-only', '-z'):
        raise ValueError('Existing staged work; host commit refused')
    return head


def receipt_path(task):
    if task.get('ready_for_commit_path'):
        return task['ready_for_commit_path']
    scopes = task['allowed_paths']
    if len(scopes) != 1:
        raise ValueError('Multiple scopes require ready_for_commit_path')
    return scopes[0].rstrip('/').removesuffix('/**') + '/READY_FOR_COMMIT.json'


def host_commit(worktree, branch, base_sha, task, manifest_path):
    """Validate and commit exact paths after worker exit; caller holds Engine.lock.

    Uses add/commit with exact validated literal paths. Explicit manifest logs
    may override broad ignore rules; no directory-wide staging is performed.
    A failed post-stage check leaves staged files/WIP for inspection, never reset.
    """
    worktree = Path(worktree).resolve(strict=True)
    _position(worktree, branch, base_sha)
    scopes = task['allowed_paths']
    raw = _read_file(worktree, manifest_path, scopes, 256 * 1024)
    receipt = json.loads(raw)
    sources, files, build = receipt.get('source_files'), receipt.get('files'), receipt.get('build')
    if (not isinstance(files, list) or not 1 <= len(files) <= 64
            or not all(isinstance(p, str) for p in files) or len(set(files)) != len(files)
            or not isinstance(sources, dict) or not sources
            or set(sources) != {p for p in files if p.endswith('.lean')}
            or not isinstance(receipt.get('next_step'), str) or not receipt['next_step'].strip()):
        raise ValueError('Invalid exact file/source manifest or next_step')
    if task.get('sources') and set(task['sources']) != set(sources):
        raise ValueError('Manifest differs from registered proof sources')
    snapshots = {p: _read_file(worktree, p, scopes) for p in files}
    if sum(map(len, snapshots.values())) > MAX_TOTAL:
        raise ValueError('Manifest exceeds the small-file total limit')
    hashes = {p: hashlib.sha256(data).hexdigest() for p, data in snapshots.items()}
    if any(not isinstance(sha, str) or not SHA256.fullmatch(sha) or hashes.get(p) != sha for p, sha in sources.items()):
        raise ValueError('Compiled source bytes changed')
    if not isinstance(build, dict) or not isinstance(build.get('log_path'), str) or not isinstance(build.get('cwd'), str):
        raise ValueError('Missing successful build record')
    log_path, cwd = Path(build['log_path']), Path(build['cwd'])
    if not log_path.is_absolute() or not cwd.is_absolute():
        raise ValueError('Build log and cwd must be absolute')
    log_relative = log_path.relative_to(worktree).as_posix()
    _read_file(worktree, log_relative, scopes)
    if cwd.resolve(strict=True) != cwd or not cwd.is_relative_to(worktree) or not cwd.is_dir():
        raise ValueError('Build cwd must stay inside this worktree without symlinks')
    if log_relative not in files or hashes[log_relative] != build.get('log_sha256') or not _log_ok(build):
        raise ValueError('Build failed, contains sorry, or its committed log is unbound')
    # No omitted changed Lean file inside this task's scope may hide behind a
    # source-only handoff. Unrelated pre-existing WIP is left untouched.
    changed = git(worktree, 'diff', '--name-only', '-z', base_sha).split(b'\x00')
    changed += git(worktree, 'ls-files', '--others', '--exclude-standard', '-z').split(b'\x00')
    if any(p and p.decode().endswith('.lean') and _scope(p.decode(), scopes) and p.decode() not in sources for p in changed):
        raise ValueError('Unlisted changed Lean source in the task scope')
    for path, data in snapshots.items():
        if _read_file(worktree, path, scopes) != data:
            raise ValueError('Manifest file changed before staging: ' + path)
    _position(worktree, branch, base_sha)
    # Compile logs are mandatory, hash-bound evidence and commonly match a
    # repository-wide *.log ignore. Only these already validated exact files
    # may override ignore rules; scope, size, index and blob checks still apply.
    git(worktree, 'add', '-f', '--', *files)
    staged = {p.decode() for p in git(worktree, 'diff', '--cached', '--name-only', '-z').split(b'\x00') if p}
    if not staged or not staged.issubset(files):
        raise ValueError('No scoped changes or concurrent foreign staging; staged WIP retained')
    for path in files:
        if _read_file(worktree, path, scopes) != snapshots[path] or git(worktree, 'show', ':' + path) != snapshots[path]:
            raise ValueError('Source/index changed after staging; staged WIP retained')
    _position(worktree, branch, base_sha, empty_index=False)
    git(worktree, '-c', 'user.name=DeepSeek host handoff', '-c', 'user.email=deepseek@local.invalid',
        'commit', '--only', '--no-verify', '--author=DeepSeek <deepseek@local.invalid>',
        '-m', task['id'] + ': author-compiled scoped handoff (host commit)', '--', *files)
    sha = _position(worktree, branch)
    if git(worktree, 'rev-parse', sha + '^').decode().strip() != base_sha:
        raise ValueError('Unexpected commit parent; retain commit for inspection')
    committed = {p.decode() for p in git(worktree, 'diff', '--name-only', '-z', base_sha, sha).split(b'\x00') if p}
    if not committed or not committed.issubset(files):
        raise ValueError('Unexpected committed paths; retain commit for inspection')
    for path in files:
        if git(worktree, 'show', sha + ':' + path) != snapshots[path]:
            raise ValueError('Committed bytes differ from the validated manifest')
    return {'candidate_sha': sha, 'base_sha': base_sha, 'sources': sources,
            'build': build, 'next_step': receipt['next_step'],
            'manifest_sha256': hashlib.sha256(raw).hexdigest(), 'committed_files': sorted(committed)}


def _blocked(engine, claim, reason, commit=None):
    lease = engine.state.get('external_reservations', {}).get(claim['claim_id'], {})
    if lease.get('status') != 'AWAITING_HANDOFF' or lease.get('lease_token') != claim['lease_token']:
        engine.event('dsh_host_stale_claim', task=claim['task_ids'][0], reason=reason)
        return  # An explicit release/reassignment must not be overwritten.
    task = lookup(engine.state, claim['task_ids'][0])
    release_claim(engine, claim['claim_id'], claim['lease_token'], reason)
    task['auto_unblock'] = False
    task['next_step'] = reason
    if commit:
        task['host_commit'] = commit
    engine.event('dsh_host_handoff_blocked', task=task['id'], reason=reason)


def run_queue(engine, slot, max_tasks=1, runner=subprocess.run):
    if max_tasks not in (1, 2):
        raise ValueError('max_tasks must be 1 or 2')
    config = engine.cfg.get('pull_workers', {}).get(slot)
    if not config or config.get('owner') != 'deepseek':
        raise ValueError('Use an explicitly configured DeepSeek pull slot')
    results = []
    for _ in range(max_tasks):
        with shared_lock(engine):
            claim = claim_next(engine, 'deepseek', slot)
            if claim is None:
                break
            task = copy.deepcopy(lookup(engine.state, claim['task_ids'][0]))
            engine.save()
        outcome = None
        try:
            worktree = Path(claim['worktree']).resolve(strict=True)
            common = Path(git(worktree, 'rev-parse', '--git-common-dir').decode().strip())
            if (worktree / common).resolve() != engine.common.resolve():
                raise ValueError('Pull slot belongs to a different Git repository')
            base = _position(worktree, claim['branch'])
            manifest = receipt_path(task)
            before = _read_file(worktree, manifest, task['allowed_paths'], 256 * 1024) if (worktree / manifest).exists() else None
            prompt = Path(task['prompt_path'])
            if not prompt.is_absolute():
                prompt = engine.root / prompt
            prompt = prompt.resolve(strict=True)
            runtime = engine.runtime / 'dsh-queue' / (task['id'] + '-' + uuid.uuid4().hex)
            runtime.parent.mkdir(parents=True, exist_ok=True)
            argv = [sys.executable, str(engine.root / 'tools/dsh_bounded_worker.py'), '--worktree', str(worktree),
                    '--task', task['id'], '--prompt', str(prompt), '--runtime', str(runtime),
                    '--seconds', '1200', '--steps', '40', '--output-tokens', '80000', '--request-tokens', '24000']
            # Reserve under the shared lock immediately before launch. A second
            # slot may have consumed the last call since this task was claimed.
            # Persist first; a failed process start still consumes this attempt.
            with shared_lock(engine):
                if not engine.quota_ok('deepseek'):
                    raise ValueError('DeepSeek daily call budget exhausted before launch')
                day = now()[:10]
                bucket = engine.state['daily_calls'].setdefault(day, {})
                bucket['deepseek'] = bucket.get('deepseek', 0) + 1
                engine.event('dsh_call_reserved', task=task['id'], claim_id=claim['claim_id'],
                             worker_slot=slot, day=day, daily_calls=bucket['deepseek'])
                engine.save()
            # No Engine lock while the bounded model subprocess runs.
            runner(argv, check=False)
            after = _read_file(worktree, manifest, task['allowed_paths'], 256 * 1024)
            if after == before:
                raise ValueError('No fresh READY_FOR_COMMIT handoff from this run')
            with shared_lock(engine):
                current = lookup(engine.state, task['id'])
                lease = engine.state['external_reservations'][claim['claim_id']]
                if (lease.get('status') != 'AWAITING_HANDOFF' or lease.get('lease_token') != claim['lease_token']
                        or lease.get('development_blocked') or contract_digest(current) != contract_digest(task)):
                    raise ValueError('Claim, contract or dependencies changed during the run')
                outcome = host_commit(worktree, claim['branch'], base, current, manifest)
                evidence = {k: outcome[k] for k in ('candidate_sha', 'base_sha', 'sources', 'build')}
                evidence.update(dependency_pins=claim['dependency_pins'], claim_id=claim['claim_id'], claim_token=claim['lease_token'])
                record_author_compiled(engine, task['id'], evidence)
                current['host_commit'] = outcome
                current['next_step'] = outcome['next_step']
                engine.save()
            results.append({'task': task['id'], 'status': 'AUTHOR_COMPILED', 'candidate_sha': outcome['candidate_sha']})
        except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as exc:
            reason = 'Host handoff blocked; WIP preserved: ' + str(exc)
            with shared_lock(engine):
                _blocked(engine, claim, reason, outcome)
                engine.save()
            results.append({'task': task['id'], 'status': 'BLOCKED', 'reason': reason})
            break  # No automatic retry of the same task, including on step limits.
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--config', required=True)
    parser.add_argument('--slot', required=True)
    parser.add_argument('--max-tasks', type=int, choices=(1, 2), default=1)
    args = parser.parse_args()
    print(json.dumps(run_queue(Engine(args.config), args.slot, args.max_tasks), ensure_ascii=False, indent=2))


if __name__ == '__main__':
    main()
