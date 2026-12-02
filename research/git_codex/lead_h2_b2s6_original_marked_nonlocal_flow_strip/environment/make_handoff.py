#!/usr/bin/env python3
"""Write and replay a source-only handoff against the exact lease base."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
workspace = root.parents[2]
scope = root.relative_to(workspace)
base = json.loads((root / 'environment/environment.json').read_bytes())['base']
private = root / 'dev/handoff'
private.mkdir(exist_ok=True)
private_objects = private / 'objects'
private_objects.mkdir(exist_ok=True)
status = root / 'build/source-binding-verification.log'
ev = status.read_text()
assert ev.rstrip().endswith('PACKET_VERIFICATION_PASS')


def git(*args, env=None, input=None):
    return subprocess.check_output(
        ['git', '-C', str(workspace), '-c', 'commit.gpgSign=false', '-c',
         'core.hooksPath=/dev/null', *args], env=env, input=input)


assert git('rev-parse', 'HEAD').decode().strip() == base
common = Path(git('rev-parse', '--path-format=absolute', '--git-common-dir').decode().strip())
env = dict(os.environ, GIT_OBJECT_DIRECTORY=str(private_objects),
           GIT_ALTERNATE_OBJECT_DIRECTORIES=str(common / 'objects'),
           GIT_INDEX_FILE=str(private / 'build.index'),
           GIT_AUTHOR_NAME='Codex proof engineer', GIT_AUTHOR_EMAIL='codex@local.invalid',
           GIT_COMMITTER_NAME='Codex proof engineer', GIT_COMMITTER_EMAIL='codex@local.invalid')

files = [root / name for name in ['ACK-20261119.md', 'REPORT-20261119.md',
                                 'dev/watchdog/ps', 'dev/probe/NonlocalImports.lean']]
files.extend(path for path in (root / 'environment').iterdir() if path.is_file())
files.extend((root / 'source').glob('*.lean'))
for receipt in (root / 'build').glob('B2SOriginal*.json'):
    files.extend(receipt.with_suffix(ext) for ext in ['.json', '.log', '.source.lean.txt'])
for name in ['NonlocalImports-001'] + re.findall(r'^final_probe \S+ (\S+)\.json', ev, re.M):
    stem = root / 'dev/probe/runs' / name
    files.extend(stem.with_suffix(ext) for ext in ['.json', '.log', '.source.lean.txt'])
files.append(status)
paths = sorted(str(path.relative_to(workspace)) for path in files)
assert len(paths) == len(set(paths))
assert all(path.is_file() and not path.is_symlink() for path in files)
git('read-tree', base, env=env)
git('add', '-f', '--', *paths, env=env)
git('diff', '--cached', '--check', base, env=env)
changed = git('diff', '--cached', '--name-only', base, env=env).decode().splitlines()
assert sorted(changed) == paths and all(Path(path).is_relative_to(scope) for path in changed)
tree = git('write-tree', env=env).decode().strip()
commit = git('commit-tree', tree, '-p', base, env=env,
             input=b'Continue the fixed original newborn outlet through an admitted old strip\n').decode().strip()
patch = root / 'build/H2-B2S6-ORIGINAL-MARKED-NONLOCAL-FLOW-STRIP-20261119.patch'
patch.write_bytes(git('format-patch', '--no-signature', '--stdout', '-1', commit, env=env))
replay = dict(env, GIT_INDEX_FILE=str(private / 'replay.index'))
git('read-tree', base, env=replay)
git('apply', '--cached', '--check', str(patch), env=replay)
git('apply', '--cached', str(patch), env=replay)
assert git('write-tree', env=replay).decode().strip() == tree
evidence = f'''LEASE_BASE {base}
HANDOFF_COMMIT {commit}
HANDOFF_TREE {tree}
PATCH_SHA256 {hashlib.sha256(patch.read_bytes()).hexdigest()}
PATCH_BYTES {patch.stat().st_size}
SCOPED_FILES {len(paths)}
ISOLATED_PATCH_REPLAY_PASS {tree}
'''
(root / 'build/handoff-verification.log').write_text(evidence)
print(evidence, end='')
