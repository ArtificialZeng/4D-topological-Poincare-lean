#!/usr/bin/env python3
"""Private, ref-free Lean worktree checkpoints. Python 3 standard library only.

This writes NEW blobs/trees/commits to the SAME object database, private indexes
and local manifests. It never updates a ref, modifies an author index/worktree,
creates a repository/worktree, pushes, or runs a model. Inherited HEAD history
is retained; its separate credential audit is the coordinator's responsibility.
Newly captured contents are credential-scanned BEFORE entering the object DB.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import tempfile
from urllib.parse import urlsplit, urlunsplit

EXTENSIONS = {'.lean', '.md', '.py', '.sh', '.toml', '.json', '.txt', '.yml',
              '.yaml', '.patch', '.diff'}
NAMES = {'lean-toolchain', 'LICENSE', 'NOTICE', 'COPYING', '.gitignore'}
BUILD_NAMES = {'lakefile.toml', 'lake-manifest.json', 'lean-toolchain', '.gitignore'}
PRUNE_NAMES = {'.git', 'node_modules', 'toolchains'}
PRIVATE_NAMES = {'.env', '.netrc', '.npmrc', '.pypirc', 'credentials.json',
                 'auth.json', 'id_rsa', 'id_ed25519', 'id_ecdsa'}
SECRET_PATTERNS = [
    ('private-key', re.compile(rb'-----BEGIN (?:[A-Z0-9]+ )?PRIVATE KEY-----')),
    ('api-key-prefix', re.compile(rb'\bsk-(?:ant-|proj-|svcacct-)?[A-Za-z0-9_-]{24,}')),
    ('github-token', re.compile(rb'\b(?:gh[opusr]_[A-Za-z0-9]{24,}|github_pat_[A-Za-z0-9_]{24,})')),
    ('aws-access-id', re.compile(rb'\b(?:AKIA|ASIA)[A-Z0-9]{16}\b')),
    ('google-token', re.compile(rb'\b(?:AIza[A-Za-z0-9_-]{30,}|ya29\.[A-Za-z0-9_-]{30,})')),
    ('slack-token', re.compile(rb'\bxox[baprs]-[A-Za-z0-9-]{24,}')),
    ('stripe-live-key', re.compile(rb'\b(?:sk|rk)_live_[A-Za-z0-9]{20,}')),
]


def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def fsdecode(value):
    return os.fsdecode(value)


def fingerprint(s):
    return {'dev': s.st_dev, 'ino': s.st_ino, 'mode': s.st_mode,
            'size': s.st_size, 'mtime_ns': s.st_mtime_ns,
            'ctime_ns': s.st_ctime_ns}


class CaptureBlocked(RuntimeError):
    def __init__(self, path, reason):
        self.path, self.reason = str(path), str(reason)
        super().__init__(f'Capture blocked at {self.path}: {self.reason}')


def credential_check(data, path):
    for label, pattern in SECRET_PATTERNS:
        if pattern.search(data):
            # Deliberately never retain/print the match or its surrounding text.
            raise CaptureBlocked(path, label)


def safe_relative(path):
    p = PurePosixPath(path)
    return bool(path) and not p.is_absolute() and '..' not in p.parts and '.git' not in p.parts


def is_lean(path):
    return PurePosixPath(path).suffix.lower() == '.lean'


def allowed_untracked(path):
    p = PurePosixPath(path)
    return (safe_relative(path) and
            (p.suffix.lower() in EXTENSIONS or p.name in NAMES or
             p.name.startswith(('LICENSE-', 'NOTICE-', 'COPYING-'))))


def allowed_nested(path):
    p = PurePosixPath(path)
    return (safe_relative(path) and
            (is_lean(path) or p.name in BUILD_NAMES or p.name in NAMES or
             p.name.startswith(('LICENSE-', 'NOTICE-', 'COPYING-'))))


def pruned(path):
    parts = PurePosixPath(path).parts
    return (any(p in PRUNE_NAMES for p in parts) or
            any(a == '.lake' and b in {'packages', 'build'}
                for a, b in zip(parts, parts[1:])))


def sanitized_remote(raw):
    raw = raw.strip()
    if '://' in raw:
        u = urlsplit(raw)
        host = u.hostname or ''
        if ':' in host and not host.startswith('['):
            host = '[' + host + ']'
        if u.port:
            host += ':' + str(u.port)
        result = urlunsplit((u.scheme, host, u.path, '', ''))
    elif re.match(r'^[^/]+@[^:]+:', raw):
        # Strip SSH user information as well; retain host/repository provenance.
        result = raw.split('@', 1)[1]
    else:
        result = raw.split('?', 1)[0].split('#', 1)[0]
    credential_check(os.fsencode(result), 'remote-provenance')
    return result


def git_env(index=None):
    e = os.environ.copy()
    # Read-only calls also disable optional locks; never refresh author indexes.
    e['GIT_OPTIONAL_LOCKS'] = '0'
    for name in ('GIT_INDEX_FILE', 'GIT_DIR', 'GIT_WORK_TREE'):
        e.pop(name, None)
    if index is not None:
        e['GIT_INDEX_FILE'] = str(index)
    return e


def git(cwd, args, data=None, index=None, ok=(0,)):
    p = subprocess.run(['git', '-C', str(cwd)] + list(args), input=data,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                       env=git_env(index), check=False)
    if p.returncode not in ok:
        # Git error text may include credential-bearing configuration: redact it.
        raise CaptureBlocked(cwd, f'git-{args[0]}-exit-{p.returncode}')
    return p.stdout


def parse_worktrees(data):
    records, current = [], {}
    # --porcelain -z uses empty NUL records between worktrees.
    for item in data.split(b'\0'):
        if not item:
            if current:
                records.append(current)
                current = {}
            continue
        key, _, value = item.partition(b' ')
        key = fsdecode(key)
        current[key] = fsdecode(value) if value else True
    if current:
        records.append(current)
    return records


def stable_capture(path, spool, attempts=3, after_read_hook=None):
    """Capture a byte stream with before/after lstat, without following links.

    A last read that races a writer is retained and explicitly marked WIP. It
    is NEVER advertised as an atomic project snapshot. Temporary bytes are
    removed on credential detection. Paths are not used as shell code.
    """
    path, spool = Path(path), Path(spool)
    spool.mkdir(parents=True, exist_ok=True)
    last = None
    started = now()
    for attempt in range(1, attempts + 1):
        try:
            before = path.lstat()
        except FileNotFoundError:
            return {'status': 'DISAPPEARED_DURING_CAPTURE', 'capture_start': started,
                    'capture_end': now(), 'attempts': attempt}
        if stat.S_ISLNK(before.st_mode):
            data = os.fsencode(os.readlink(path))
            credential_check(data, path)
            content = hashlib.sha256(data).hexdigest()
            after = path.lstat()
            target = spool / content
            if not target.exists():
                target.write_bytes(data)
            stable = fingerprint(before) == fingerprint(after)
            last = {'mode': '120000', 'sha256': content, 'bytes': len(data),
                    'spool': str(target), 'symlink_preserved_without_dereference': True}
        elif stat.S_ISREG(before.st_mode):
            if path.name in PRIVATE_NAMES:
                raise CaptureBlocked(path, 'credential-file-name')
            fd, temp = tempfile.mkstemp(prefix='.capture-', dir=spool)
            digest, size, tail = hashlib.sha256(), 0, b''
            try:
                with os.fdopen(fd, 'wb') as out, path.open('rb') as src:
                    while True:
                        chunk = src.read(1024 * 1024)
                        if not chunk:
                            break
                        credential_check(tail + chunk, path)
                        tail = (tail + chunk)[-512:]
                        digest.update(chunk)
                        size += len(chunk)
                        out.write(chunk)
                    out.flush()
                    os.fsync(out.fileno())
                if after_read_hook is not None:
                    after_read_hook(path, attempt)
                after = path.lstat()
                stable = fingerprint(before) == fingerprint(after)
                content = digest.hexdigest()
                target = spool / content
                if target.exists():
                    os.unlink(temp)
                else:
                    os.replace(temp, target)
            except BaseException:
                try:
                    os.unlink(temp)
                except FileNotFoundError:
                    pass
                raise
            last = {'mode': '100755' if before.st_mode & 0o111 else '100644',
                    'sha256': content, 'bytes': size, 'spool': str(target)}
        else:
            return {'status': 'SKIPPED_SPECIAL_FILE', 'capture_start': started,
                    'capture_end': now(), 'attempts': attempt}
        last.update({'stat_before': fingerprint(before), 'stat_after': fingerprint(after),
                     'capture_start': started, 'capture_end': now(), 'attempts': attempt,
                     'status': 'CURRENT_AT_CAPTURE' if stable else 'WIP_DURING_CAPTURE'})
        if stable:
            return last
    return last


class Checkpointer:
    def __init__(self, repo, output, stamp):
        self.repo, self.output, self.stamp = Path(repo).resolve(), Path(output).resolve(), stamp
        self.records = parse_worktrees(git(self.repo, ['worktree', 'list', '--porcelain', '-z']))
        for record in self.records:
            root = Path(record['worktree']).resolve()
            if self.output == root or root in self.output.parents:
                raise CaptureBlocked(self.output, 'output-directory-inside-author-worktree')
        if '\n' in str(self.output) or '\r' in str(self.output):
            raise CaptureBlocked(self.output, 'output-path-newline-not-supported-by-hash-object')
        if self.output.exists() and any(self.output.iterdir()):
            raise CaptureBlocked(self.output, 'output-directory-must-be-new-or-empty')
        self.output.mkdir(parents=True, exist_ok=True)
        os.chmod(self.output, 0o700)
        self.spool = self.output / 'content-sha256'
        self.indexes = self.output / 'private-indexes'
        self.indexes.mkdir(exist_ok=True)
        self.blobs = {}
        self.visited = set()
        self.manifest = {'schema': 'lean4d-private-checkpoint-v1', 'stamp': stamp,
                         'started_at': now(), 'common_repo': str(self.repo),
                         'status': 'IN_PROGRESS', 'global_atomic_snapshot': False,
                         'author_indexes_modified': False, 'refs_updated': False,
                         'push_performed': False, 'worktrees': [],
                         'inherited_HEAD_history_scan': 'EXTERNAL_COORDINATOR_AUDIT_REQUIRED',
                         'new_content_credential_scan': 'enabled; paths-only failure reports'}

    def save(self):
        temp = self.output / 'manifest.json.tmp'
        temp.write_text(json.dumps(self.manifest, ensure_ascii=True, indent=2) + '\n')
        os.replace(temp, self.output / 'manifest.json')

    def nested_metadata(self, directory, relative):
        try:
            head = git(directory, ['rev-parse', '--verify', 'HEAD']).decode().strip()
            remotes = git(directory, ['config', '--get-regexp', r'^remote\..*\.url$'],
                          ok=(0, 1)).decode('utf-8', 'surrogateescape')
            urls = []
            for row in remotes.splitlines():
                _, _, url = row.partition(' ')
                if url:
                    urls.append(sanitized_remote(url))
            return {'path': relative, 'HEAD': head, 'remotes': sorted(set(urls)),
                    'source_class': 'REFERENCE_INCLUDED_OR_AUTHORED_NESTED_SOURCE',
                    'scope': 'ALL current Lean plus small pins/build-config/licenses; no .git'}
        except CaptureBlocked as exc:
            if exc.reason.startswith('git-'):
                return {'path': relative, 'HEAD': None, 'remotes': [],
                        'metadata_status': exc.reason, 'source_capture_still_attempted': True}
            raise

    def discover(self, wt, changed, untracked):
        candidates = {p: 'TRACKED_CHANGE' for p in changed if safe_relative(p) and not pruned(p)}
        candidates.update({p: candidates.get(p, 'UNTRACKED_ALLOWED') for p in untracked
                           if allowed_untracked(p) and not pruned(p)})
        nested, skips = [], []
        owners = {}
        for root, dirs, files in os.walk(wt, topdown=True, followlinks=False):
            base = Path(root)
            rel = base.relative_to(wt).as_posix()
            rel = '' if rel == '.' else rel
            if rel and ((base / '.git').is_file() or (base / '.git').is_dir()):
                nested.append(self.nested_metadata(base, rel))
                owners[rel] = True
            owner = next((a for a in sorted(owners, key=len, reverse=True)
                          if rel == a or rel.startswith(a + '/')), None)
            kept = []
            for d in sorted(dirs):
                p = (base / d).relative_to(wt).as_posix()
                if pruned(p):
                    skips.append({'path': p, 'reason': 'PRUNED_CACHE_OR_GIT_METADATA'})
                elif (base / d).is_symlink():
                    # Preserve only eligible symlink entries, never traverse target.
                    if (owner and allowed_nested(p)) or is_lean(p):
                        candidates[p] = 'SYMLINK_SOURCE_ENTRY'
                    else:
                        skips.append({'path': p, 'reason': 'SYMLINK_DIRECTORY_NOT_TRAVERSED'})
                else:
                    kept.append(d)
            dirs[:] = kept
            for name in files:
                p = (base / name).relative_to(wt).as_posix()
                if pruned(p):
                    continue
                if owner is not None:
                    # Nested repositories: no PDFs, chats or runtime logs.
                    if allowed_nested(p):
                        if not is_lean(p) and (base / name).stat().st_size > 1024 * 1024:
                            skips.append({'path': p, 'reason': 'NESTED_SMALL_CONFIG_SIZE_LIMIT'})
                        else:
                            candidates[p] = 'NESTED_GIT_LEAN_OR_BUILD_LICENSE'
                    else:
                        candidates.pop(p, None)
                elif is_lean(p):
                    # Includes gitignored .lake/collaboration and objects/**/*.lean.
                    candidates.setdefault(p, 'ALL_LEAN_INCLUDING_IGNORED')
        return candidates, nested, skips

    def hash_new_blobs(self, captures):
        needed = {}
        for c in captures:
            if 'sha256' in c and c['sha256'] not in self.blobs:
                needed[c['sha256']] = c['spool']
        rows = list(needed.items())
        for start in range(0, len(rows), 128):
            chunk = rows[start:start + 128]
            data = b''.join(os.fsencode(path) + b'\n' for _, path in chunk)
            values = git(self.repo, ['hash-object', '-w', '--no-filters', '--stdin-paths'], data).splitlines()
            if len(values) != len(chunk):
                raise CaptureBlocked(self.repo, 'hash-object-count-mismatch')
            for (content, _), oid in zip(chunk, values):
                self.blobs[content] = oid.decode('ascii')
        for c in captures:
            if 'sha256' in c:
                c['git_blob'] = self.blobs[c['sha256']]

    def capture_worktree(self, record, ordinal, total):
        wt = Path(record['worktree']).resolve()
        if str(wt) in self.visited:
            return
        self.visited.add(str(wt))
        state = {'path': str(wt), 'branch': record.get('branch'),
                 'HEAD': record.get('HEAD'), 'started_at': now(), 'status': 'IN_PROGRESS'}
        self.manifest['worktrees'].append(state)
        self.save()
        print(f'[{ordinal}/{total}] start {wt}', flush=True)
        if record.get('bare') or not wt.is_dir():
            state.update(status='SKIPPED', reason='BARE_OR_MISSING_WORKTREE', ended_at=now())
            self.save()
            return
        head = git(wt, ['rev-parse', '--verify', 'HEAD']).decode().strip()
        state['HEAD'] = head
        changed = {fsdecode(p) for p in git(wt, ['diff', '--no-renames', '--name-only', '-z', 'HEAD']).split(b'\0') if p}
        untracked = {fsdecode(p) for p in git(wt, ['ls-files', '--others', '--exclude-standard', '-z']).split(b'\0') if p}
        candidates, nested, skips = self.discover(wt, changed, untracked)
        state.update(changed_paths=sorted(changed), nested_repositories=nested,
                     skip_reasons=skips, files=[], deleted_paths=[])
        identity = f'{ordinal:03d}-' + hashlib.sha256(os.fsencode(wt)).hexdigest()[:16]
        index = self.indexes / (identity + '.index')
        if index.exists():
            raise CaptureBlocked(index, 'private-index-already-exists-use-new-output-directory')
        git(wt, ['read-tree', head], index=index)
        # Gitlinks become vendored source trees when their current contents are captured.
        gitlinks = {}
        for entry in git(wt, ['ls-tree', '-r', '-z', head]).split(b'\0'):
            if not entry:
                continue
            meta, name = entry.split(b'\t', 1)
            if meta.startswith(b'160000 '):
                gitlinks[fsdecode(name)] = True
        removals = set()
        captures = []
        for number, (relative, origin) in enumerate(sorted(candidates.items()), 1):
            if not safe_relative(relative) or pruned(relative):
                continue
            path = wt / relative
            if not path.exists() and not path.is_symlink():
                if relative in changed:
                    removals.add(relative)
                    state['deleted_paths'].append(relative)
                continue
            if path.is_dir() and not path.is_symlink():
                # A gitlink itself is not a file. Its allowed current source is walked.
                continue
            result = stable_capture(path, self.spool)
            result.update(path=relative, origin=origin)
            if result['status'] in {'DISAPPEARED_DURING_CAPTURE', 'SKIPPED_SPECIAL_FILE'}:
                state['skip_reasons'].append({'path': relative, 'reason': result['status']})
                if relative in changed and result['status'] == 'DISAPPEARED_DURING_CAPTURE':
                    removals.add(relative)
            else:
                captures.append(result)
                for link in gitlinks:
                    if relative.startswith(link + '/'):
                        removals.add(link)
            if number % 250 == 0:
                print(f'[{ordinal}/{total}] stable-read {number}/{len(candidates)}', flush=True)
        self.hash_new_blobs(captures)
        oid_len = len(head)
        update = bytearray()
        for path in sorted(removals):
            update.extend(b'0 ' + b'0' * oid_len + b'\t' + os.fsencode(path) + b'\0')
        for c in captures:
            update.extend(c['mode'].encode() + b' ' + c['git_blob'].encode() + b'\t' + os.fsencode(c['path']) + b'\0')
        if update:
            git(wt, ['update-index', '-z', '--index-info'], bytes(update), index=index)
        tree = git(wt, ['write-tree'], index=index).decode().strip()
        message = (f'Private WIP checkpoint {self.stamp}\n\n'
                   f'Worktree: {wt}\nOriginal HEAD: {head}\n'
                   'Ref-free, per-file stable reads; not globally atomic.\n').encode()
        env = git_env(index)
        env.update(GIT_AUTHOR_NAME='Lean4D private checkpoint', GIT_AUTHOR_EMAIL='checkpoint@local.invalid',
                   GIT_COMMITTER_NAME='Lean4D private checkpoint', GIT_COMMITTER_EMAIL='checkpoint@local.invalid')
        p = subprocess.run(['git', '-C', str(wt), 'commit-tree', tree, '-p', head], input=message,
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env)
        if p.returncode:
            raise CaptureBlocked(wt, f'git-commit-tree-exit-{p.returncode}')
        commit = p.stdout.decode().strip()
        state.update(status='CAPTURED', snapshot_commit=commit, snapshot_tree=tree,
                     files=captures, lean_count=sum(is_lean(c['path']) for c in captures),
                     captured_file_count=len(captures), vendored_gitlinks=sorted(removals & gitlinks.keys()),
                     ended_at=now(), HEAD_after_capture=git(wt, ['rev-parse', '--verify', 'HEAD']).decode().strip())
        state['HEAD_changed_during_capture'] = state['HEAD_after_capture'] != head
        self.save()
        print(f'[{ordinal}/{total}] captured {len(captures)} files / {state["lean_count"]} Lean; {commit}', flush=True)

    def run(self):
        records = self.records
        # Resolve symlink aliases and handle each writable checkout exactly once.
        unique = []
        seen = set()
        for r in records:
            path = str(Path(r['worktree']).resolve())
            if path not in seen:
                seen.add(path)
                unique.append(r)
        self.manifest['worktree_count'] = len(unique)
        self.save()
        try:
            for i, record in enumerate(unique, 1):
                self.capture_worktree(record, i, len(unique))
            self.manifest.update(status='COMPLETE', ended_at=now(),
                                 unique_content_blobs=len(self.blobs))
        except CaptureBlocked as exc:
            self.manifest.update(status='BLOCKED', ended_at=now(),
                                 blocked_path=exc.path, blocked_reason=exc.reason)
            self.save()
            raise
        except BaseException as exc:
            self.manifest.update(status='INTERRUPTED_OR_ERROR', ended_at=now(),
                                 error_type=type(exc).__name__)
            self.save()
            raise
        self.save()
        return self.manifest


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('commonrepo')
    parser.add_argument('output_directory')
    parser.add_argument('utc_stamp', help='UTC identifier, e.g. 20261020T013000Z')
    args = parser.parse_args()
    if not re.fullmatch(r'\d{8}T\d{6}Z', args.utc_stamp):
        parser.error('UTC stamp must have the form YYYYMMDDTHHMMSSZ')
    try:
        Checkpointer(args.commonrepo, args.output_directory, args.utc_stamp).run()
    except CaptureBlocked as exc:
        print(f'BLOCKED: {exc.path} ({exc.reason}); no refs updated and no push', file=sys.stderr)
        return 2
    return 0


if __name__ == '__main__':
    sys.exit(main())
