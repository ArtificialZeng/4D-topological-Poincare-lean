"""Immutable candidate checks and isolated gates (stdlib, Python >= 3.9).

The caller supplies trusted task allocation and independent semantic review.
PASS dictionaries alone are never kernel evidence: validate_candidate requires
the persisted receipt and hashed artifacts produced by run_lean_gate in the
repository's control store. This is a local workflow trust boundary, not an OS
sandbox or a cryptographic attestation of a human's semantic judgement.

No function updates integration refs, resets a checkout, or force-removes a
worktree. An assembled commit needs its OWN run_lean_gate receipt before the
coordinator can consider a separately guarded fast-forward.
"""

import hashlib
import fcntl
import json
import math
import os
import re
import stat
import subprocess
import tempfile
import time
from pathlib import Path, PurePosixPath


ALLOWED_AXIOMS = frozenset(("propext", "Classical.choice", "Quot.sound"))
SHA_RE = re.compile(r"[0-9a-f]{40}\Z")
TASK_RE = re.compile(r"[A-Za-z][A-Za-z0-9_-]*\Z")
MODULE_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*\Z")
PROTECTED_ROOTS = frozenset(("sources", "tools", ".github"))
PROTECTED_NAMES = frozenset((
    "AGENTS.md", "CLAUDE.md", "lean-toolchain", "lakefile.lean",
    "lakefile.toml", "lake-manifest.json", ".gitattributes", ".gitmodules",
    ".gitignore", ".gitconfig",
))
PROTECTED_PATHS = frozenset(("coord/LOCAL_ENVIRONMENT.json",))


class ValidationError(ValueError):
    """A candidate or gate did not satisfy the required evidence boundary."""


class _WorktreeSetupError(ValidationError):
    def __init__(self, run, worktree, message):
        super().__init__(message)
        self.run, self.worktree = run, worktree


def _digest(data):
    return hashlib.sha256(data).hexdigest()


def _json_bytes(value):
    return (json.dumps(value, sort_keys=True, ensure_ascii=False, indent=2) + "\n").encode()


def _require(condition, message):
    if not condition:
        raise ValidationError(message)


def _sha(value):
    _require(isinstance(value, str) and SHA_RE.fullmatch(value) is not None,
             "Expected an exact lowercase 40-hex commit SHA")
    return value


def _env():
    # Lean elaboration/run_cmd can spawn processes. Do not hand it the host's
    # API keys, provider overrides, tokens, proxies, Python startup hooks, or
    # arbitrary custom variables. A denylist misses unknown credential names.
    # This is environment hygiene, NOT an OS sandbox: HOME/files are unchanged.
    safe = {"PATH", "HOME", "USER", "LOGNAME", "TMPDIR", "TMP", "TEMP",
            "LANG", "LC_ALL", "LC_CTYPE", "LC_MESSAGES", "LC_COLLATE",
            "LC_TIME", "LC_NUMERIC", "LC_MONETARY", "TZ", "SYSTEMROOT",
            "WINDIR", "COMSPEC", "PATHEXT", "TERM"}
    env = {k: v for k, v in os.environ.items() if k.upper() in safe}
    env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull,
               GIT_CONFIG_SYSTEM=os.devnull, GIT_TERMINAL_PROMPT="0",
               GIT_LITERAL_PATHSPECS="1")
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    return env


def _git(repo, *args, data=None, check=True, timeout=60, _index=None):
    command = ["git", "--no-replace-objects", "-c", "core.hooksPath=" + os.devnull,
               "-c", "core.fsmonitor=false", "-c", "commit.gpgsign=false",
               "-c", "core.quotePath=false", "-C", str(repo), *args]
    env = _env()
    if _index is not None:
        # Only private callers construct this absolute, newly allocated index.
        env['GIT_INDEX_FILE'] = str(_index)
    result = subprocess.run(command, input=data, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, env=env, timeout=timeout)
    if check and result.returncode:
        raise ValidationError("git {} failed: {}".format(
            args[0] if args else "", result.stderr.decode(errors="replace").strip()))
    return result


def _repo(repo):
    p = Path(repo).resolve(strict=True)
    _require(_git(p, "rev-parse", "--show-toplevel").stdout.decode().strip() == str(p),
             "repo must be the actual worktree root")
    return p


def _commit(repo, sha):
    sha = _sha(sha)
    actual = _git(repo, "rev-parse", "--verify", sha + "^{commit}").stdout.decode().strip()
    _require(actual == sha, "SHA is not the exact immutable commit object")
    return sha


def _relative(value):
    _require(isinstance(value, str) and bool(value), "Empty/non-string path")
    _require(not any(ord(c) < 32 or ord(c) == 127 for c in value), "Control character in path")
    _require("\\" not in value and ":" not in value, "Non-POSIX or ambiguous path")
    parts = value.split("/")
    _require(not value.startswith("/") and all(p not in ("", ".", "..") for p in parts),
             "Path is not a normalized repository-relative path")
    _require(all(p.lower() != ".git" for p in parts), "Git control path is forbidden")
    return value


def _scopes(values):
    _require(isinstance(values, (list, tuple)) and bool(values), "No declared write scopes")
    out = []
    for value in values:
        _require(isinstance(value, str), "Non-string scope")
        directory = value.endswith("/") or value.endswith("/**")
        path = value[:-3] if value.endswith("/**") else value.rstrip("/")
        _relative(path)
        _require(not any(c in path for c in "*?["), "Only literal paths or trailing /** scopes are supported")
        out.append((path, directory))
    return out


def _protected(path):
    parts = PurePosixPath(path).parts
    return (parts[0] in PROTECTED_ROOTS or path in PROTECTED_PATHS
            or any(p.lower().startswith(".git") for p in parts)
            or any(p in PROTECTED_NAMES for p in parts)
            or path.startswith("coord/proof-orchestrator/")
            or path.startswith("coord/orchestrator/"))


def _in_scope(path, scopes):
    return any(path == prefix or (directory and path.startswith(prefix + "/"))
               for prefix, directory in scopes)


def _tree_entry(repo, sha, path):
    raw = _git(repo, "ls-tree", "-z", sha, "--", path).stdout
    rows = [r for r in raw.split(b"\0") if r]
    if not rows:
        return None
    _require(len(rows) == 1, "Ambiguous tree entry")
    head, name = rows[0].split(b"\t", 1)
    _require(name.decode("utf-8") == path, "Tree path did not resolve literally")
    mode, kind, object_id = head.decode().split()
    return mode, kind, object_id


def _regular_tree_path(repo, sha, path, require_file=False):
    parts = path.split("/")
    for end in range(1, len(parts) + 1):
        entry = _tree_entry(repo, sha, "/".join(parts[:end]))
        if entry is None:
            _require(not require_file, "Missing tracked source: " + path)
            return
        mode, kind, _ = entry
        _require(mode not in ("120000", "160000"), "Symlink/submodule path is forbidden: " + path)
        if end < len(parts):
            _require(kind == "tree", "Path ancestor is not a tree: " + path)
        elif require_file:
            _require(kind == "blob" and mode in ("100644", "100755"), "Not a regular tracked file: " + path)


def _blob(repo, sha, path):
    _relative(path)
    _regular_tree_path(repo, sha, path, require_file=True)
    return _git(repo, "show", sha + ":" + path).stdout


def _changes(repo, candidate_sha, base_sha, allowed_paths):
    candidate_sha = _commit(repo, candidate_sha)
    base_sha = _commit(repo, base_sha)
    _require(_git(repo, "merge-base", "--is-ancestor", base_sha,
                  candidate_sha, check=False).returncode == 0,
             "base_sha is not an ancestor of candidate_sha")
    scopes = _scopes(allowed_paths)
    raw = _git(repo, "diff", "--name-only", "-z", "--no-renames",
               "--no-ext-diff", "--no-textconv", base_sha, candidate_sha, "--").stdout
    paths = [p.decode("utf-8") for p in raw.split(b"\0") if p]
    _require(bool(paths), "Candidate has no changes")
    for path in paths:
        _relative(path)
        _require(not _protected(path), "Protected core/config/reference path changed: " + path)
        _require(_in_scope(path, scopes), "Changed path outside declared scope: " + path)
        _regular_tree_path(repo, base_sha, path)
        _regular_tree_path(repo, candidate_sha, path)
    return paths


def _common(repo):
    raw = _git(repo, "rev-parse", "--git-common-dir").stdout.decode().strip()
    path = Path(raw)
    return (path if path.is_absolute() else repo / path).resolve(strict=True)


def _under(path, parent):
    try:
        path.relative_to(parent)
        return path != parent
    except ValueError:
        return False


def _no_symlink(path, parent):
    _require(_under(path, parent), "Evidence path escapes trusted control store")
    _require(path == path.resolve(), "Noncanonical/symlink evidence path")
    current = parent
    _require(not current.is_symlink(), "Symlink control store")
    for part in path.relative_to(parent).parts:
        current = current / part
        _require(not current.is_symlink(), "Symlink in evidence path")


def _control_store(repo, config=None):
    parent = _common(repo) / "proof-orchestrator"
    requested = Path((config or {}).get("runtime_dir", str(parent)))
    _require(requested.is_absolute(), "runtime_dir must be absolute")
    # Canonical spelling rejects symlink redirects as well as ../ aliases.
    _require(requested == requested.resolve(), "runtime_dir is not canonical")
    _require(requested == parent or _under(requested, parent), "runtime_dir must be in the common Git control store")
    _require(not parent.is_symlink(), "Symlink control store")
    if requested != parent:
        _no_symlink(requested, parent)
    return requested


def _backend(config):
    backend = config.get('validation_backend', 'worktree')
    _require(backend in ('worktree', 'git_blob_snapshot'), 'Unknown trusted validation backend')
    return backend


def _regular_files(root):
    """Do not follow links, devices, sockets, or redirected parents."""
    _require(root.is_dir() and not root.is_symlink(), 'Missing/redirected snapshot directory')
    files = []
    for entry in sorted(root.iterdir()):
        mode = entry.lstat().st_mode
        if stat.S_ISDIR(mode):
            files.extend(_regular_files(entry))
        else:
            _require(stat.S_ISREG(mode), 'Non-regular file in snapshot evidence: ' + str(entry))
            files.append(entry)
    return files


class _SnapshotBudget:
    """One common-store budget, serialized across gates AND assembly probes.

    The byte limit is checked before/after every native process and before PASS.
    Failed process output is retained even if that process exceeded the budget;
    this is fail-closed accounting, not an OS filesystem quota or a sandbox.
    """
    def __init__(self, repo, config):
        self.lock = None
        configured_root = Path(config.get('root', str(repo)))
        _require(configured_root.is_absolute() and configured_root.resolve() == repo,
                 'config.root must identify integration repo')
        parent = _common(repo) / 'proof-orchestrator'
        _require(_control_store(repo, config) == parent,
                 'Snapshot backend requires the common control store; no budget reset in child stores')
        self.limit = config.get('max_retained_gate_snapshots')
        self.bytes = config.get('max_gate_snapshot_bytes')
        self.minimum_free = config.get('minimum_free_disk_bytes', 3 * 1024**3)
        _require(type(self.limit) is int and self.limit > 0
                 and type(self.bytes) is int and self.bytes > 0
                 and type(self.minimum_free) is int and self.minimum_free >= 0,
                 'Snapshot backend requires positive explicit count/aggregate-byte budgets')
        parent.mkdir(parents=True, exist_ok=True)
        self.root = parent / 'blob-snapshots'
        _no_symlink(self.root, parent)
        self.root.mkdir(exist_ok=True)
        lock_path = parent / 'blob-snapshot-budget.lock'
        _no_symlink(lock_path, parent)
        fd = os.open(str(lock_path), os.O_CREAT | os.O_RDWR | getattr(os, 'O_NOFOLLOW', 0), 0o600)
        self.lock = os.fdopen(fd, 'a+b')
        try:
            _require(stat.S_ISREG(os.fstat(fd).st_mode), 'Invalid snapshot budget lock')
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except (OSError, ValidationError):
            self.close()
            raise ValidationError('Snapshot budget is locked or unsafe')
        self.prior_worktrees = sum(1 for p in parent.iterdir()
                                   if p.is_dir() and (p / 'worktree').is_dir())

    def usage(self):
        runs = list(self.root.iterdir())
        _require(all(p.is_dir() and not p.is_symlink() for p in runs), 'Invalid snapshot budget entry')
        return len(runs), sum(p.stat().st_size for run in runs for p in _regular_files(run))

    def check(self, additional=0):
        import shutil
        count, used = self.usage()
        _require(count <= self.limit and used + additional <= self.bytes,
                 'Resource budget: retained snapshot count/aggregate byte limit reached; preserve all evidence')
        _require(shutil.disk_usage(self.root).free >= self.minimum_free + additional,
                 'Resource budget: insufficient free disk for snapshot evidence')
        return count, used

    def allocate(self, label, additional=0):
        count, _ = self.check(additional)
        _require(count < self.limit, 'Resource budget: retained snapshot limit reached; preserve all evidence')
        return Path(tempfile.mkdtemp(prefix=label + '-', dir=str(self.root)))

    def close(self):
        if self.lock is not None:
            self.lock.close()
            self.lock = None


def _snapshot_inputs(repo, sha, sources, environment):
    roles = {s['path']: ['source'] for s in sources}
    roles.setdefault('coord/LOCAL_ENVIRONMENT.json', []).append('trusted_environment')
    if environment is not None:
        _relative(environment)
        roles.setdefault(environment, []).append('environment')
    rows = []
    for name in sorted(roles):
        body = _blob(repo, sha, name)
        mode, kind, blob = _tree_entry(repo, sha, name)
        _require(kind == 'blob', 'Not a tracked input blob')
        rows.append({'path': name, 'mode': mode, 'blob': blob, 'sha256': _digest(body),
                     'bytes': len(body), 'roles': roles[name]})
    return {'schema': 'proof-orchestrator/git-blob-snapshot/v1',
            'candidate_sha': sha, 'inputs': rows}


def _write_snapshot(repo, sha, run, manifest):
    root = run / 'snapshot'
    root.mkdir(exist_ok=False)
    for row in manifest['inputs']:
        p = root / row['path']
        p.parent.mkdir(parents=True, exist_ok=True)
        _no_symlink(p, run)
        body = _blob(repo, sha, row['path'])
        _require(_digest(body) == row['sha256'], 'Input blob drift')
        with p.open('xb') as stream:
            stream.write(body)
        p.chmod(0o755 if row['mode'] == '100755' else 0o644)
    payload = _json_bytes(manifest)
    path = run / 'snapshot-manifest.json'
    with path.open('xb') as stream:
        stream.write(payload)
    # This immutable object anchors the manifest independently of mutable files
    # and the receipt. No ref is advanced; retained original commits own inputs.
    blob = _git(repo, 'hash-object', '-w', '--stdin', data=payload).stdout.decode().strip()
    return {'root': str(root), 'manifest': str(path), 'sha256': _digest(payload), 'git_blob': blob}


def _verify_snapshot(repo, sha, run, info, sources, environment):
    _require(isinstance(info, dict), 'Missing source snapshot binding')
    root, path = run / 'snapshot', run / 'snapshot-manifest.json'
    _require(info.get('root') == str(root) and info.get('manifest') == str(path), 'Snapshot path mismatch')
    _no_symlink(path, _common(repo) / 'proof-orchestrator')
    payload = path.read_bytes()
    _require(_digest(payload) == info.get('sha256'), 'Snapshot manifest hash mismatch')
    blob = info.get('git_blob')
    _require(isinstance(blob, str) and re.fullmatch(r'[0-9a-f]{40}|[0-9a-f]{64}', blob), 'Invalid manifest blob id')
    _require(_git(repo, 'cat-file', 'blob', blob).stdout == payload, 'Immutable snapshot manifest differs')
    expected = _snapshot_inputs(repo, sha, sources, environment)
    _require(json.loads(payload) == expected, 'Snapshot manifest does not match exact candidate inputs')
    files = _regular_files(root)
    _require({str(p.relative_to(root)) for p in files} == {r['path'] for r in expected['inputs']},
             'Snapshot source omissions or unexpected files')
    for row in expected['inputs']:
        p = root / row['path']
        _no_symlink(p, run)
        _require(stat.S_IMODE(p.lstat().st_mode) == (0o755 if row['mode'] == '100755' else 0o644)
                 and _digest(p.read_bytes()) == row['sha256'], 'Snapshot source bytes/mode mismatch: ' + row['path'])
    return root


def _source_plan(repo, sha, task_id, sources):
    """Deterministic output layout; only byte-identical, task-local audit collisions."""
    _require(isinstance(task_id, str) and TASK_RE.fullmatch(task_id), "Unsafe task id")
    groups, plan = {}, []
    for index, source in enumerate(sources):
        name = _relative(source.get("path"))
        module = Path(name).stem
        _require(name.endswith(".lean"), "Non-Lean source in output plan")
        _require(MODULE_RE.fullmatch(module) and module not in ("Init", "Lean", "Std", "Lake"),
                 "Unsafe/reserved flat source module")
        body = _blob(repo, sha, name)
        _require(source == {"path": name, "module": module, "sha256": _digest(body)},
                 "Source inventory differs from exact candidate blob")
        group = groups.setdefault(module, [])
        if group:
            prefix = "coord/milestones/" + task_id + "/"
            _require(name.startswith(prefix) and group[0]["source"].startswith(prefix)
                     and body == _blob(repo, sha, group[0]["source"]),
                     "Duplicate module is not a byte-identical same-task milestone audit")
        row = {"source": name, "module": module,
               "object": (("duplicate-objects/%04d/" % index) if group else "objects/") + module + ".olean",
               "log": (("compile-%04d-" % index) if group else "") + module + ".txt"}
        group.append(row); plan.append(row)
    _require(len({r["source"] for r in plan}) == len(plan), "Duplicate source paths")
    for group in groups.values():
        if len(group) > 1:
            for row in group:
                row["zero_audit"] = "zero-owned-%04d" % plan.index(row)
    return plan


def _compile_command(tool, worktree, run, row):
    p = worktree / row["source"]
    return [str(tool), "-DautoImplicit=false", "-DmaxHeartbeats=8000000",
            "--root=" + str(p.parent), str(p), "-o", str(run / row["object"])]


def _anchored_receipt(repo, supplied):
    _require(isinstance(supplied, dict), "validation must be a gate receipt dictionary")
    path = Path(supplied.get("receipt_path", ""))
    _require(path.is_absolute(), "Missing persisted kernel receipt")
    parent = _common(repo) / "proof-orchestrator"
    _no_symlink(path, parent)
    _require(path.name == "receipt.json" and path.is_file(), "Missing authoritative gate receipt")
    payload = path.read_bytes()
    _require(_digest(payload) == supplied.get("receipt_sha256"), "Kernel receipt hash mismatch")
    receipt = json.loads(payload)
    _require(isinstance(receipt, dict), "Malformed persisted receipt")
    claimed = {k: v for k, v in supplied.items() if k not in ("receipt_path", "receipt_sha256")}
    _require(receipt == claimed, "Supplied validation differs from persisted gate result")
    schema = receipt.get('schema')
    _require(schema in ('proof-orchestrator/lean-gate/v1', 'proof-orchestrator/lean-gate/v2'),
             'Unknown kernel receipt schema')
    _require(receipt.get("status") == "PASS", "Kernel gate did not PASS")
    _require(receipt.get("outputs_isolated") is True, "Gate did not isolate outputs")
    candidate = _commit(repo, receipt.get("candidate_sha"))
    if schema == 'proof-orchestrator/lean-gate/v1':
        _require(receipt.get("source_compiled_from_candidate_worktree") is True, "Gate did not compile candidate worktree")
        _require(receipt.get("worktree_head_after") == candidate, "Gate worktree HEAD changed")
        worktree = Path(receipt.get("worktree", ""))
        _require(worktree == path.parent / "worktree" and worktree.is_dir(), "Missing retained candidate worktree")
        _no_symlink(worktree, parent)
        _require(_common(worktree) == _common(repo)
                 and _git(worktree, "rev-parse", "HEAD").stdout.decode().strip() == candidate,
                 "Retained worktree is not at the exact candidate SHA")
    else:
        _require(path.parent.parent == parent / 'blob-snapshots'
                 and receipt.get('backend') == 'git_blob_snapshot'
                 and receipt.get('source_compiled_from_git_snapshot') is True
                 and receipt.get('snapshot_verified_after') is True,
                 'Missing trusted v2 snapshot gate binding')
        environment = receipt.get('environment', {}).get('path')
        worktree = _verify_snapshot(repo, candidate, path.parent, receipt.get('source_snapshot'),
                                    receipt.get('sources', []), environment)
    artifacts = receipt.get("artifacts")
    _require(isinstance(artifacts, list) and bool(artifacts), "Missing kernel evidence artifacts")
    artifacts_by_name = {}
    for row in artifacts:
        _require(isinstance(row, dict), "Malformed evidence entry")
        name = _relative(row.get("path"))
        artifact = path.parent / name
        _no_symlink(artifact, parent)
        _require(artifact.is_file() and _digest(artifact.read_bytes()) == row.get("sha256"),
                 "Kernel evidence hash mismatch: " + name)
        _require(name not in artifacts_by_name, "Duplicate evidence path")
        artifacts_by_name[name] = artifact
    if schema == 'proof-orchestrator/lean-gate/v2':
        expected_files = {str(p.relative_to(path.parent)) for p in _regular_files(path.parent)
                          if p != path}
        _require(set(artifacts_by_name) == expected_files, 'Snapshot evidence omitted an artifact')
        manifest = json.loads((path.parent / 'snapshot-manifest.json').read_bytes())
        trusted = next(r for r in manifest['inputs'] if 'trusted_environment' in r['roles'])
        _require(receipt.get('trusted_environment_sha256') == trusted['sha256'], 'Trusted snapshot environment mismatch')
        if environment is not None:
            _require(receipt['environment'] == {'path': environment, 'sha256':
                     next(r['sha256'] for r in manifest['inputs'] if r['path'] == environment)},
                     'Tracked environment binding mismatch')
    _require("axioms.txt" in artifacts_by_name and "AllOwned.lean" in artifacts_by_name,
             "Missing actual all-owned audit evidence")
    kernel, axioms = receipt.get("kernel", {}), receipt.get("axioms", {})
    _require(kernel.get("status") == "PASS" and type(kernel.get("exit_code")) is int and kernel.get("exit_code") == 0,
             "Missing passing kernel compilation")
    _require(axioms.get("status") == "PASS" and axioms.get("exit_code") == 0,
             "Missing passing native axiom audit")
    _require(axioms.get("all_owned") is True and axioms.get("safety_checked") is True,
             "All-owned/private/generated safety audit was not performed")
    _require(set(axioms.get("allowed_axioms", [])) == ALLOWED_AXIOMS, "Wrong allowed-axiom policy")
    declarations = axioms.get("declarations")
    _require(isinstance(declarations, list) and bool(declarations), "No owned declaration evidence")
    _require(axioms.get("count") == len(declarations), "Owned declaration census mismatch")
    actual_declarations, loaded = _parse_audit(artifacts_by_name["axioms.txt"].read_text(),
                                              axioms.get("modules", []))
    _require(declarations == actual_declarations, "Declaration receipt disagrees with raw native audit")
    _require(loaded == receipt.get("actual_loader"), "Loader receipt disagrees with native audit")
    sources = receipt.get("sources", [])
    _require(isinstance(sources, list) and bool(sources), "Missing source evidence")
    _require(set(axioms.get("modules", [])) == {s.get("module") for s in sources},
             "All-owned module coverage mismatch")
    _require(artifacts_by_name["AllOwned.lean"].read_text() == _audit_source(axioms["modules"]),
             "All-owned reader differs from the trusted complete native audit")
    plan = _source_plan(repo, candidate, receipt.get("task"), sources)
    _require(receipt.get("source_plan", plan) == plan, "Source output plan mismatch")
    zero_rows = [row for row in plan if "zero_audit" in row]
    expected_zero = [dict(row, command=[receipt["tool"], "--stdin"], exit_code=0) for row in zero_rows]
    _require(receipt.get("zero_owned_audits", []) == expected_zero
             and all(type(z.get("exit_code")) is int for z in receipt.get("zero_owned_audits", [])),
             "Missing per-copy zero-owned audits")
    for row in zero_rows:
        reader_name, log_name = row["zero_audit"] + ".lean", row["zero_audit"] + ".txt"
        _require(reader_name in artifacts_by_name and log_name in artifacts_by_name,
                 "Missing isolated zero-owned evidence")
        _require(artifacts_by_name[reader_name].read_text() == _audit_source([row["module"]]),
                 "Zero-owned reader is not the complete native audit")
        decls, zero_loaded = _parse_audit(artifacts_by_name[log_name].read_text(), [row["module"]], allow_empty=True)
        _require(not decls and [p for m, p in zero_loaded if m == row["module"]] == [str(path.parent / row["object"])],
                 "Audit copy owns declarations or loaded a fallback")
    runs = kernel.get("runs", [])
    _require(isinstance(runs, list) and len(runs) == len(sources), "Missing whole-source compile runs")
    for source, row, compile_run in zip(sources, plan, runs):
        _require(compile_run.get("command") == _compile_command(receipt["tool"], worktree, path.parent, row)
                 and compile_run.get("log") == row["log"], "Source compile command/log mismatch")
        _require(compile_run.get("module") == source.get("module")
                 and type(compile_run.get("exit_code")) is int
                 and compile_run.get("exit_code") == 0, "Incomplete successful source compile evidence")
        log_name = compile_run.get("log")
        _require(log_name in artifacts_by_name, "Missing actual source compile log")
        compile_log = artifacts_by_name[log_name].read_bytes()
        _require(_digest(compile_log) == compile_run.get("diagnostics_sha256"), "Compile-log hash mismatch")
        _require(not re.search(rb"sorryAx|declaration uses ['\"]sorry|error:", compile_log),
                 "Rejected source compile diagnostic")
        obj_name = row["object"]
        _require(obj_name in artifacts_by_name, "Missing fresh owned object evidence")
        primary = next(r for r in plan if r["module"] == source["module"])
        _require([p for m, p in loaded if m == source["module"]] == [str(path.parent / primary["object"])],
                 "Receipt loaded a fallback target object")
    _require(not any(_under(Path(p), path.parent / "duplicate-objects") for _, p in loaded),
             "Duplicate audit prefix entered the mathematical loader")
    for source in sources:
        path_name = _relative(source.get("path"))
        _require(_digest(_blob(repo, receipt["candidate_sha"], path_name)) == source.get("sha256"),
                 "Compiled source hash differs from candidate Git blob: " + path_name)
    _require(receipt.get("source_sha256") == {s["path"]: s["sha256"] for s in sources},
             "Source hash inventory mismatch")
    return receipt


def validate_candidate(repo, candidate_sha, base_sha, allowed_paths, review,
                       validation, expected_owner=None):
    """Return PASS/FAIL; never accept symbolic refs or a free-standing PASS claim.

    Review fields: status=PASS, candidate_sha, owner, reviewer (different from
    owner), semantic_checked=True. Supply expected_owner from trusted task state.
    Validation is the exact serializable return value of run_lean_gate.
    """
    result = {"status": "FAIL", "ok": False, "candidate_sha": candidate_sha,
              "base_sha": base_sha, "changed_paths": [], "errors": []}
    try:
        repo = _repo(repo)
        result["changed_paths"] = _changes(repo, candidate_sha, base_sha, allowed_paths)
        _require(isinstance(review, dict), "Missing independent review")
        _require(review.get("status") == "PASS", "Independent review did not PASS")
        _require(review.get("candidate_sha") == candidate_sha, "Review is for a different SHA")
        _require(review.get("semantic_checked") is True, "Review did not check semantics")
        receipt = _anchored_receipt(repo, validation)
        _require(receipt.get("candidate_sha") == candidate_sha, "Kernel receipt is for a different SHA")
        _require(receipt.get("base_sha") == base_sha, "Kernel receipt is for a different base")
        owner = expected_owner if expected_owner is not None else receipt.get("owner")
        _require(isinstance(owner, str) and bool(owner.strip()), "Missing authoritative owner")
        _require(receipt.get("owner") == owner and review.get("owner") == owner, "Owner identity mismatch")
        reviewer = review.get("reviewer")
        _require(isinstance(reviewer, str) and bool(reviewer.strip()), "Missing reviewer identity")
        _require(reviewer.strip().casefold() != owner.strip().casefold(), "Owner cannot review own candidate")
        source_paths = set(receipt["source_sha256"])
        changed_lean = {p for p in result["changed_paths"] if p.endswith(".lean")}
        _require(changed_lean.issubset(source_paths), "Changed Lean source omitted from whole-source gate")
        for source in source_paths:
            _require(not _protected(source) and _in_scope(source, _scopes(allowed_paths)),
                     "Gate source is outside the declared candidate scope")
        result.update(status="PASS", ok=True, owner=owner, reviewer=reviewer,
                      receipt_path=validation["receipt_path"],
                      receipt_sha256=validation["receipt_sha256"],
                      all_owned_count=receipt["axioms"]["count"])
    except (ValidationError, OSError, ValueError, KeyError, TypeError, AttributeError,
            subprocess.SubprocessError, UnicodeError) as exc:
        result["errors"].append(str(exc))
    return result


def _remaining(deadline):
    left = deadline - time.monotonic()
    _require(left > 0, "Whole validation gate timeout exhausted")
    return left


def _isolated(repo, sha, config, label, deadline=None):
    root = Path(config.get("root", str(repo)))
    _require(root.is_absolute() and root.resolve() == repo, "config.root must identify integration repo")
    store = _control_store(repo, config)
    store.mkdir(parents=True, exist_ok=True)
    import shutil
    retained = sum(1 for p in store.iterdir() if p.is_dir() and (p / 'worktree').is_dir())
    _require(retained < config.get('max_retained_gate_worktrees', 24),
             'Resource budget: retained verification worktree limit reached; preserve all evidence')
    _require(shutil.disk_usage(store).free >= config.get('minimum_free_disk_bytes', 3 * 1024**3),
             'Resource budget: insufficient free disk for another verification worktree')
    run = Path(tempfile.mkdtemp(prefix=label + "-", dir=str(store)))
    worktree = run / "worktree"
    try:
        _git(repo, "worktree", "add", "--detach", str(worktree), sha,
             timeout=_remaining(deadline) if deadline is not None else 60)
        _require(_git(worktree, "rev-parse", "HEAD", timeout=_remaining(deadline) if deadline is not None else 60).stdout.decode().strip() == sha,
                 "Detached worktree is not at the exact requested SHA")
    except (ValidationError, OSError, subprocess.SubprocessError) as exc:
        raise _WorktreeSetupError(run, worktree, str(exc)) from exc
    return run, worktree


def _record(run, receipt):
    path = run / "receipt.json"
    _require(not path.exists(), "Refusing to overwrite a gate receipt")
    payload = _json_bytes(receipt)
    with path.open("xb") as stream:
        stream.write(payload)
        stream.flush()
        os.fsync(stream.fileno())
    return dict(receipt, receipt_path=str(path), receipt_sha256=_digest(payload))


def _parse_audit(log, modules, allow_empty=False):
    _require(isinstance(modules, list) and bool(modules) and len(set(modules)) == len(modules),
             "Missing/duplicate owned modules")
    declarations, loaded, seen, found_modules = [], [], set(), []
    for line in log.splitlines():
        if line.startswith("MODULE\t"):
            found_modules.append(line.split("\t", 1)[1])
        elif line.startswith("LOAD\t"):
            fields = line.split("\t", 2)
            _require(len(fields) == 3, "Malformed native loader record")
            loaded.append(fields[1:])
        elif line.startswith("DECL\t"):
            fields = line.split("\t")
            _require(len(fields) == 6, "Malformed native declaration record")
            _, module, name, internal, private, raw_axioms = fields
            _require(module in modules and name not in seen, "Wrong/duplicate native declaration owner")
            _require(internal in ("true", "false") and private in ("true", "false"), "Invalid native flags")
            _require(raw_axioms.startswith("[") and raw_axioms.endswith("]"), "Malformed native axiom list")
            axioms = [x.strip() for x in raw_axioms[1:-1].split(",") if x.strip()]
            _require(set(axioms).issubset(ALLOWED_AXIOMS), "Nonstandard axiom in native result")
            seen.add(name)
            declarations.append({"module": module, "name": name, "internal": internal == "true",
                                 "private": private == "true", "axioms": axioms})
    _require(found_modules == modules, "Native audit did not visit every owned module")
    _require(bool(declarations) or allow_empty, "Native audit returned no owned declarations")
    _require(not re.search(r"sorryAx|declaration uses ['\"]sorry|error:", log), "Rejected native diagnostic")
    return declarations, loaded


def _audit_source(modules):
    return "".join("import " + m + "\n" for m in modules) + "import Lean\n" + r'''open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let targets : Array Name := #[''' + ",".join("`" + m for m in modules) + r''']
 let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
 for m in targets do
  unless env.header.moduleNames.contains m do throwError "Missing module {m}"
  liftIO <| IO.println s!"MODULE\t{m}"
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
 for (n,ci) in env.constants.toList do
  if let some i := env.getModuleIdxFor? n then
   let owner := env.header.moduleNames[i.toNat]!
   if targets.contains owner then
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
     throwError "Rejected declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Bad axioms {n}: {axs}"
    liftIO <| IO.println s!"DECL\t{owner}\t{n}\t{n.isInternalDetail}\t{isPrivateName n}\t{axs.toList}"
'''


def run_lean_gate(repo, sha, task, config):
    """Compile exact candidate sources with a retained, immutable input binding.

    task: id, owner, candidate_sha, base_sha, allowed_paths, ordered sources,
    optional environment (a tracked repo-relative JSON with LEAN_PATH).
    config: root, runtime_dir under commonGit/proof-orchestrator, optional
    validation_timeout_seconds (default 900). Tool/cache locations come from the
    integration checkout's trusted coord/LOCAL_ENVIRONMENT.json.

    For an assembled-union gate, pass a NEW task copy with candidate_sha set to
    assembled_sha and base_sha to the probed integration HEAD. Never relabel a
    candidate receipt as an assembled-union receipt.
    """
    started = time.monotonic()
    receipt = {"schema": "proof-orchestrator/lean-gate/v1", "status": "FAIL",
               "candidate_sha": sha, "errors": []}
    run, budget = None, None
    try:
        repo = _repo(repo)
        _commit(repo, sha)
        _require(isinstance(task, dict) and isinstance(config, dict), "Malformed task/config")
        backend = _backend(config)
        task_id, owner, base = task.get("id"), task.get("owner"), task.get("base_sha")
        _require(isinstance(task_id, str) and TASK_RE.fullmatch(task_id), "Unsafe task id")
        _require(isinstance(owner, str) and bool(owner.strip()), "Missing task owner")
        _require(task.get("candidate_sha") == sha, "Task candidate SHA mismatch")
        changed = _changes(repo, sha, base, task.get("allowed_paths"))
        source_names = task.get("sources")
        _require(isinstance(source_names, list) and bool(source_names), "No task sources")
        _require(len(set(source_names)) == len(source_names), "Duplicate source paths")
        sources, modules = [], []
        scopes = _scopes(task["allowed_paths"])
        for name in source_names:
            _relative(name)
            _require(name.endswith(".lean") and not _protected(name) and _in_scope(name, scopes), "Invalid gate source scope")
            module = Path(name).stem
            sources.append({"path": name, "module": module, "sha256": _digest(_blob(repo, sha, name))})
        plan = _source_plan(repo, sha, task_id, sources)
        modules = list(dict.fromkeys(s["module"] for s in sources))
        _require({p for p in changed if p.endswith(".lean")}.issubset(set(source_names)),
                 "Changed Lean source omitted from gate")
        trusted_config_path = repo / "coord/LOCAL_ENVIRONMENT.json"
        _require(not trusted_config_path.is_symlink(), "Symlink trusted environment")
        trusted_config_bytes = trusted_config_path.read_bytes()
        local = json.loads(trusted_config_bytes)
        tool = Path(local["lean"]).resolve(strict=True)
        timeout = config.get("validation_timeout_seconds", 900)
        _require(type(timeout) in (int, float) and math.isfinite(timeout) and timeout > 0, "Invalid validation timeout")
        deadline = started + timeout
        if backend == 'git_blob_snapshot':
            _no_symlink(trusted_config_path, repo)
            _require(_blob(repo, sha, 'coord/LOCAL_ENVIRONMENT.json') == trusted_config_bytes,
                     'Trusted environment must equal the exact tracked candidate blob for snapshot gates')
            manifest = _snapshot_inputs(repo, sha, sources, task.get('environment'))
            budget = _SnapshotBudget(repo, config)
            run = budget.allocate(task_id, sum(r['bytes'] for r in manifest['inputs'])
                                  + len(_json_bytes(manifest)) + 8192)
            snapshot = _write_snapshot(repo, sha, run, manifest)
            worktree = _verify_snapshot(repo, sha, run, snapshot, sources, task.get('environment'))
            receipt.update(schema='proof-orchestrator/lean-gate/v2', backend=backend,
                           source_snapshot=snapshot, source_compiled_from_git_snapshot=True,
                           resource_budget={'max_retained_gate_snapshots': budget.limit,
                                            'max_gate_snapshot_bytes': budget.bytes,
                                            'prior_retained_worktrees': budget.prior_worktrees,
                                            'scope': 'All blob-snapshots in the common control store, including failed gates and assembly probes'})
        else:
            run, worktree = _isolated(repo, sha, config, task_id, deadline=deadline)
        objects = run / "objects"
        objects.mkdir(exist_ok=False)
        receipt.update(task=task_id, owner=owner, base_sha=base, sources=sources, source_plan=plan,
                       source_sha256={s["path"]: s["sha256"] for s in sources},
                       objects=str(objects), outputs_isolated=True, changed_paths=changed,
                       trusted_environment_sha256=_digest(trusted_config_bytes),
                       child_environment_policy="OS allowlist plus constructed LEAN_PATH/Git controls; no inherited API/provider/token variables",
                       tool=str(tool), tool_sha256=_digest(tool.read_bytes()),
                       gate_timeout_seconds=timeout, timeout_scope="One monotonic deadline for the whole gate, including all source compilations and native audit",
                       dependency_scope="Inherited accepted native/research caches; no recursive rebuild or full dependency hash lock; not L3.")
        if backend == 'worktree':
            receipt.update(worktree=str(worktree), source_compiled_from_candidate_worktree=True)
        environment = task.get("environment")
        if environment:
            _relative(environment)
            ecfg_bytes = _blob(repo, sha, environment)
            ecfg = json.loads(ecfg_bytes)
            paths = ecfg["LEAN_PATH"].split(os.pathsep)
            receipt["environment"] = {"path": environment, "sha256": _digest(ecfg_bytes)}
        else:
            old = Path(local["legacy_root"])
            paths = [str(old / "stable435/formal/.lake/build/lib/lean"),
                     str(old / "stable435/differential-geometry/.lake/build/lib/lean")]
            packages = old / "stable435/formal/.lake/packages"
            if packages.is_dir():
                paths += [str(p / ".lake/build/lib/lean") for p in sorted(packages.iterdir()) if p.is_dir()]
        dep_paths = []
        for raw_path in paths:
            _require(bool(raw_path), "Empty LEAN_PATH element")
            path = Path(raw_path)
            if not path.is_absolute():
                if backend == 'git_blob_snapshot':
                    _relative(raw_path)
                path = worktree / path
                if backend == 'git_blob_snapshot':
                    _require(path.is_dir() and not path.is_symlink(),
                             'Missing/redirected relative snapshot dependency; no working-tree fallback')
                    _no_symlink(path, run)
            path = path.resolve()
            _require(not any((path / (m + ".olean")).exists() for m in modules), "Target-object fallback in dependency path")
            dep_paths.append(str(path))
        env = _env()
        env.pop("LEAN_SYSROOT", None)
        env.pop("LEAN_SRC_PATH", None)
        # Standard modules precede historical partial overlays, as in the
        # accepted integration helper; new target objects precede everything.
        env["LEAN_PATH"] = os.pathsep.join([str(objects), str(tool.parent.parent / "lib/lean"), *dep_paths])
        if budget:
            budget.check()
        version = subprocess.run([str(tool), "--version"], env=env, capture_output=True,
                                 text=True, timeout=_remaining(deadline))
        if budget:
            budget.check()
        _require(version.returncode == 0 and re.search(r"version 4\.35\.0,", version.stdout), "Not pinned official Lean 4.35.0")
        receipt["tool_version"] = version.stdout.strip()
        runs = []
        receipt["kernel"] = {"status": "FAIL", "exit_code": None, "runs": runs}
        receipt["zero_owned_audits"] = []
        for source, row in zip(sources, plan):
            p = worktree / source["path"]
            _require(not p.is_symlink() and _digest(p.read_bytes()) == source["sha256"], "Candidate worktree source mismatch")
            (run / row["object"]).parent.mkdir(parents=True, exist_ok=True)
            command = _compile_command(tool, worktree, run, row)
            if budget:
                budget.check()
            proc = subprocess.run(command, cwd=p.parent, env=env, capture_output=True,
                                  text=True, timeout=_remaining(deadline))
            log = proc.stdout + proc.stderr
            log_name = row["log"]
            (run / log_name).write_text(log)
            runs.append({"module": source["module"], "command": command, "exit_code": proc.returncode,
                         "log": log_name, "diagnostics_sha256": _digest(log.encode())})
            if budget:
                budget.check()
            _require(proc.returncode == 0 and not re.search(r"sorryAx|declaration uses ['\"]sorry|error:", log),
                     "Lean compilation failed: " + source["path"])
            _require(_digest(p.read_bytes()) == source["sha256"], "Source changed during compilation")
            if "zero_audit" in row:
                audit = _audit_source([row["module"]])
                (run / (row["zero_audit"] + ".lean")).write_text(audit)
                isolated_env = dict(env, LEAN_PATH=str((run / row["object"]).parent) + os.pathsep + env["LEAN_PATH"])
                zero = subprocess.run([str(tool), "--stdin"], input=audit, cwd=worktree, env=isolated_env,
                                      capture_output=True, text=True, timeout=_remaining(deadline))
                log = zero.stdout + zero.stderr
                (run / (row["zero_audit"] + ".txt")).write_text(log)
                if budget:
                    budget.check()
                _require(zero.returncode == 0, "Isolated native zero-owned audit failed")
                decls, zero_loaded = _parse_audit(log, [row["module"]], allow_empty=True)
                _require(not decls and [p for m, p in zero_loaded if m == row["module"]] == [str(run / row["object"])],
                         "Duplicate audit owns declarations or loaded a fallback")
                receipt["zero_owned_audits"].append(dict(row, command=[str(tool), "--stdin"], exit_code=zero.returncode))
        receipt["kernel"].update(status="PASS", exit_code=0)
        audit = _audit_source(modules)
        (run / "AllOwned.lean").write_text(audit)
        if budget:
            budget.check()
        proc = subprocess.run([str(tool), "--stdin"], input=audit, cwd=worktree, env=env,
                              capture_output=True, text=True, timeout=_remaining(deadline))
        log = proc.stdout + proc.stderr
        (run / "axioms.txt").write_text(log)
        if budget:
            budget.check()
        _require(proc.returncode == 0, "Native all-owned axiom/safety audit failed")
        declarations, loaded = _parse_audit(log, modules)
        for module in modules:
            selected = [p for m, p in loaded if m == module]
            _require(selected == [str(objects / (module + ".olean"))], "Owned module did not load fresh target object")
        receipt["axioms"] = {"status": "PASS", "exit_code": 0, "all_owned": True,
                             "safety_checked": True, "allowed_axioms": sorted(ALLOWED_AXIOMS),
                             "modules": modules, "count": len(declarations), "declarations": declarations}
        _require(not any(_under(Path(p), run / "duplicate-objects") for _, p in loaded),
                 "Duplicate audit prefix entered the mathematical loader")
        receipt["actual_loader"] = loaded
        _require(all(_digest((worktree / s["path"]).read_bytes()) == s["sha256"] for s in sources), "Source drift during audit")
        _require(trusted_config_path.read_bytes() == trusted_config_bytes and _digest(tool.read_bytes()) == receipt["tool_sha256"], "Trusted compiler/config changed")
        if backend == 'git_blob_snapshot':
            _verify_snapshot(repo, sha, run, snapshot, sources, task.get('environment'))
            receipt['snapshot_verified_after'] = True
        else:
            receipt["worktree_head_after"] = _git(worktree, "rev-parse", "HEAD", timeout=_remaining(deadline)).stdout.decode().strip()
            _require(receipt["worktree_head_after"] == sha, "Gate changed candidate HEAD")
        _remaining(deadline)
        receipt["status"] = "PASS"
    except (ValidationError, OSError, ValueError, KeyError, TypeError, AttributeError,
            subprocess.SubprocessError, UnicodeError) as exc:
        if isinstance(exc, _WorktreeSetupError):
            run = exc.run
            receipt["worktree"] = str(exc.worktree)
        receipt["errors"].append(str(exc))
    if run is not None:
        receipt["gate_elapsed_seconds"] = max(0, time.monotonic() - started)
        artifacts = []
        if not budget:
            for p in sorted(run.iterdir()):
                if p.is_file() and not p.is_symlink():
                    artifacts.append({"path": p.name, "sha256": _digest(p.read_bytes())})
            objects = run / "objects"
            if objects.is_dir():
                artifacts += [{"path": "objects/" + p.name, "sha256": _digest(p.read_bytes())}
                              for p in sorted(objects.iterdir()) if p.is_file() and not p.is_symlink()]
            duplicates = run / "duplicate-objects"
            if duplicates.is_dir():
                artifacts += [{"path": str(p.relative_to(run)), "sha256": _digest(p.read_bytes())}
                              for p in sorted(duplicates.rglob("*")) if p.is_file() and not p.is_symlink()]
        if budget:
            try:
                artifacts = [{'path': str(p.relative_to(run)), 'sha256': _digest(p.read_bytes())}
                             for p in _regular_files(run)]
                receipt['artifacts'] = artifacts
                budget.check(len(_json_bytes(receipt)) + 8192)
            except (ValidationError, OSError) as exc:
                receipt['status'] = 'FAIL'
                receipt['errors'].append(str(exc))
            receipt['snapshot_retained'] = True
        else:
            receipt['worktree_retained'] = True
        receipt['artifacts'] = artifacts
        try:
            return _record(run, receipt)
        finally:
            if budget:
                budget.close()
    if budget:
        budget.close()
    return receipt


def probe_cherry_pick(repo, candidate_sha, base_sha, config):
    """Test the complete base..candidate patch in a detached integration clone.

    --check/--index apply is deliberately conservative: conflicts fail without
    changing integration. commit-tree creates an unreferenced assembled object;
    it runs no commit hooks and advances no branch. This is NOT an acceptance
    receipt. The coordinator must gate the assembled_sha and compare the current
    integration HEAD to integration_head before any separately guarded ff-only.
    """
    result = {"status": "FAIL", "candidate_sha": candidate_sha, "base_sha": base_sha,
              "errors": [], "integration_updated": False, "requires_union_gate": True}
    run, budget, identity = None, None, None
    try:
        repo = _repo(repo)
        _commit(repo, candidate_sha)
        _commit(repo, base_sha)
        _require(_git(repo, "merge-base", "--is-ancestor", base_sha, candidate_sha,
                      check=False).returncode == 0, "Candidate base is not an ancestor")
        head = _git(repo, "rev-parse", "HEAD").stdout.decode().strip()
        backend = _backend(config)
        if backend == 'git_blob_snapshot':
            # Even a clean `status` can refresh the real index's stat/cache
            # bytes. Fingerprint first and suppress that optional write.
            identity = _integration_identity(repo)
            _require(identity['head'].decode().strip() == head, 'Integration HEAD changed before probe')
            status = _git(repo, '--no-optional-locks', 'status', '--porcelain', '-z', '--untracked-files=normal')
        else:
            status = _git(repo, 'status', '--porcelain', '-z', '--untracked-files=normal')
        _require(status.stdout == b'', 'Integration worktree is dirty')
        result["integration_head"] = head
        if backend == 'git_blob_snapshot':
            budget = _SnapshotBudget(repo, config)
            run = budget.allocate('merge-probe', 8192)
            worktree, index = repo, run / 'assembly.index'
            _git(repo, 'read-tree', head, _index=index)
            result.update(assembly_backend='separate_index/v2', run_dir=str(run),
                          assembly_index=str(index), snapshot_retained=True,
                          integration_index_sha256=_digest(identity['index']))
        else:
            run, worktree = _isolated(repo, head, config, "merge-probe")
            result.update(worktree=str(worktree), worktree_retained=True)
        changed = [p.decode('utf-8') for p in _git(repo, 'diff', '--name-only', '-z',
                    '--no-renames', base_sha, candidate_sha, '--').stdout.split(b'\0') if p]
        duplicates = []
        for path in changed:
            _relative(path)
            if budget:
                _require(not _protected(path), 'Protected assembly path')
                for commit in (base_sha, candidate_sha, head):
                    _regular_tree_path(repo, commit, path)
            # Contracts may already have been published verbatim for peer review.
            # Only identical newly-added plain Markdown metadata is idempotent;
            # proof files, modified contracts and real conflicts still fail closed.
            entry = _tree_entry(repo, candidate_sha, path)
            if (path.startswith('coord/tasks/') and path.endswith('.md')
                    and _tree_entry(repo, base_sha, path) is None
                    and entry and entry[:2] == ('100644', 'blob')
                    and _tree_entry(repo, head, path) == entry):
                duplicates.append({'path': path, 'blob': entry[2]})
        omitted = {d['path'] for d in duplicates}
        remaining = [p for p in changed if p not in omitted]
        _require(bool(remaining), 'No unapplied candidate content')
        result['already_present_identical_contracts'] = duplicates
        patch = _git(repo, '--literal-pathspecs', "diff", "--binary", "--full-index", "--no-renames",
                     "--no-ext-diff", "--no-textconv", base_sha, candidate_sha, "--", *remaining).stdout
        _require(bool(patch), "Empty candidate patch")
        (run / "candidate.patch").write_bytes(patch)
        if budget:
            budget.check()
            _no_symlink(index, run)
            _git(repo, 'apply', '--check', '--cached', '-', data=patch, _index=index)
            _git(repo, 'apply', '--cached', '-', data=patch, _index=index)
            tree = _git(repo, 'write-tree', _index=index).stdout.decode().strip()
            budget.check()
        else:
            _git(worktree, "apply", "--check", "--index", "-", data=patch)
            _git(worktree, "apply", "--index", "-", data=patch)
            tree = _git(worktree, "write-tree").stdout.decode().strip()
        # No `git commit`, checkout overwrite, or integration ref update.
        env = _env()
        env.update(GIT_AUTHOR_NAME="Proof orchestrator", GIT_AUTHOR_EMAIL="orchestrator@local.invalid",
                   GIT_COMMITTER_NAME="Proof orchestrator", GIT_COMMITTER_EMAIL="orchestrator@local.invalid")
        proc = subprocess.run(["git", "--no-replace-objects", "-C", str(worktree),
                               "commit-tree", tree, "-p", head],
                              input=("Isolated assembly of " + candidate_sha + "\n").encode(),
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=env, timeout=60)
        _require(proc.returncode == 0, "Could not create isolated assembled object")
        assembled = proc.stdout.decode().strip()
        _commit(repo, assembled)
        _require(_git(repo, "rev-parse", "HEAD").stdout.decode().strip() == head,
                 "Integration HEAD changed during probe; discard assembly")
        if budget:
            _require(_integration_identity(repo) == identity, 'Integration HEAD/index changed during separate-index assembly')
        result.update(status="PASS", assembled_sha=assembled, assembled_tree=tree)
    except (ValidationError, OSError, ValueError, KeyError, TypeError, AttributeError,
            subprocess.SubprocessError, UnicodeError) as exc:
        result["errors"].append(str(exc))
    if budget:
        try:
            if identity is not None and _integration_identity(repo) != identity:
                result['status'] = 'FAIL'
                result['errors'].append('Integration identity changed; assembly is not usable')
            if run is not None:
                try:
                    budget.check(len(_json_bytes(result)) + 8192)
                except (ValidationError, OSError) as exc:
                    result['status'] = 'FAIL'
                    result['errors'].append(str(exc))
                payload = _json_bytes(result)
                path = run / 'assembly-result.json'
                with path.open('xb') as stream:
                    stream.write(payload)
                result.update(evidence_path=str(path), evidence_sha256=_digest(payload))
        finally:
            budget.close()
    return result


def _integration_identity(repo):
    """Read-only physical index/HEAD fingerprint, not git-status cleanliness."""
    index_name = _git(repo, 'rev-parse', '--git-path', 'index').stdout.decode().strip()
    index = Path(index_name)
    if not index.is_absolute():
        index = repo / index
    index = index.absolute()
    _no_symlink(index, _common(repo))
    mode = index.lstat().st_mode
    _require(stat.S_ISREG(mode), 'Integration index is not regular')
    symbolic = _git(repo, 'symbolic-ref', '-q', 'HEAD', check=False)
    return {'head': _git(repo, 'rev-parse', 'HEAD').stdout,
            'symbolic_head': (symbolic.returncode, symbolic.stdout),
            'index': index.read_bytes(), 'index_mode': stat.S_IMODE(mode)}
