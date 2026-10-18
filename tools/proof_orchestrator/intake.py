"""Read committed proposals from two fixed local refs; never execute their blobs.

Call ``ingest(engine)`` with the scheduler lock held, then let Engine.save persist
the journal. This module neither calls a model nor commits/changes any Git ref.
Branch ownership is a local repository trust boundary, not a signed identity.
"""
import copy
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess


REFS = {"codex": "refs/heads/agent/codex", "claude": "refs/heads/agent/claude"}
INBOX = "coord/orchestrator/inbox/"
ID = re.compile(r"^[A-Za-z][A-Za-z0-9_-]*$")
SHA = re.compile(r"^[0-9a-f]{40}$")
SHA256 = re.compile(r"^[0-9a-f]{64}$")
MAX_JSON = 128 * 1024
MAX_SOURCE = 4 * 1024 * 1024
MAX_ENTRIES = 512
MAX_SOURCES = 64
TOP_FIELDS = frozenset(("schema", "version", "task_id", "owner", "candidate_sha", "base_sha", "contract"))
CONTRACT_FIELDS = frozenset(("theorem_statement", "mathematical_source", "dependencies", "allowed_paths", "sources"))
PROPOSAL_FIELDS = frozenset(("schema", "version", "task_id", "owner", "proposal_sha", "proposal_base_sha",
                             "contract_path", "contract_sha256", "contract"))
PROPOSAL_CONTRACT_FIELDS = frozenset(("theorem_statement", "mathematical_source", "dependencies", "allowed_paths",
                                      "desired_sources"))
CERTIFICATES = frozenset(("review", "validation", "union_validation", "integration_sha", "acceptance", "migration",
                          "acceptance_receipt", "spec_review", "proposal_sha", "proposal_sources", "source_receipts", "intake"))


class IntakeError(ValueError):
    """A bounded, journalled rejection; it cannot upgrade a task."""


def _require(test, reason):
    if not test:
        raise IntakeError(reason)


def _now():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def _git(repo, *args, check=True):
    env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
    env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull,
               GIT_CONFIG_SYSTEM=os.devnull, GIT_TERMINAL_PROMPT="0",
               GIT_LITERAL_PATHSPECS="1", GIT_OPTIONAL_LOCKS="0")
    command = ["git", "--no-replace-objects", "-c", "core.hooksPath=" + os.devnull,
               "-c", "core.fsmonitor=false", "-c", "core.quotePath=false", "-C", str(repo), *args]
    result = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            env=env, timeout=30)
    if check and result.returncode:
        # Do not retain arbitrary external stderr or credential-bearing environment.
        raise IntakeError("read-only Git operation failed: " + args[0])
    return result


def _path(value):
    _require(isinstance(value, str) and bool(value), "empty/non-string path")
    _require(not any(ord(c) < 32 or ord(c) == 127 for c in value), "control character in path")
    _require(not any(c in value for c in "\\:*?["), "ambiguous/nonliteral path")
    parts = value.split("/")
    _require(all(p not in ("", ".", "..") and p.lower() != ".git" for p in parts),
             "path is not normalized repository-relative POSIX")
    return value


def _owned_path(path, owner, task_id):
    return (path.startswith("research/git_" + owner + "/") or
            path == "coord/milestones/" + task_id or
            path.startswith("coord/milestones/" + task_id + "/") or
            path == "coord/handoffs/" + task_id or
            path.startswith("coord/handoffs/" + task_id + "/") or
            (path.startswith("coord/handoffs/" + task_id + "-") and path.endswith(".md")) or
            path == "coord/tasks/" + task_id + ".md")


def _scopes(values, owner, task_id):
    _require(isinstance(values, list) and 0 < len(values) <= MAX_SOURCES, "invalid allowed_paths list")
    result = []
    for value in values:
        _require(isinstance(value, str), "non-string scope")
        directory = value.endswith("/") or value.endswith("/**")
        path = value[:-3] if value.endswith("/**") else value.rstrip("/")
        _path(path)
        _require(_owned_path(path, owner, task_id), "scope outside author's research/task namespace")
        result.append((path, directory))
    _require(len(result) == len(set(result)), "duplicate scope")
    return result


def _in_scope(path, scopes):
    return any(path == prefix or (directory and path.startswith(prefix + "/"))
               for prefix, directory in scopes)


def _commit(repo, sha):
    _require(isinstance(sha, str) and SHA.fullmatch(sha), "missing exact 40-hex commit SHA")
    actual = _git(repo, "rev-parse", "--verify", sha + "^{commit}").stdout.decode().strip()
    _require(actual == sha, "not an exact immutable commit object")
    return sha


def _entry(repo, commit, path):
    raw = _git(repo, "ls-tree", "-z", commit, "--", path).stdout
    records = raw.split(b"\0")
    _require(len(records) == 2 and records[1] == b"", "missing/nonliteral source tree entry")
    meta, actual_path = records[0].split(b"\t", 1)
    mode, kind, blob = meta.decode("ascii").split()
    _require(actual_path.decode("utf-8") == path and kind == "blob" and mode in ("100644", "100755"),
             "source must be a regular committed file, not a symlink/submodule")
    return blob


def _blob(repo, blob, limit):
    size = int(_git(repo, "cat-file", "-s", blob).stdout)
    _require(0 <= size <= limit, "blob exceeds intake size limit")
    value = _git(repo, "cat-file", "blob", blob).stdout
    _require(len(value) == size, "blob length mismatch")
    return value


def _unique_object(pairs):
    out = {}
    for key, value in pairs:
        _require(key not in out, "duplicate JSON key")
        out[key] = value
    return out


def _parse(raw):
    def invalid_constant(_):
        raise IntakeError("non-finite JSON number")
    value = json.loads(raw.decode("utf-8"), object_pairs_hook=_unique_object,
                       parse_constant=invalid_constant)
    _require(isinstance(value, dict), "proposal must be a JSON object")
    _require(value["schema"] in ("proof_submission", "task_proposal") and
             type(value["version"]) is int and value["version"] == 1, "unsupported proposal schema/version")
    expected = PROPOSAL_FIELDS if value["schema"] == "task_proposal" else TOP_FIELDS
    _require(set(value) == expected, "unknown/missing top-level fields (accepted-state fields are forbidden)")
    return value


def _cycle(tasks, task_id, dependencies):
    def reaches(current, seen):
        if current == task_id:
            return True
        if current in seen:
            return False
        seen.add(current)
        return any(reaches(d, seen) for d in tasks.get(current, {}).get("dependencies", []))
    return any(reaches(d, set()) for d in dependencies)


def _validate(repo, owner, tip, path, value, tasks):
    task_id = value["task_id"]
    _require(isinstance(task_id, str) and ID.fullmatch(task_id), "invalid task_id")
    _require(path == INBOX + task_id + ".json", "inbox filename must equal task_id.json")
    _require(value["owner"] == owner, "owner does not match fixed author branch")
    candidate = _commit(repo, value["candidate_sha"])
    base = _commit(repo, value["base_sha"])
    _require(candidate != base, "candidate must contain an actual change")
    _require(_git(repo, "merge-base", "--is-ancestor", base, candidate, check=False).returncode == 0,
             "base is not an ancestor of candidate")
    _require(_git(repo, "merge-base", "--is-ancestor", candidate, tip, check=False).returncode == 0,
             "candidate is not committed on this author branch")
    contract = value["contract"]
    _require(isinstance(contract, dict) and set(contract) == CONTRACT_FIELDS,
             "unknown/missing contract fields; authors cannot submit acceptance certificates")
    for key in ("theorem_statement", "mathematical_source"):
        _require(isinstance(contract[key], str) and contract[key].strip(), "empty exact contract/source")
    dependencies = contract["dependencies"]
    _require(isinstance(dependencies, list) and len(dependencies) <= MAX_ENTRIES and
             all(isinstance(d, str) and ID.fullmatch(d) for d in dependencies), "invalid dependency IDs")
    _require(len(dependencies) == len(set(dependencies)), "duplicate dependency ID")
    _require(not _cycle(tasks, task_id, dependencies), "cyclic proof dependency")
    scopes = _scopes(contract["allowed_paths"], owner, task_id)
    sources = contract["sources"]
    _require(isinstance(sources, list) and 0 < len(sources) <= MAX_SOURCES, "missing/too many source blobs")
    source_hashes, source_blobs = {}, {}
    for source in sources:
        _require(isinstance(source, dict) and set(source) == {"path", "sha256"}, "invalid source manifest")
        name = _path(source["path"])
        _require(_owned_path(name, owner, task_id) and name.endswith(".lean") and
                 _in_scope(name, scopes), "Lean source outside declared author scope")
        _require(name not in source_hashes, "duplicate source path")
        _require(isinstance(source["sha256"], str) and SHA256.fullmatch(source["sha256"]), "invalid source SHA256")
        blob = _entry(repo, candidate, name)
        actual = hashlib.sha256(_blob(repo, blob, MAX_SOURCE)).hexdigest()
        _require(actual == source["sha256"], "source SHA256 does not match candidate blob")
        source_hashes[name], source_blobs[name] = actual, blob
    changes = _git(repo, "diff", "--name-status", "-z", "--no-renames", "--no-ext-diff", "--no-textconv",
                   base, candidate, "--").stdout.split(b"\0")
    _require(changes[-1] == b"" and len(changes) % 2 == 1, "malformed Git change list")
    _require(0 < (len(changes) - 1) // 2 <= MAX_ENTRIES, "missing/too many candidate changes")
    changed_lean = set()
    for status, raw_name in zip(changes[0:-1:2], changes[1:-1:2]):
        name = _path(raw_name.decode("utf-8"))
        _require(status in (b"A", b"M"), "deletions/renames/type changes are not intake submissions")
        _require(_owned_path(name, owner, task_id) and _in_scope(name, scopes), "candidate changes outside allowed scope")
        _entry(repo, candidate, name)
        if name.endswith(".lean"):
            changed_lean.add(name)
    _require(changed_lean and changed_lean.issubset(source_hashes), "every changed Lean file must be declared for the gate")
    _require(any(p.startswith("research/git_" + owner + "/") for p in changed_lean),
             "proof must change an actual Lean source in the author's research namespace")
    contract_hash = hashlib.sha256(json.dumps(contract, sort_keys=True, ensure_ascii=False,
                                             separators=(",", ":")).encode()).hexdigest()
    task = {"id": task_id, "owner": owner, "state": "SUBMITTED", "spec_approved": False,
            "theorem_statement": contract["theorem_statement"], "mathematical_source": contract["mathematical_source"],
            "dependencies": list(dependencies), "allowed_paths": list(contract["allowed_paths"]),
            "sources": [s["path"] for s in sources], "candidate_sha": candidate, "base_sha": base}
    return task, {"contract_sha256": contract_hash, "source_sha256": source_hashes,
                  "source_blobs": source_blobs, "submission_kind": "proof_submission", "proposal_only": False}


def _validate_proposal(repo, owner, tip, path, value, tasks):
    task_id = value["task_id"]
    _require(isinstance(task_id, str) and ID.fullmatch(task_id), "invalid task_id")
    _require(path == INBOX + task_id + ".json", "inbox filename must equal task_id.json")
    _require(value["owner"] == owner, "owner does not match fixed author branch")
    proposal, base = _commit(repo, value["proposal_sha"]), _commit(repo, value["proposal_base_sha"])
    _require(proposal != base, "proposal must contain an actual committed specification change")
    _require(_git(repo, "merge-base", "--is-ancestor", base, proposal, check=False).returncode == 0 and
             _git(repo, "merge-base", "--is-ancestor", proposal, tip, check=False).returncode == 0,
             "proposal/base must be committed ancestors on the fixed author branch")
    contract = value["contract"]
    _require(isinstance(contract, dict) and set(contract) == PROPOSAL_CONTRACT_FIELDS,
             "task proposal requires an exact contract and desired_sources, not proof receipts")
    for key in ("theorem_statement", "mathematical_source"):
        _require(isinstance(contract[key], str) and contract[key].strip(), "empty exact contract/source")
    dependencies = contract["dependencies"]
    _require(isinstance(dependencies, list) and len(dependencies) <= MAX_ENTRIES and
             all(isinstance(d, str) and ID.fullmatch(d) for d in dependencies), "invalid dependency IDs")
    _require(len(dependencies) == len(set(dependencies)) and not _cycle(tasks, task_id, dependencies),
             "duplicate/cyclic proof dependency")
    scopes = _scopes(contract["allowed_paths"], owner, task_id)
    desired = contract["desired_sources"]
    _require(isinstance(desired, list) and 0 < len(desired) <= MAX_SOURCES, "missing/too many desired source paths")
    for name in desired:
        _path(name)
        _require(name.startswith("research/git_" + owner + "/") and name.endswith(".lean") and
                 _in_scope(name, scopes), "desired source outside author's declared research scope")
    _require(len(desired) == len(set(desired)), "duplicate desired source path")
    name = _path(value["contract_path"])
    _require(_owned_path(name, owner, task_id) and _in_scope(name, scopes) and
             name.endswith((".md", ".json")), "specification blob outside the author's task scope")
    expected = value["contract_sha256"]
    _require(isinstance(expected, str) and SHA256.fullmatch(expected), "invalid contract blob SHA256")
    blob = _entry(repo, proposal, name)
    _require(hashlib.sha256(_blob(repo, blob, MAX_SOURCE)).hexdigest() == expected,
             "contract SHA256 does not match actual proposal blob")
    raw = _git(repo, "diff", "--name-status", "-z", "--no-renames", "--no-ext-diff", "--no-textconv",
               base, proposal, "--").stdout.split(b"\0")
    _require(raw[-1] == b"" and len(raw) % 2 == 1 and
             0 < (len(raw) - 1) // 2 <= MAX_ENTRIES, "invalid/too many proposal changes")
    changed = set()
    for status, raw_name in zip(raw[0:-1:2], raw[1:-1:2]):
        changed_name = _path(raw_name.decode("utf-8"))
        _require(status in (b"A", b"M") and changed_name.endswith((".md", ".json")) and
                 _owned_path(changed_name, owner, task_id) and _in_scope(changed_name, scopes),
                 "spec-only proposal must change only scoped metadata, not pretend to submit Lean code")
        _entry(repo, proposal, changed_name)
        changed.add(changed_name)
    _require(name in changed, "proposal commit must actually change the bound specification")
    contract_hash = hashlib.sha256(json.dumps(contract, sort_keys=True, ensure_ascii=False,
                                             separators=(",", ":")).encode()).hexdigest()
    task = {"id": task_id, "owner": owner, "state": "SUBMITTED", "spec_approved": False,
            "theorem_statement": contract["theorem_statement"], "mathematical_source": contract["mathematical_source"],
            "dependencies": list(dependencies), "allowed_paths": list(contract["allowed_paths"]), "sources": [],
            # These temporary aliases bind the opposite review to metadata, not to a proof.
            "candidate_sha": proposal, "base_sha": base}
    binding = {"contract_sha256": contract_hash, "source_sha256": {}, "source_blobs": {},
               "submission_kind": "task_proposal", "proposal_only": True, "proposal_sha": proposal,
               "proposal_base_sha": base, "desired_sources": list(desired),
               "proposal_sources": [{"path": name, "blob": blob, "sha256": expected}]}
    return task, binding


def _install(engine, task, binding):
    task = copy.deepcopy(task)
    task["submission_kind"] = binding["submission_kind"]
    task["proposal_only"] = binding["proposal_only"]
    if binding["proposal_only"]:
        for field in ("proposal_sha", "proposal_base_sha", "desired_sources", "proposal_sources"):
            task[field] = copy.deepcopy(binding[field])
    tasks = engine.state["tasks"]
    current = tasks.get(task["id"])
    if current is not None:
        _require(current.get("owner") == task["owner"], "existing task belongs to another owner")
        if (current.get("candidate_sha") == task["candidate_sha"] and
                current.get("base_sha") == task["base_sha"] and
                current.get("intake", {}).get("contract_sha256") == binding["contract_sha256"]):
            return "DUPLICATE"
        _require(current.get("state") == "BLOCKED", "existing task is not an unclaimed BLOCKED placeholder")
        _require(not any(j.get("task") == task["id"] for j in engine.state.get("jobs", {}).values()),
                 "existing task has an active claim/job")
        _require(not current.get("candidate_sha") and not any(current.get(k) for k in CERTIFICATES),
                 "BLOCKED task already has a candidate/acceptance history; cannot replace through intake")
        previous = copy.deepcopy(current)
        current.update(task)
        current["intake_previous_placeholder"] = previous
        current.setdefault("history", []).append({"from": "BLOCKED", "to": "SUBMITTED", "at": _now(),
                                                 "reason": "Actual Git candidate completes a placeholder; specification awaits opposite review"})
    else:
        engine.add_task(task)
        current = tasks[task["id"]]
    current["intake"] = binding
    current["submission_kind"] = binding["submission_kind"]
    current["proposal_only"] = binding["proposal_only"]
    if binding["proposal_only"]:
        for key in ("proposal_sha", "proposal_base_sha", "desired_sources", "proposal_sources"):
            current[key] = copy.deepcopy(binding[key])
        current["next_step"] = "Opposite-owner specification review only; no implementation or kernel acceptance yet"
    else:
        current["next_step"] = "Opposite-owner review must explicitly accept the exact contract and proof; kernel gate pending"
    engine.changed = True
    return "SUBMITTED"


def _record(engine, key, record):
    record = {"at": _now(), **record}
    engine.state.setdefault("intake_receipts", {})[key] = record
    engine.event("git_intake", receipt=key, status=record["status"],
                 owner=record.get("owner"), task=record.get("task_id"), reason=record.get("reason"))


def ingest_submission(engine, payload, provenance):
    """Explicit administrative forward, with the same unaccepted-state checks.

    This is not another scan source. A trusted caller supplies an exact payload
    and identifies itself; both contract and handoff blobs must be in a later
    envelope commit on the fixed author branch. The author and forwarder remain
    separate. Markdown is hash-bound evidence, never parsed into a proof claim.
    Caller holds the scheduler lock and saves the resulting journal normally.
    """
    encoded = json.dumps({"payload": payload, "provenance": provenance}, sort_keys=True,
                         ensure_ascii=False, separators=(",", ":")).encode()
    key = hashlib.sha256(b"administrative-forward\0" + encoded).hexdigest()
    receipts = engine.state.setdefault("intake_receipts", {})
    if key in receipts:
        return {"status": "DUPLICATE", "receipt_key": key, "original_status": receipts[key]["status"]}
    record = {"transport": "administrative_forward"}
    try:
        _require(len(encoded) <= MAX_JSON, "forwarded payload exceeds size limit")
        value = _parse(json.dumps(payload, ensure_ascii=False).encode())
        _require(value["schema"] == "proof_submission", "administrative forward is limited to existing actual proofs")
        expected = {"forwarded_by", "reason", "envelope_sha", "contract_path", "contract_sha256",
                    "handoff_path", "handoff_sha256"}
        _require(isinstance(provenance, dict) and set(provenance) == expected, "invalid administrative provenance")
        _require(provenance["forwarded_by"] in REFS and isinstance(provenance["reason"], str) and
                 provenance["reason"].strip(), "explicit forwarder/reason required")
        owner = value["owner"]
        _require(isinstance(owner, str) and owner in REFS, "invalid author owner")
        repo = Path(engine.root).resolve(strict=True)
        _require(_git(repo, "rev-parse", "--show-toplevel").stdout.decode().strip() == str(repo),
                 "engine root must be the actual repository worktree root")
        ref = REFS[owner]
        tip = _git(repo, "rev-parse", "--verify", ref + "^{commit}").stdout.decode().strip()
        task, binding = _validate(repo, owner, tip, INBOX + value["task_id"] + ".json", value,
                                  engine.state["tasks"])
        envelope = _commit(repo, provenance["envelope_sha"])
        _require(_git(repo, "merge-base", "--is-ancestor", task["candidate_sha"], envelope,
                      check=False).returncode == 0 and
                 _git(repo, "merge-base", "--is-ancestor", envelope, tip, check=False).returncode == 0,
                 "envelope must contain the candidate and be on the same author branch")
        evidence = {}
        for stem in ("contract", "handoff"):
            name = _path(provenance[stem + "_path"])
            _require(_owned_path(name, owner, task["id"]) and name.endswith(".md"),
                     "forward evidence outside author's task namespace")
            expected_hash = provenance[stem + "_sha256"]
            _require(isinstance(expected_hash, str) and SHA256.fullmatch(expected_hash), "invalid forward evidence hash")
            blob = _entry(repo, envelope, name)
            actual = hashlib.sha256(_blob(repo, blob, MAX_SOURCE)).hexdigest()
            _require(actual == expected_hash, "forward evidence hash does not match envelope blob")
            evidence[stem] = {"path": name, "blob": blob, "sha256": actual}
        forwarding = {"forwarded_by": provenance["forwarded_by"], "author": owner,
                      "reason": provenance["reason"], "envelope_sha": envelope, "evidence": evidence}
        binding.update(ref=ref, tip=tip, receipt_key=key, transport="administrative_forward",
                       forwarding=forwarding)
        status = _install(engine, task, binding)
        record.update(binding)
        record.update(status=status, owner=owner, task_id=task["id"], ref=ref, tip=tip,
                      candidate_sha=task["candidate_sha"], base_sha=task["base_sha"])
    except (IntakeError, ValueError, KeyError, TypeError, UnicodeError, subprocess.SubprocessError) as error:
        record.update(status="REJECTED", reason=str(error)[:300])
    _record(engine, key, record)
    return {"status": record["status"], "receipt_key": key, "reason": record.get("reason")}


def ingest(engine):
    """Journal immutable same-repo author inboxes; only create SUBMITTED tasks.

    Caller owns the scheduler lock and persistence. Return counts, never a proof
    receipt. A rejection is stable for its ref/path/blob; only a new blob retries.
    ``task_proposal`` instead binds a real metadata commit and desired paths.
    Its separate opposite-owner review may release READY, never proof acceptance.
    """
    repo = Path(engine.root).resolve(strict=True)
    _require(_git(repo, "rev-parse", "--show-toplevel").stdout.decode().strip() == str(repo),
             "engine root must be the actual same-repository worktree root")
    result = {"submitted": 0, "rejected": 0, "duplicates": 0, "scanned": 0}
    receipts = engine.state.setdefault("intake_receipts", {})
    for owner, ref in REFS.items():
        found = _git(repo, "rev-parse", "--verify", ref + "^{commit}", check=False)
        if found.returncode:
            # Absent author refs are an empty inbox, not a request for a model.
            continue
        tip = found.stdout.decode().strip()
        _require(SHA.fullmatch(tip), "fixed author ref did not resolve to an exact commit")
        listing = _git(repo, "ls-tree", "-r", "-z", tip, "--", INBOX).stdout
        entries = [line for line in listing.split(b"\0") if line]
        if len(entries) > MAX_ENTRIES:
            key = hashlib.sha256((ref + tip + ":oversize").encode()).hexdigest()
            if key not in receipts:
                _record(engine, key, {"owner": owner, "ref": ref, "tip": tip,
                                      "status": "REJECTED", "reason": "too many inbox entries"})
                result["rejected"] += 1
            continue
        for line in entries:
            meta, raw_path = line.split(b"\t", 1)
            mode, kind, blob = meta.decode("ascii").split()
            path = raw_path.decode("utf-8", errors="replace")
            key = hashlib.sha256((ref + "\0" + path + "\0" + blob).encode()).hexdigest()
            if key in receipts:
                result["duplicates"] += 1
                if not receipts[key].get("duplicate_seen"):
                    receipts[key]["duplicate_seen"] = True
                    engine.changed = True
                continue
            result["scanned"] += 1
            record = {"owner": owner, "ref": ref, "tip": tip, "path": path, "inbox_blob": blob}
            try:
                _path(path)
                _require(mode in ("100644", "100755") and kind == "blob" and path.endswith(".json"),
                         "inbox entries must be regular JSON blobs")
                raw = _blob(repo, blob, MAX_JSON)
                value = _parse(raw)
                record["task_id"] = value["task_id"]
                validator = _validate_proposal if value["schema"] == "task_proposal" else _validate
                task, binding = validator(repo, owner, tip, path, value, engine.state["tasks"])
                binding.update(ref=ref, tip=tip, path=path, inbox_blob=blob, receipt_key=key)
                status = _install(engine, task, binding)
                record.update(status=status, candidate_sha=task["candidate_sha"], base_sha=task["base_sha"],
                              contract_sha256=binding["contract_sha256"], source_sha256=binding["source_sha256"],
                              source_blobs=binding["source_blobs"], submission_kind=binding["submission_kind"],
                              proposal_only=binding["proposal_only"])
                if binding["proposal_only"]:
                    record["proposal_sources"] = binding["proposal_sources"]
                result["submitted" if status == "SUBMITTED" else "duplicates"] += 1
            except (IntakeError, ValueError, KeyError, TypeError, UnicodeError, subprocess.SubprocessError) as error:
                record.update(status="REJECTED", reason=str(error)[:300])
                result["rejected"] += 1
            _record(engine, key, record)
    return result
