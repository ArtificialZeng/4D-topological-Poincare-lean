"""Advisory state-only check, never a claim, watcher, worker or scheduler.

The coordinator must designate the exact task ID and packet SHA. There is no
search through READY history, Git access, Engine construction or state write.
Even READY_RECHECK_EXISTING_CLAIM requires the existing atomic claim protocol.
"""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re

SHA = re.compile(r"[0-9a-f]{40}\Z")
BUSY = {"CLAIMED", "IN_PROGRESS"}


def check(state, task_id, packet_sha):
    def answer(status, reason, **extra):
        return dict(status=status, reason=reason, task_id=task_id,
                    model_called=False, claimed=False, activated=False, **extra)

    if not task_id or not isinstance(packet_sha, str) or not SHA.fullmatch(packet_sha):
        return answer("EXACT_DESIGNATION_REQUIRED", "Need an exact coordinator-designated ID and full packet SHA")
    collections = (state.get("tasks", {}), state.get("external_reservations", {}))
    found = [node for nodes in collections for key, node in nodes.items()
             if not node.get("pull_claim") and (key == task_id or node.get("id") == task_id)]
    if len(found) != 1:
        return answer("MISSING_OR_AMBIGUOUS", "No unique canonical shared-state task; never choose historical READY")
    task = found[0]
    if task.get("id") != task_id or task.get("owner") != "claude" or task.get("packet_sha") != packet_sha:
        return answer("DISPATCH_MISMATCH", "Shared task ID, owner or current packet does not match the designation")
    if task.get("state") in BUSY:
        return answer("ALREADY_ACTIVE", "Continue the existing author; do not start a watcher or duplicate writer")
    if task.get("state") != "READY" or task.get("spec_approved") is not True:
        return answer("NOT_READY", "Current exact task is not approved READY")
    paths = task.get("allowed_paths")
    prompt = task.get("prompt_path")
    def relative(value):
        return (isinstance(value, str) and bool(value) and not PurePosixPath(value).is_absolute()
                and not any(p in {"..", ".git"} for p in PurePosixPath(value).parts))
    if (not isinstance(paths, list) or not paths or not all(relative(p) for p in paths)
            or not relative(prompt) or not prompt.startswith("coord/dispatch/")):
        return answer("INCOMPLETE_CONTRACT", "Need actual scoped paths and the canonical dispatch prompt")
    deps = task.get("dependencies")
    sources = task.get("source_inputs")
    if (not isinstance(deps, list) or not all(isinstance(d, str) and d for d in deps)
            or len(set(deps)) != len(deps)):
        return answer("UNPINNED_INPUTS", "Need explicit dependencies metadata")
    if (not isinstance(sources, list) or not sources
            or not all(isinstance(s, str) and SHA.fullmatch(s) for s in sources)):
        return answer("UNPINNED_INPUTS", "Need full frozen source-input SHAs; labels are not build evidence")
    pins = task.get("development_dependency_pins", task.get("dependency_pins", []))
    if deps and (not isinstance(pins, list) or any(not isinstance(p, dict) for p in pins)
                 or {p.get("task_id") for p in pins} != set(deps)
                 or any(not isinstance(p.get("candidate_sha"), str)
                        or not SHA.fullmatch(p["candidate_sha"]) for p in pins)):
        return answer("UNPINNED_INPUTS", "Task dependency IDs need their exact pinned candidates")
    # This conservative advisory comparison does not replace Engine.overlaps.
    # Wildcard scopes conservatively occupy their enclosing static directory.
    def overlap(other):
        other = other.get("allowed_paths", [])
        if not isinstance(other, list) or any(not isinstance(p, str) for p in other):
            return True
        def root(path):
            prefix = re.split(r"[*?\[]", path, maxsplit=1)[0]
            if prefix != path:
                return prefix.rstrip("/") if prefix.endswith("/") else prefix.rsplit("/", 1)[0] if "/" in prefix else ""
            return path.rstrip("/")
        return any(not x or not y or x == y or x.startswith(y + "/") or y.startswith(x + "/")
                   for x in map(root, paths) for y in map(root, other))
    for nodes in collections:
        for key, node in nodes.items():
            if node is task:
                continue
            active = node.get("state") in BUSY or node.get("status") == "AWAITING_HANDOFF"
            if active and (task_id in node.get("task_ids", []) or overlap(node)
                           or (task.get("obligation_key") is not None
                               and task["obligation_key"] == node.get("obligation_key"))
                           or (node.get("status") == "AWAITING_HANDOFF"
                               and node.get("worktree") == task.get("worktree"))):
                return answer("BUSY", "Existing task/scope/lease must be preserved", blocker=key)
    for key, job in state.get("jobs", {}).items():
        if (job.get("agent") == "claude" or job.get("task") == task_id
                or job.get("cwd") == task.get("worktree")):
            return answer("BUSY", "Existing scheduler writer must be preserved", blocker=key)
        node = state.get("tasks", {}).get(job.get("task"))
        if node is None or overlap(node):
            return answer("BUSY", "Existing job scope is overlapping or unresolved", blocker=key)
    if task.get("development_blocked"):
        return answer("DEPENDENCY_HOLD", "Shared task is explicitly development-blocked")
    return answer("READY_RECHECK_EXISTING_CLAIM", "Prequeued exact READY exists: do not wait for a new Git event",
                  packet_sha=packet_sha, prompt_path=prompt, source_inputs=sources,
                  dependency_pins=pins, dependency_build_validity_checked=False,
                  scheduler_enabled=state.get("enabled"),
                  next_action="Re-read and validate exact task under existing Engine lock; no activation by this helper")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--state", type=Path, required=True)
    parser.add_argument("--task", required=True)
    parser.add_argument("--packet", required=True)
    args = parser.parse_args()
    before = args.state.read_bytes()
    result = check(json.loads(before), args.task, args.packet)
    after = args.state.read_bytes()
    result["state_sha256"] = hashlib.sha256(before).hexdigest()
    result["state_changed_during_check"] = before != after
    if before != after:
        result.update(status="STATE_CHANGED_RETRY", reason="Read a fresh shared snapshot; no cached READY authority")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
