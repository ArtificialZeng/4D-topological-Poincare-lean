"""Preservation-first worker reuse. All Git mutations are in disposable fixtures.

Sealed acceptance fixtures are synthetic software trust-boundary records; they
are NOT kernel verification or mathematical acceptance of the dummy Lean text.
No real worktree, model, task state or integration ref is operated.
"""
import ast
import hashlib
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import fcntl

from tools.proof_orchestrator import core, validation


class WorkerReuseTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="worker-reuse-test-")
        self.addCleanup(self.temp.cleanup)
        self.directory = Path(self.temp.name).resolve()
        self.root = self.directory / "integration"
        self.root.mkdir()
        self.worker = self.directory / "worker"
        self.git(self.root, "init", "-q", "-b", "integration")
        self.git(self.root, "config", "user.name", "Fixture")
        self.git(self.root, "config", "user.email", "fixture@local.invalid")
        self.source = "research/git_codex/OLD/Proof.lean"
        self.base = self.commit(self.root, {"README.md": "base\n", ".gitignore": "ignored.dat\n", self.source: "theorem base : True := True.intro\n"})
        self.git(self.root, "worktree", "add", "-q", "-b", "auto/codex", str(self.worker), self.base)
        self.candidate = self.commit(self.worker, {self.source: "theorem accepted : True := True.intro\n"})
        self.handoff = "coord/handoffs/OLD/submission.json"
        self.envelope = {"task_id": "OLD", "owner": "codex", "candidate_sha": self.candidate,
                         "base_sha": self.base, "outcome": "SUBMITTED"}
        self.worker_head = self.commit(self.worker, {self.handoff: json.dumps(self.envelope)})
        self.integration_before_pick = self.commit(self.root, {"README.md": "integration advance\n"})
        self.git(self.root, "cherry-pick", self.candidate)
        self.integration = self.head(self.root)
        self.assertNotEqual(self.integration, self.candidate)
        self.engine = core.Engine.__new__(core.Engine)
        e = self.engine
        e.root = self.root
        e.common = self.root / ".git"
        e.runtime = e.common / "proof-orchestrator"
        e.runtime.mkdir()
        e.cfg = {"agents": {"codex": {"worktree": str(self.worker), "branch": "auto/codex"}}}
        e.state = {"enabled": True, "jobs": {}, "tasks": {}, "events": [], "milestones": []}
        e.changed = False
        self.old = {"id": "OLD", "owner": "codex", "state": "MERGED", "spec_approved": True,
                    "candidate_sha": self.candidate, "base_sha": self.base,
                    "theorem_statement": "Synthetic software fixture only", "mathematical_source": "fixture",
                    "allowed_paths": ["research/git_codex/OLD/", "coord/handoffs/OLD/"],
                    "sources": [self.source], "dependencies": [], "integration_sha": self.integration,
                    "review": {"status": "PASS", "candidate_sha": self.candidate, "owner": "codex",
                               "reviewer": "claude", "semantic_checked": True}}
        self.old["validation"] = self.kernel("candidate", self.candidate, self.base)
        self.old["union_validation"] = self.kernel("union", self.integration, self.integration_before_pick)
        e.state["tasks"]["OLD"] = self.old
        e._seal_acceptance(self.old)
        self.assertTrue(core._accepted(self.old, e.runtime))
        self.new = {"id": "NEW", "owner": "codex", "allowed_paths": ["research/git_codex/NEW/"], "attempts": {}}

    def git(self, path, *args, check=True):
        return validation._git(path, *args, check=check).stdout.decode().strip()

    def head(self, path):
        return self.git(path, "rev-parse", "HEAD")

    def test_development_continuation_preserves_history_and_unrelated_wip(self):
        self.engine.state['validation_cadence']={'mode':'milestone_based'}
        old=self.worker/'old-evidence.txt';old.write_text('retain me\n')
        before=self.head(self.worker)
        self.assertEqual(self.engine.prepare_worktree('codex',self.new,'proof'),self.worker)
        self.assertEqual(self.head(self.worker),before)
        self.assertEqual(old.read_text(),'retain me\n')

    def test_development_continuation_does_not_take_over_dirty_target(self):
        self.engine.state['validation_cadence']={'mode':'milestone_based'}
        target=self.worker/'research/git_codex/NEW/Proof.lean'
        target.parent.mkdir(parents=True);target.write_text('existing unfinished source\n')
        with self.assertRaisesRegex(RuntimeError,'Uncommitted target-scope'):
            self.engine.prepare_worktree('codex',self.new,'proof')
        self.assertEqual(target.read_text(),'existing unfinished source\n')

    def commit(self, path, files):
        for name, text in files.items():
            p = path / name
            if text is None:
                p.unlink()
            else:
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text(text)
        self.git(path, "add", "--", *files)
        self.git(path, "commit", "-q", "-m", "Disposable fixture")
        return self.head(path)

    def kernel(self, name, candidate, base):
        p = self.engine.runtime / name / "receipt.json"
        p.parent.mkdir()
        payload = {"schema": "proof-orchestrator/lean-gate/v1", "status": "PASS", "candidate_sha": candidate,
                   "base_sha": base, "kernel": {"status": "PASS"},
                   "axioms": {"all_owned": True, "safety_checked": True}}
        p.write_text(json.dumps(payload))
        return dict(payload, receipt_path=str(p), receipt_sha256=hashlib.sha256(p.read_bytes()).hexdigest())

    def prepare(self):
        return self.engine.prepare_worktree("codex", self.new, "proof")

    def unchanged(self, head=None, status=""):
        self.assertEqual(self.head(self.worker), head or self.worker_head)
        self.assertEqual(self.head(self.root), self.integration)
        self.assertEqual(self.git(self.worker, "status", "--porcelain"), status)
        marker = Path(self.git(self.worker, "rev-parse", "--git-path", "MERGE_HEAD"))
        self.assertFalse(marker.exists())

    def test_scoped_cherry_pick_reuse_preserves_both_histories_and_literal_handoff(self):
        (self.worker / "ignored.dat").write_text("unrelated ignored cache remains\n")
        self.assertEqual(self.prepare(), self.worker)
        self.assertEqual((self.worker / "ignored.dat").read_text(), "unrelated ignored cache remains\n")
        after = self.head(self.worker)
        parents = self.git(self.worker, "show", "-s", "--format=%P", "HEAD").split()
        self.assertEqual(parents, [self.worker_head, self.integration])
        for old in [self.worker_head, self.candidate, self.integration]:
            self.assertEqual(validation._git(self.worker, "merge-base", "--is-ancestor", old, after, check=False).returncode, 0)
        self.assertEqual(self.git(self.worker, "diff", "--name-only", self.integration, "HEAD"), self.handoff)
        self.assertEqual(json.loads((self.worker / self.handoff).read_text()), self.envelope)
        self.assertEqual(self.head(self.root), self.integration)
        event = self.engine.state["events"][-1]
        self.assertEqual(event["kind"], "worker_history_reconciled")
        self.assertEqual(event["retained_handoffs"][0]["candidate_sha"], self.candidate)
        self.assertEqual(self.engine.state["milestones"], [])
        self.assertEqual(self.old["state"], "MERGED")

    def test_safe_descendant_keeps_later_empty_history(self):
        self.prepare()
        self.git(self.worker, "commit", "--allow-empty", "-q", "-m", "Retained administrative history")
        before = self.head(self.worker)
        self.prepare()
        self.assertEqual(self.head(self.worker), before)
        self.assertEqual(self.head(self.root), self.integration)

    def test_integration_equal_tree_can_retain_history_without_any_extra_file(self):
        before = self.commit(self.worker, {self.handoff: None})
        self.prepare()
        self.assertEqual(self.git(self.worker, "rev-parse", "HEAD^{tree}"),
                         self.git(self.root, "rev-parse", "HEAD^{tree}"))
        self.assertEqual(validation._git(self.worker, "merge-base", "--is-ancestor", before, "HEAD", check=False).returncode, 0)
        self.assertEqual(self.engine.state["events"][-1]["retained_handoffs"], [])

    def test_descendant_with_unaccepted_math_does_not_skip_preview(self):
        self.prepare()
        before = self.commit(self.worker, {"unaccepted.lean": "theorem unchecked : True := True.intro\n"})
        with self.assertRaisesRegex(RuntimeError, "unaccepted source/code"):
            self.prepare()
        self.unchanged(before)

    def test_ignored_wip_is_not_overwritten_by_integration_merge(self):
        # Only this disposable fixture intentionally tracks a formerly ignored path.
        (self.root / "ignored.dat").write_text("integration tracked content\n")
        self.git(self.root, "add", "-f", "--", "ignored.dat")
        self.git(self.root, "commit", "-q", "-m", "Fixture integration tracks previously ignored path")
        self.integration = self.head(self.root)
        ignored = self.worker / "ignored.dat"
        ignored.write_text("preserved ignored work\n")
        self.assertEqual(self.git(self.worker, "status", "--porcelain"), "")
        with self.assertRaisesRegex(RuntimeError, "overwrite ignored/untracked"):
            self.prepare()
        self.assertEqual(ignored.read_text(), "preserved ignored work\n")
        self.unchanged()

    def physical_snapshot(self):
        index = Path(self.git(self.worker, "rev-parse", "--git-path", "index"))
        return {"head": self.head(self.worker), "root_head": self.head(self.root),
                "index_bytes": index.read_bytes(),
                "files": {str(p.relative_to(self.worker)): (p.lstat().st_mode,
                    os.readlink(p) if p.is_symlink() else p.read_bytes())
                    for p in self.worker.rglob("*") if p.is_symlink() or p.is_file()}}

    def hidden_wip_case(self, flag, deletion, fast_forward):
        case = WorkerReuseTests();case.setUp()
        try:
            if fast_forward:
                path = case.directory / "ff-worker"
                case.git(case.root, "worktree", "add", "-q", "-b", "auto/codex-ff", str(path), case.base)
                case.worker = path
                case.engine.cfg["agents"]["codex"].update(worktree=str(path), branch="auto/codex-ff")
            if deletion:
                case.integration = case.commit(case.root, {"README.md": None})
            case.git(case.worker, "update-index", flag, "--", "README.md")
            (case.worker / "README.md").write_bytes(b"hidden manual work, never discard\n")
            self.assertEqual(case.git(case.worker, "status", "--porcelain"), "")
            before = case.physical_snapshot();merges = [];original = validation._git
            def recording(path, *args, **kwargs):
                if "merge" in args: merges.append(args)
                return original(path, *args, **kwargs)
            with patch.object(validation, "_git", side_effect=recording):
                with self.assertRaisesRegex(RuntimeError, "tracked content/mode"):
                    case.prepare()
            self.assertEqual(merges, [])
            self.assertEqual(case.physical_snapshot(), before)
        finally:
            case.doCleanups()

    def test_hidden_index_flag_edits_are_preserved_before_reuse_merge(self):
        for flag in ["--assume-unchanged", "--skip-worktree"]:
            for deletion in [False, True]:
                with self.subTest(flag=flag, deletion=deletion):
                    self.hidden_wip_case(flag, deletion, False)

    def test_hidden_index_flag_edits_are_preserved_before_fast_forward(self):
        for flag in ["--assume-unchanged", "--skip-worktree"]:
            for deletion in [False, True]:
                with self.subTest(flag=flag, deletion=deletion):
                    self.hidden_wip_case(flag, deletion, True)

    def test_hidden_executable_mode_is_not_discarded(self):
        self.git(self.worker, "config", "core.filemode", "false")
        path = self.worker / "README.md";path.chmod(0o755)
        self.assertEqual(self.git(self.worker, "status", "--porcelain"), "")
        before = self.physical_snapshot()
        with self.assertRaisesRegex(RuntimeError, "tracked content/mode"):
            self.prepare()
        self.assertEqual(self.physical_snapshot(), before)

    def test_fast_forward_uses_same_raw_guard_and_preserves_ignored_collision(self):
        path = self.directory / "ff-worker"
        self.git(self.root, "worktree", "add", "-q", "-b", "auto/codex-ff", str(path), self.base)
        self.worker = path
        self.engine.cfg["agents"]["codex"].update(worktree=str(path), branch="auto/codex-ff")
        (self.root / "ignored.dat").write_text("integration content\n")
        self.git(self.root, "add", "-f", "--", "ignored.dat")
        self.git(self.root, "commit", "-q", "-m", "Fixture ignored-path collision")
        (self.worker / "ignored.dat").write_text("manual ignored work\n")
        before = self.physical_snapshot()
        with self.assertRaisesRegex(RuntimeError, "overwrite ignored/untracked"):
            self.prepare()
        self.assertEqual(self.physical_snapshot(), before)

    def test_clean_fast_forward_still_succeeds_and_preserves_prior_ancestor(self):
        path = self.directory / "ff-worker"
        self.git(self.root, "worktree", "add", "-q", "-b", "auto/codex-ff", str(path), self.base)
        self.worker = path
        self.engine.cfg["agents"]["codex"].update(worktree=str(path), branch="auto/codex-ff")
        self.prepare()
        self.assertEqual(self.head(self.worker), self.integration)
        self.assertEqual(validation._git(self.worker, "merge-base", "--is-ancestor", self.base, "HEAD", check=False).returncode, 0)

    def test_preview_to_merge_head_races_stop_without_discarding_changes(self):
        original = validation._git
        advanced = []
        def racing(path, *args, **kwargs):
            result = original(path, *args, **kwargs)
            if args[:1] == ("merge-tree",) and not advanced:
                advanced.append(self.commit(self.worker, {"raced.txt": "new worker commit\n"}))
            return result
        with patch.object(validation, "_git", side_effect=racing):
            with self.assertRaisesRegex(RuntimeError, "unchanged pinned heads"):
                self.prepare()
        self.unchanged(advanced[0])
        self.assertEqual((self.worker / "raced.txt").read_text(), "new worker commit\n")

    def test_durable_pause_after_preview_stops_even_branch_mutation(self):
        original = validation._git
        def pausing(path, *args, **kwargs):
            result = original(path, *args, **kwargs)
            if args[:1] == ("merge-tree",):
                (self.engine.runtime / "pause-request").write_text("pause")
            return result
        with patch.object(validation, "_git", side_effect=pausing):
            with self.assertRaisesRegex(RuntimeError, "Durable pause"):
                self.prepare()
        self.unchanged()
        self.assertFalse(self.engine.state["enabled"])

    def test_integration_advancing_after_preview_stops_worker_merge(self):
        original = validation._git
        advanced = []
        def racing(path, *args, **kwargs):
            result = original(path, *args, **kwargs)
            if args[:1] == ("merge-tree",) and not advanced:
                advanced.append(self.commit(self.root, {"raced-root.txt": "new integration commit\n"}))
                self.integration = advanced[-1]
            return result
        with patch.object(validation, "_git", side_effect=racing):
            with self.assertRaisesRegex(RuntimeError, "unchanged pinned heads"):
                self.prepare()
        self.unchanged()

    def test_durable_pause_during_physical_path_scan_stops_branch_mutation(self):
        original = validation._tree_entry
        paused = []
        def pausing(path, tree, name):
            result = original(path, tree, name)
            if name == "README.md" and not paused:
                paused.append(True)
                (self.engine.runtime / "pause-request").write_text("pause during write-path scan")
            return result
        with patch.object(validation, "_tree_entry", side_effect=pausing):
            with self.assertRaisesRegex(RuntimeError, "Durable pause"):
                self.prepare()
        self.assertTrue(paused)
        self.unchanged()
        self.assertFalse(self.engine.state["enabled"])

    def test_unaccepted_math_code_and_arbitrary_bookkeeping_are_rejected(self):
        for name in ["Unaccepted.lean", "tool.py", "coord/notes.json"]:
            with self.subTest(name=name):
                before = self.commit(self.worker, {name: "unaccepted content\n"})
                with self.assertRaisesRegex(RuntimeError, "unaccepted source/code"):
                    self.prepare()
                self.unchanged(before)
                self.commit(self.worker, {name: None})

    def test_dirty_new_task_preserves_untracked_and_tracked_edits(self):
        p = self.worker / "unfinished.txt"
        p.write_text("keep me\n")
        (self.worker / self.source).write_text("uncommitted proof\n")
        status = self.git(self.worker, "status", "--porcelain")
        with self.assertRaisesRegex(RuntimeError, "dirty"):
            self.prepare()
        self.unchanged(status=status)
        self.assertEqual(p.read_text(), "keep me\n")
        self.assertEqual((self.worker / self.source).read_text(), "uncommitted proof\n")

    def test_conflicting_merge_never_changes_worker_index_or_head(self):
        before = self.commit(self.worker, {"README.md": "different worker change\n"})
        index = self.git(self.worker, "write-tree")
        with self.assertRaisesRegex(RuntimeError, "preview conflicts"):
            self.prepare()
        self.unchanged(before)
        self.assertEqual(self.git(self.worker, "write-tree"), index)

    def test_other_execution_slots_may_run_but_same_slot_or_cwd_blocks(self):
        self.engine.state["jobs"]["OTHER"] = {"agent": "codex", "worker_slot": "codex-2",
                                               "cwd": str(self.directory / "other-worker")}
        self.prepare()
        before = self.head(self.worker)
        self.engine.state["jobs"]["SAME"] = {"agent": "codex", "worker_slot": "codex"}
        with self.assertRaisesRegex(RuntimeError, "idle clean"):
            self.prepare()
        self.unchanged(before)
        self.engine.state["jobs"].pop("SAME")
        self.engine.state["jobs"]["SAME_CWD"] = {"agent": "claude", "worker_slot": "claude", "cwd": str(self.worker)}
        with self.assertRaisesRegex(RuntimeError, "idle clean"):
            self.prepare()
        self.unchanged(before)

    def test_live_worker_lock_and_unfinished_git_operation_fail_closed(self):
        with (self.engine.runtime / "codex.lock").open("a+") as held:
            fcntl.flock(held, fcntl.LOCK_EX | fcntl.LOCK_NB)
            with self.assertRaisesRegex(RuntimeError, "lock is busy"):
                self.prepare()
        self.unchanged()
        marker = Path(self.git(self.worker, "rev-parse", "--git-path", "CHERRY_PICK_HEAD"))
        marker.write_text(self.candidate + "\n")
        with self.assertRaisesRegex(RuntimeError, "Unfinished"):
            self.prepare()
        self.assertEqual(marker.read_text().strip(), self.candidate)
        marker.unlink()  # Fixture cleanup only; production never deletes the marker.
        self.unchanged()

    def test_accepted_labels_without_sealed_receipt_do_not_authorize_reuse(self):
        self.old.pop("acceptance")
        with self.assertRaisesRegex(RuntimeError, "sealed merged acceptance"):
            self.prepare()
        self.unchanged()

    def test_registry_key_cannot_borrow_another_valid_task_seal(self):
        self.old["id"] = "DIFFERENT"
        self.engine._seal_acceptance(self.old)
        self.assertTrue(core._accepted(self.old, self.engine.runtime))
        before = self.commit(self.worker, {self.handoff: json.dumps(dict(self.envelope, task_id="DIFFERENT"))})
        with self.assertRaisesRegex(RuntimeError, "sealed merged acceptance"):
            self.prepare()
        self.unchanged(before)

    def test_unmerged_or_wrong_owner_acceptance_is_not_retained(self):
        for key, value in [("state", "VERIFIED"), ("owner", "claude")]:
            old = self.old[key]
            self.old[key] = value
            with self.assertRaisesRegex(RuntimeError, "sealed merged acceptance"):
                self.prepare()
            self.old[key] = old
        self.unchanged()

    def test_handoff_binding_fields_cannot_be_forged(self):
        for key in ["task_id", "owner", "candidate_sha", "base_sha", "outcome"]:
            with self.subTest(key=key):
                bad = dict(self.envelope, **{key: "not accepted"})
                before = self.commit(self.worker, {self.handoff: json.dumps(bad)})
                with self.assertRaisesRegex(RuntimeError, "not bound"):
                    self.prepare()
                self.unchanged(before)
        self.commit(self.worker, {self.handoff: json.dumps(self.envelope)})

    def test_existing_candidate_branch_is_not_automatically_rebased_or_merged(self):
        self.new["candidate_sha"] = self.candidate
        with self.assertRaisesRegex(RuntimeError, "existing candidate"):
            self.prepare()
        self.unchanged()

    def test_wrong_automatic_branch_or_repository_fails_before_merge(self):
        self.engine.cfg["agents"]["codex"]["branch"] = "agent/codex"
        with self.assertRaisesRegex(RuntimeError, "dedicated automatic"):
            self.prepare()
        self.engine.cfg["agents"]["codex"]["branch"] = "auto/codex"
        self.engine.common = self.directory / "different-common"
        with self.assertRaisesRegex(RuntimeError, "dedicated automatic"):
            self.prepare()
        self.unchanged()

    def test_prompt_limits_large_state_and_receipt_reads(self):
        message = self.engine.prompt(self.new, "proof", "codex")
        self.assertIn("Do not dump full coord/orchestrator/state.json or kernel receipts", message)
        self.assertIn("id/state/owner/paths/SHA/next_step", message)
        self.assertIn("read any specific bound artifact separately", message)

    def test_python39_syntax(self):
        ast.parse(Path(core.__file__).read_text(), feature_version=(3, 9))
        ast.parse(Path(__file__).read_text(), feature_version=(3, 9))


if __name__ == "__main__":
    unittest.main()
