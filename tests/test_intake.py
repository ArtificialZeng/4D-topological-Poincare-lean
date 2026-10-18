"""Disposable local Git fixtures only: no model/auth/network or real ref writes."""
import copy
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
import unittest
from unittest import mock

from tools.proof_orchestrator.core import Engine
from tools.proof_orchestrator import intake


class IntakeTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.repo = Path(self.tmp.name).resolve()
        self.git("init", "-q", "-b", "integration")
        self.write("README.md", "temporary intake fixture\n")
        self.git("add", "README.md")
        self.base = self.commit("fixture base")
        self.git("branch", "agent/codex", self.base)
        self.git("checkout", "-q", "-b", "agent/claude")
        self.engine = Engine.__new__(Engine)
        self.engine.root = self.repo
        self.engine.state = {"tasks": {}, "jobs": {}, "events": []}
        self.engine.state.update(workers={"codex": {}, "claude": {}}, milestones=[])
        self.engine.runtime = self.repo / "runtime"
        self.engine.runtime.mkdir()
        self.engine.cfg = {}
        self.engine.changed = False
        self.name = "research/git_claude/fixture/Proof.lean"
        self.body = "theorem fixture : True := True.intro\n"
        self.write(self.name, self.body)
        self.git("add", self.name)
        self.candidate = self.commit("actual fixture proof")

    def git(self, *args):
        env = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull,
                   GIT_CONFIG_SYSTEM=os.devnull, GIT_TERMINAL_PROMPT="0")
        p = subprocess.run(["git", "-c", "core.hooksPath=" + os.devnull,
                            "-c", "commit.gpgsign=false", "-c", "user.name=Intake fixture",
                            "-c", "user.email=intake@local.invalid", *args],
                           cwd=self.repo, env=env, text=True, stdout=subprocess.PIPE,
                           stderr=subprocess.PIPE, timeout=15)
        self.assertEqual(p.returncode, 0, p.stderr)
        return p.stdout.strip()

    def write(self, name, text):
        p = self.repo / name
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)

    def commit(self, message):
        self.git("commit", "-q", "-m", message)
        return self.git("rev-parse", "HEAD")

    def payload(self):
        return {"schema": "proof_submission", "version": 1, "task_id": "CL-002", "owner": "claude",
                "candidate_sha": self.candidate, "base_sha": self.base,
                "contract": {"theorem_statement": "theorem fixture : True",
                             "mathematical_source": "Synthetic unit-test contract, not a mathematical milestone",
                             "dependencies": [], "allowed_paths": ["research/git_claude/fixture/"],
                             "sources": [{"path": self.name,
                                          "sha256": hashlib.sha256(self.body.encode()).hexdigest()}]}}

    def envelope(self, payload=None, raw=None):
        name = "coord/orchestrator/inbox/CL-002.json"
        self.write(name, raw if raw is not None else json.dumps(payload or self.payload(), indent=2))
        self.git("add", name)
        return self.commit("later committed inbox envelope")

    def last_receipt(self):
        return list(self.engine.state["intake_receipts"].values())[-1]

    def placeholder(self, state="BLOCKED"):
        task = {"id": "CL-002", "owner": "claude", "theorem_statement": "old placeholder",
                "mathematical_source": "old reservation", "dependencies": [],
                "allowed_paths": ["research/git_claude/fixture/"], "sources": [],
                "state": state, "spec_approved": True, "history": [{"reason": "kept history"}]}
        self.engine.state["tasks"]["CL-002"] = task
        return task

    def test_normal_intake_binds_actual_committed_blobs_not_dirty_files(self):
        self.envelope()
        self.write(self.name, "uncommitted different contents\n")
        result = intake.ingest(self.engine)
        self.assertEqual(result["submitted"], 1)
        task = self.engine.state["tasks"]["CL-002"]
        self.assertEqual(task["state"], "SUBMITTED")
        self.assertFalse(task["spec_approved"])
        self.assertEqual(task["sources"], [self.name])
        self.assertEqual(task["candidate_sha"], self.candidate)
        self.assertEqual(task["intake"]["source_blobs"][self.name],
                         self.git("rev-parse", self.candidate + ":" + self.name))
        self.assertFalse(any(key in task for key in ("review", "validation", "union_validation", "integration_sha", "acceptance")))

    def test_repeat_and_reformatted_envelope_are_persistent_noops(self):
        p = self.payload()
        self.envelope(p)
        intake.ingest(self.engine)
        task = copy.deepcopy(self.engine.state["tasks"]["CL-002"])
        events = len(self.engine.state["events"])
        self.assertEqual(intake.ingest(self.engine)["duplicates"], 1)
        intake.ingest(self.engine)
        self.assertEqual(len(self.engine.state["events"]), events)
        self.assertTrue(self.last_receipt()["duplicate_seen"])
        self.envelope(raw=json.dumps(p, separators=(",", ":")))
        self.assertEqual(intake.ingest(self.engine)["duplicates"], 1)
        self.assertEqual(self.last_receipt()["status"], "DUPLICATE")
        self.assertEqual(self.engine.state["tasks"]["CL-002"], task)

    def test_bad_hash_is_rejected_once_without_task_or_model_request(self):
        p = self.payload()
        p["contract"]["sources"][0]["sha256"] = "0" * 64
        self.envelope(p)
        self.assertEqual(intake.ingest(self.engine)["rejected"], 1)
        self.assertIn("SHA256", self.last_receipt()["reason"])
        self.assertEqual(self.engine.state["tasks"], {})
        count = len(self.engine.state["events"])
        self.assertEqual(intake.ingest(self.engine)["rejected"], 0)
        self.assertEqual(len(self.engine.state["events"]), count)

    def test_author_cannot_supply_accepted_state_or_certificates(self):
        for field, value in (("state", "MERGED"), ("state", "PEER_REVIEWED"),
                             ("spec_approved", True), ("review", {"status": "PASS"}),
                             ("validation", {"status": "PASS"})):
            with self.subTest(field=field, value=value):
                p = self.payload()
                p[field] = value
                self.envelope(p)
                self.assertEqual(intake.ingest(self.engine)["rejected"], 1)
                self.assertEqual(self.engine.state["tasks"], {})

    def test_blocked_placeholder_can_be_completed_with_history_preserved(self):
        original = copy.deepcopy(self.placeholder())
        self.envelope()
        self.assertEqual(intake.ingest(self.engine)["submitted"], 1)
        task = self.engine.state["tasks"]["CL-002"]
        self.assertEqual(task["intake_previous_placeholder"], original)
        self.assertEqual(task["history"][0], original["history"][0])
        self.assertEqual(task["history"][-1]["from"], "BLOCKED")
        self.assertFalse(task["spec_approved"])

    def test_existing_claimed_submitted_verified_or_merged_is_never_overwritten(self):
        self.envelope()
        for state in ("CLAIMED", "IN_PROGRESS", "SUBMITTED", "PEER_REVIEWED", "VERIFIED", "MERGED"):
            with self.subTest(state=state):
                self.engine.state["intake_receipts"] = {}
                old = copy.deepcopy(self.placeholder(state))
                self.assertEqual(intake.ingest(self.engine)["rejected"], 1)
                self.assertEqual(self.engine.state["tasks"]["CL-002"], old)

    def test_even_blocked_live_or_previously_submitted_task_is_not_a_placeholder(self):
        self.envelope()
        for kind in ("job", "candidate", "validation"):
            with self.subTest(kind=kind):
                self.engine.state["intake_receipts"] = {}
                self.engine.state["jobs"] = {}
                task = self.placeholder()
                if kind == "job":
                    self.engine.state["jobs"]["lease"] = {"task": "CL-002"}
                else:
                    task["candidate_sha" if kind == "candidate" else "validation"] = "prior"
                old = copy.deepcopy(task)
                self.assertEqual(intake.ingest(self.engine)["rejected"], 1)
                self.assertEqual(self.engine.state["tasks"]["CL-002"], old)

    def test_wrong_author_and_unknown_commit_are_rejected(self):
        for change in ({"owner": "codex"}, {"candidate_sha": "0" * 40},
                       {"base_sha": self.candidate}):
            p = self.payload()
            p.update(change)
            self.envelope(p)
            self.assertEqual(intake.ingest(self.engine)["rejected"], 1)
            self.assertFalse(self.engine.state["tasks"])

    def test_dependency_cycles_and_dependency_state_labels_are_not_accepted(self):
        for dependencies in (["CL-002"], [{"id": "old", "state": "MERGED"}]):
            p = self.payload()
            p["contract"]["dependencies"] = dependencies
            self.envelope(p)
            self.assertEqual(intake.ingest(self.engine)["rejected"], 1)
        self.engine.state["tasks"]["OLD"] = {"dependencies": ["CL-002"]}
        p = self.payload()
        p["contract"]["dependencies"] = ["OLD"]
        self.envelope(p)
        self.assertEqual(intake.ingest(self.engine)["rejected"], 1)

    def test_paths_cannot_escape_or_write_other_owner_or_scheduler(self):
        for path in ("../research/", "research/git_codex/", "tools/", "coord/orchestrator/",
                     "coord/milestones/OTHER/", "/tmp/", "research/git_claude/.git/"):
            p = self.payload()
            p["contract"]["allowed_paths"] = [path]
            self.envelope(p)
            self.assertEqual(intake.ingest(self.engine)["rejected"], 1)
        self.assertFalse(self.engine.state["tasks"])

    def test_undeclared_changed_lean_and_out_of_scope_changes_are_rejected(self):
        self.write("research/git_claude/fixture/Other.lean", "theorem other : True := True.intro\n")
        self.git("add", "research/git_claude/fixture/Other.lean")
        self.candidate = self.commit("second undeclared Lean source")
        self.envelope()
        self.assertEqual(intake.ingest(self.engine)["rejected"], 1)
        self.assertIn("every changed Lean", self.last_receipt()["reason"])

    def test_actual_task_milestone_lean_must_also_be_hash_bound(self):
        name = "coord/milestones/CL-002/run/AllOwned.lean"
        body = "import Proof\n"
        self.write(name, body)
        self.git("add", name)
        self.candidate = self.commit("own task evidence source")
        p = self.payload()
        p["contract"]["allowed_paths"].append("coord/milestones/CL-002/")
        p["contract"]["sources"].append({"path": name, "sha256": hashlib.sha256(body.encode()).hexdigest()})
        self.envelope(p)
        self.assertEqual(intake.ingest(self.engine)["submitted"], 1)
        self.assertEqual(self.engine.state["tasks"]["CL-002"]["sources"], [self.name, name])

    def test_other_owner_uses_its_own_fixed_ref(self):
        self.git("checkout", "-q", "agent/codex")
        self.name = "research/git_codex/fixture/Proof.lean"
        self.write(self.name, self.body)
        self.git("add", self.name)
        self.candidate = self.commit("Codex actual proof")
        p = self.payload()
        p["owner"] = "codex"
        p["contract"]["allowed_paths"] = ["research/git_codex/fixture/"]
        self.envelope(p)
        self.assertEqual(intake.ingest(self.engine)["submitted"], 1)
        task = self.engine.state["tasks"]["CL-002"]
        self.assertEqual(task["owner"], "codex")
        self.assertEqual(task["intake"]["ref"], "refs/heads/agent/codex")

    def test_symlink_source_and_duplicate_json_key_are_rejected(self):
        (self.repo / self.name).unlink()
        os.symlink("../../../README.md", self.repo / self.name)
        self.git("add", self.name)
        self.candidate = self.commit("invalid symlink proof source")
        self.envelope()
        self.assertEqual(intake.ingest(self.engine)["rejected"], 1)
        self.assertIn("regular", self.last_receipt()["reason"])
        self.envelope(raw='{"schema":"proof_submission","schema":"task_proposal"}')
        self.assertEqual(intake.ingest(self.engine)["rejected"], 1)
        self.assertIn("duplicate JSON", self.last_receipt()["reason"])

    def test_proposal_without_actual_lean_is_not_a_proof_submission(self):
        p = self.payload()
        p["schema"] = "task_proposal"
        p["contract"]["sources"] = []
        self.envelope(p)
        self.assertEqual(intake.ingest(self.engine)["rejected"], 1)
        self.assertFalse(self.engine.state["tasks"])

    def test_empty_inbox_is_idle_and_does_not_create_work(self):
        result = intake.ingest(self.engine)
        self.assertEqual(result, {"submitted": 0, "rejected": 0, "duplicates": 0, "scanned": 0})
        self.assertFalse(self.engine.state["tasks"])
        self.assertFalse(self.engine.state["events"])

    def forward_provenance(self):
        contract_path = "coord/tasks/CL-002.md"
        handoff_path = "coord/handoffs/CL-002-fixture.md"
        for path in (contract_path, handoff_path):
            self.write(path, "Explicit fixture metadata; not inferred by intake.\n")
            self.git("add", path)
        envelope = self.commit("later author contract and handoff")
        return {"forwarded_by": "codex", "reason": "Explicit one-time fixture migration",
                "envelope_sha": envelope, "contract_path": contract_path, "handoff_path": handoff_path,
                "contract_sha256": hashlib.sha256((self.repo / contract_path).read_bytes()).hexdigest(),
                "handoff_sha256": hashlib.sha256((self.repo / handoff_path).read_bytes()).hexdigest()}

    def test_explicit_forward_keeps_author_and_forwarder_separate(self):
        provenance = self.forward_provenance()
        result = intake.ingest_submission(self.engine, self.payload(), provenance)
        self.assertEqual(result["status"], "SUBMITTED")
        task = self.engine.state["tasks"]["CL-002"]
        self.assertEqual(task["owner"], "claude")
        self.assertEqual(task["intake"]["forwarding"]["forwarded_by"], "codex")
        self.assertEqual(task["intake"]["forwarding"]["envelope_sha"], provenance["envelope_sha"])
        self.assertFalse(task["spec_approved"])
        old = copy.deepcopy(task)
        self.assertEqual(intake.ingest_submission(self.engine, self.payload(), provenance)["status"], "DUPLICATE")
        self.assertEqual(task, old)

    def test_forward_requires_real_later_envelope_and_exact_metadata_hashes(self):
        provenance = self.forward_provenance()
        for change in ({"envelope_sha": self.base}, {"handoff_sha256": "0" * 64},
                       {"contract_path": "coord/tasks/OTHER.md"}):
            p = {**provenance, **change}
            result = intake.ingest_submission(self.engine, self.payload(), p)
            self.assertEqual(result["status"], "REJECTED")
            self.assertFalse(self.engine.state["tasks"])

    def proposal(self, dependencies=None):
        contract_path = "coord/tasks/CL-002.md"
        self.write(contract_path, "# A genuinely unimplemented future fixture theorem\n")
        self.git("add", contract_path)
        base = self.git("rev-parse", "HEAD")
        proposal_sha = self.commit("actual specification, no new Lean implementation")
        return {"schema": "task_proposal", "version": 1, "task_id": "CL-002", "owner": "claude",
                "proposal_sha": proposal_sha, "proposal_base_sha": base,
                "contract_path": contract_path,
                "contract_sha256": hashlib.sha256((self.repo / contract_path).read_bytes()).hexdigest(),
                "contract": {"theorem_statement": "theorem future_fixture : True",
                             "mathematical_source": "Synthetic future contract only, not an existing proof",
                             "dependencies": dependencies or [],
                             "allowed_paths": ["research/git_claude/future_fixture/", contract_path],
                             "desired_sources": ["research/git_claude/future_fixture/Future.lean"]}}

    def spec_review(self, accepted=True):
        task = self.engine.state["tasks"]["CL-002"]
        out = self.repo / "review-result"
        out.mkdir(exist_ok=True)
        answer = {"candidate_sha": task["candidate_sha"], "reviewer": "codex", "verdict": "PASS",
                  "semantic_checked": True, "spec_accepted": accepted, "spec_change_required": False,
                  "reason": "Fixture reviewer accepts only the exact specification"}
        (out / "result.json").write_text(json.dumps({"exit_code": 0, "classification": "success", "answer": answer}))
        self.engine.state["jobs"]["spec-review"] = {"task": "CL-002", "kind": "review", "agent": "codex",
                                                     "candidate_sha": task["candidate_sha"], "out": str(out),
                                                     "deadline": time.time() + 60}
        with mock.patch("tools.proof_orchestrator.validation.run_lean_gate", side_effect=AssertionError("no spec kernel gate")):
            self.engine.complete_jobs()
        return task

    def test_metadata_only_proposal_needs_no_fake_lean_and_stays_unaccepted(self):
        p = self.proposal()
        self.envelope(p)
        self.assertEqual(intake.ingest(self.engine)["submitted"], 1)
        task = self.engine.state["tasks"]["CL-002"]
        self.assertEqual(task["submission_kind"], "task_proposal")
        self.assertTrue(task["proposal_only"])
        self.assertFalse(task["spec_approved"])
        self.assertEqual(task["sources"], [])
        self.assertFalse((self.repo / task["desired_sources"][0]).exists())
        self.assertEqual(task["intake"]["source_blobs"], {})
        self.assertEqual(task["proposal_sources"][0]["sha256"], p["contract_sha256"])
        self.assertFalse(self.engine.state["milestones"])
        self.assertIn("metadata-only", self.engine.prompt(task, "review", "codex"))

    def test_actual_core_spec_acceptance_only_releases_ready_not_proof_acceptance(self):
        p = self.proposal()
        self.envelope(p)
        intake.ingest(self.engine)
        task = self.spec_review()
        self.assertEqual(task["state"], "READY")
        self.assertTrue(task["spec_approved"])
        self.assertTrue(task["proposal_only"])
        self.assertEqual(task["proposal_sha"], p["proposal_sha"])
        self.assertIsNone(task["candidate_sha"])
        self.assertIsNone(task["base_sha"])
        self.assertNotIn("review", task)
        self.assertNotIn("validation", task)
        self.assertFalse(self.engine.state["milestones"])
        with mock.patch("tools.proof_orchestrator.validation.run_lean_gate", side_effect=AssertionError("not a proof")):
            self.engine.validate_and_merge(task)
        self.assertEqual(task["state"], "BLOCKED")
        self.assertFalse(self.engine.state["milestones"])

    def test_spec_pass_with_unaccepted_dependency_is_blocked_not_a_completed_prerequisite(self):
        p = self.proposal(["UNPROVED"])
        # A label alone is not trusted acceptance by the real core.
        self.engine.state["tasks"]["UNPROVED"] = {"state": "MERGED", "dependencies": []}
        self.envelope(p)
        intake.ingest(self.engine)
        task = self.spec_review()
        self.assertEqual(task["state"], "BLOCKED")
        self.assertTrue(task["spec_approved"])
        self.assertTrue(task["auto_unblock"])
        self.assertFalse(self.engine.ready({"spec_approved": True, "dependencies": ["CL-002"]}))
        self.assertFalse(self.engine.state["milestones"])

    def test_accepted_but_blocked_spec_is_not_replaced_as_an_empty_placeholder(self):
        p = self.proposal(["UNPROVED"])
        self.envelope(p)
        intake.ingest(self.engine)
        task = self.spec_review()
        old = copy.deepcopy(task)
        changed = copy.deepcopy(p)
        changed["contract"]["theorem_statement"] = "A different unapproved theorem"
        self.envelope(changed)
        self.assertEqual(intake.ingest(self.engine)["rejected"], 1)
        self.assertEqual(task, old)

    def test_generic_pass_without_explicit_spec_acceptance_does_not_release_proof(self):
        self.envelope(self.proposal())
        intake.ingest(self.engine)
        task = self.spec_review(accepted=False)
        self.assertEqual(task["state"], "BLOCKED")
        self.assertFalse(task["spec_approved"])
        self.assertFalse(self.engine.state["milestones"])

    def test_real_proof_after_spec_approval_gets_a_new_proof_review(self):
        self.envelope(self.proposal())
        intake.ingest(self.engine)
        task = self.spec_review()
        name = task["desired_sources"][0]
        base = self.git("rev-parse", "HEAD")
        self.write(name, "theorem future_fixture : True := True.intro\n")
        self.git("add", name)
        candidate = self.commit("subsequent actual implementation")
        task["state"] = "IN_PROGRESS"  # fixture represents an actual leased proof job
        out = self.repo / "proof-result"
        out.mkdir()
        (out / "result.json").write_text(json.dumps({"exit_code": 0, "classification": "success",
            "answer": {"outcome": "SUBMITTED", "candidate_sha": candidate, "base_sha": base}}))
        self.engine.state["jobs"]["proof-job"] = {"task": "CL-002", "kind": "proof", "agent": "claude",
            "out": str(out), "deadline": time.time() + 60, "start_head": base, "cwd": str(self.repo)}
        self.engine.complete_jobs()
        self.assertEqual(task["state"], "SUBMITTED")
        self.assertEqual(task["submission_kind"], "proof_submission")
        self.assertFalse(task.get("proposal_only"))
        self.assertEqual(task["sources"], [name])
        self.assertEqual(task["candidate_sha"], candidate)
        self.assertNotIn("review", task)
        self.assertFalse(self.engine.state["milestones"])

    def test_metadata_proposal_cannot_forge_lean_blobs_or_move_outside_scope(self):
        p = self.proposal()
        for change in ({"contract_sha256": "0" * 64}, {"candidate_sha": self.candidate},
                       {"state": "VERIFIED"}):
            invalid = copy.deepcopy(p)
            invalid.update(change)
            self.envelope(invalid)
            self.assertEqual(intake.ingest(self.engine)["rejected"], 1)
        invalid = copy.deepcopy(p)
        invalid["contract"]["desired_sources"] = ["research/git_codex/Unowned.lean"]
        self.envelope(invalid)
        self.assertEqual(intake.ingest(self.engine)["rejected"], 1)
        self.assertFalse(self.engine.state["tasks"])


if __name__ == "__main__":
    unittest.main()
