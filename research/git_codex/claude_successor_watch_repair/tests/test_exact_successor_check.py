import copy
import importlib.util
from pathlib import Path
import unittest

spec = importlib.util.spec_from_file_location("selector", Path(__file__).parents[1]/"exact_successor_check.py")
selector = importlib.util.module_from_spec(spec)
spec.loader.exec_module(selector)
PACKET = "a"*40


class ExactCheckTests(unittest.TestCase):
    def setUp(self):
        self.task = dict(id="NEXT", owner="claude", state="READY", spec_approved=True,
                         packet_sha=PACKET, prompt_path="coord/dispatch/next/PROMPT.md",
                         worktree="/existing/claude", allowed_paths=["research/next/"],
                         dependencies=[], source_inputs=["b"*40])
        self.state = dict(enabled=True, tasks={}, jobs={}, external_reservations={"NEXT":self.task})

    def result(self):
        original = copy.deepcopy(self.state)
        result = selector.check(self.state, "NEXT", PACKET)
        self.assertEqual(self.state, original)
        self.assertFalse(result["claimed"])
        self.assertFalse(result["activated"])
        self.assertFalse(result["model_called"])
        return result["status"]

    def test_prequeued_ready_needs_no_new_git_event(self):
        self.assertEqual(self.result(), "READY_RECHECK_EXISTING_CLAIM")

    def test_historical_ready_never_substitutes(self):
        self.state["external_reservations"] = {"HISTORICAL":dict(self.task,id="HISTORICAL")}
        self.assertEqual(self.result(), "MISSING_OR_AMBIGUOUS")

    def test_current_packet_mismatch_stops(self):
        self.task["packet_sha"] = "c"*40
        self.assertEqual(self.result(), "DISPATCH_MISMATCH")

    def test_existing_author_not_reactivated(self):
        for active in ["CLAIMED","IN_PROGRESS"]:
            self.task["state"] = active
            self.assertEqual(self.result(), "ALREADY_ACTIVE")

    def test_overlapping_actual_writer_blocks(self):
        self.state["external_reservations"]["WRITER"] = dict(
            state="IN_PROGRESS", allowed_paths=["research/next/Proof.lean"])
        self.assertEqual(self.result(), "BUSY")

    def test_active_same_worktree_lease_blocks(self):
        self.state["external_reservations"]["LEASE"] = dict(
            status="AWAITING_HANDOFF", pull_claim=True, worktree="/existing/claude", allowed_paths=[])
        self.assertEqual(self.result(), "BUSY")

    def test_live_claude_job_blocks(self):
        self.state["jobs"]["JOB"] = dict(agent="claude",task="OLD")
        self.assertEqual(self.result(), "BUSY")

    def test_short_source_pin_stops(self):
        self.task["source_inputs"] = ["b"*8]
        self.assertEqual(self.result(), "UNPINNED_INPUTS")

    def test_task_dependency_requires_exact_pin(self):
        self.task["dependencies"] = ["DEP"]
        self.assertEqual(self.result(), "UNPINNED_INPUTS")
        self.task["dependency_pins"] = [dict(task_id="DEP",candidate_sha="d"*40)]
        self.assertEqual(self.result(), "READY_RECHECK_EXISTING_CLAIM")

    def test_review_pending_predecessor_not_engineer_lock(self):
        self.state["external_reservations"]["PREV"] = dict(
            state="SUBMITTED",allowed_paths=["research/next/"])
        self.assertEqual(self.result(), "READY_RECHECK_EXISTING_CLAIM")

    def test_ambiguous_state_nodes_stop(self):
        self.state["tasks"]["NEXT"] = copy.deepcopy(self.task)
        self.assertEqual(self.result(), "MISSING_OR_AMBIGUOUS")

    def test_hold_stops_and_related_wildcard_fails_closed(self):
        self.task["development_blocked"] = {"reason":"hold"}
        self.assertEqual(self.result(), "DEPENDENCY_HOLD")
        del self.task["development_blocked"]
        self.state["external_reservations"]["OLD"] = dict(
            state="IN_PROGRESS", allowed_paths=["research/old/*"])
        self.assertEqual(self.result(), "READY_RECHECK_EXISTING_CLAIM")
        self.state["external_reservations"]["OLD"]["allowed_paths"] = ["research/next/Proof*"]
        self.assertEqual(self.result(), "BUSY")


if __name__ == "__main__":
    unittest.main()
