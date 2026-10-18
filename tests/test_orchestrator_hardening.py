"""Registration, durable pause, and child-environment regression tests.

All state/Git fixtures are disposable. No model, service, auth store, or other
engineer's worktree is operated. Environment assertions report key names only.
"""
import copy
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from tools.proof_orchestrator import core, validation


def task(name="T", state="READY"):
    return {"id": name, "owner": "codex", "state": state, "spec_approved": True,
            "dependencies": [], "theorem_statement": "True",
            "mathematical_source": "Synthetic security regression fixture",
            "allowed_paths": ["research/fixture/"], "sources": ["research/fixture/T.lean"],
            "attempts": {}, "history": []}


class HardeningTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="orchestrator-hardening-")
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name).resolve()
        self.e = core.Engine.__new__(core.Engine)
        self.e.root = self.root
        self.e.common = self.root / "git-common"
        self.e.runtime = self.e.common / "proof-orchestrator"
        self.e.runtime.mkdir(parents=True)
        self.e.statepath = self.root / "coord/orchestrator/state.json"
        self.e.changed = False
        self.e.cfg = {"max_attempts": 2, "retry_backoff_seconds": 1, "intake_enabled": False,
                      "max_concurrency": 2, "daily_calls_per_worker": 12,
                      "worker_timeout_seconds": 30,
                      "agents": {"codex": {"worktree": str(self.root / "worker")}}}
        self.e.state = {"tasks": {}, "jobs": {}, "events": [], "milestones": [],
                        "human_reports": [], "workers": {"codex": {"status": "AVAILABLE"}},
                        "daily_calls": {}, "enabled": True}

    def test_advanced_registration_never_claims_acceptance(self):
        for state in ("MERGED", "VERIFIED", "PEER_REVIEWED", "IN_PROGRESS", "CLAIMED"):
            with self.subTest(state=state):
                with self.assertRaises(ValueError):
                    self.e.add_task(task("T" + state, state))
        self.assertEqual(self.e.state["tasks"], {})

    def test_git_common_dir_is_derived_from_repository_not_config(self):
        cfg = self.root / 'config.json'
        cfg.write_text(json.dumps({'root': str(self.root), 'git_common_dir': '/untrusted/override',
                                   'runtime_dir': '/untrusted/runtime'}))
        with patch.object(core, 'git', return_value='git-common'):
            engine = core.Engine(cfg)
        self.assertEqual(engine.cfg['git_common_dir'], str(self.e.common))
        self.assertEqual(engine.cfg['runtime_dir'], str(self.e.runtime))

    def test_nonstring_state_and_owner_are_rejected_without_registration(self):
        for key, value in (('state', []), ('state', {}), ('owner', [])):
            with self.subTest(field=key):
                malformed = task('BADTYPE', 'BLOCKED')
                malformed[key] = value
                with self.assertRaises(ValueError):
                    self.e.add_task(malformed)
        self.assertEqual(self.e.state['tasks'], {})

    def completed(self, value, kind, agent, answer):
        out = self.root / ('completion-' + kind)
        out.mkdir(exist_ok=True)
        (out / 'result.json').write_text(json.dumps({'classification': 'success', 'exit_code': 0,
                                                   'answer': answer}))
        self.e.state['tasks'][value['id']] = value
        self.e.state['jobs']['JOB'] = {'task': value['id'], 'kind': kind, 'agent': agent,
                                     'candidate_sha': value.get('candidate_sha'),
                                     'out': str(out), 'cwd': str(self.root / 'worker'),
                                     'start_head': 'b' * 40}
        self.e.complete_jobs()

    def test_metadata_proposal_peer_accepts_only_specification(self):
        value = task('PROPOSAL', 'SUBMITTED')
        value.update(spec_approved=False, candidate_sha='a' * 40, base_sha='b' * 40,
                     sources=[], desired_sources=['research/fixture/T.lean'],
                     proposal_sources=[{'path': 'coord/task.md', 'sha256': 'c' * 64}],
                     submission_kind='task_proposal', proposal_only=True, source_receipts=['old'])
        self.assertIn('Review only the mathematical task specification', self.e.prompt(value, 'review', 'claude'))
        self.completed(value, 'review', 'claude', {'verdict': 'PASS', 'candidate_sha': 'a' * 40,
                       'reviewer': 'claude', 'semantic_checked': True, 'spec_accepted': True})
        self.assertEqual(value['state'], 'READY')
        self.assertIsNone(value['candidate_sha'])
        self.assertIsNone(value['base_sha'])
        self.assertEqual(value['proposal_sha'], 'a' * 40)
        self.assertNotIn('source_receipts', value)
        self.assertNotIn('review', value)
        self.assertNotIn('validation', value)

    def test_metadata_proposal_cannot_enter_kernel_or_merge_even_if_label_forged(self):
        value = task('PROPOSAL', 'PEER_REVIEWED')
        value.update(submission_kind='task_proposal', proposal_only=True)
        with patch.object(validation, 'run_lean_gate') as gate, \
             patch.object(validation, 'probe_cherry_pick') as merge:
            self.e.validate_and_merge(value)
            gate.assert_not_called()
            merge.assert_not_called()
        self.assertEqual(value['state'], 'BLOCKED')

    def test_real_proof_submission_replaces_metadata_only_status(self):
        value = task('IMPLEMENTED', 'IN_PROGRESS')
        value.update(sources=[], submission_kind='task_proposal', proposal_only=True,
                     proposal_sha='c' * 40, proposal_base_sha='d' * 40)
        def actual_git(_, *args, **kwargs):
            return 'a' * 40 if args[0] == 'rev-parse' else 'research/fixture/T.lean\ncoord/task.md'
        with patch.object(core, 'git', side_effect=actual_git):
            self.completed(value, 'proof', 'codex', {'outcome': 'SUBMITTED', 'candidate_sha': 'a' * 40,
                                                    'base_sha': 'b' * 40})
        self.assertEqual(value['state'], 'SUBMITTED')
        self.assertEqual(value['submission_kind'], 'proof_submission')
        self.assertNotIn('proposal_only', value)
        self.assertEqual(value['sources'], ['research/fixture/T.lean'])
        self.assertEqual(value['proposal_sha'], 'c' * 40)

    def test_metadata_only_worker_output_is_not_a_proof_submission(self):
        value = task('UNIMPLEMENTED', 'IN_PROGRESS')
        value.update(sources=[], submission_kind='task_proposal', proposal_only=True)
        def metadata_git(_, *args, **kwargs):
            return 'a' * 40 if args[0] == 'rev-parse' else 'coord/task.md'
        with patch.object(core, 'git', side_effect=metadata_git):
            self.completed(value, 'proof', 'codex', {'outcome': 'SUBMITTED', 'candidate_sha': 'a' * 40,
                                                    'base_sha': 'b' * 40})
        self.assertEqual(value['state'], 'RETRYABLE_ERROR')
        self.assertNotIn('candidate_sha', value)
        self.assertTrue(value['proposal_only'])

    def proof_with_reader(self, order=None, explicit=False, desired=False):
        proof = 'research/fixture/Proof.lean'
        reader = 'coord/milestones/T/AllOwned.lean'
        value = task('ORDER', 'IN_PROGRESS')
        value['sources'] = [reader, proof] if desired else [proof, reader]
        if desired: value['desired_sources'] = [proof, reader]
        answer = {'outcome': 'SUBMITTED', 'candidate_sha': 'a' * 40, 'base_sha': 'b' * 40}
        if explicit: answer['ordered_sources'] = order
        def source_git(_, *args, **kwargs):
            return 'a' * 40 if args[0] == 'rev-parse' else reader + '\n' + proof
        with patch.object(core, 'git', side_effect=source_git):
            self.completed(value, 'proof', 'codex', answer)
        return value, [proof, reader]

    def test_submission_retains_proof_before_alphabetically_first_allowned_reader(self):
        for desired in (False, True):
            with self.subTest(desired=desired):
                value, expected = self.proof_with_reader(desired=desired)
                self.assertEqual(value['state'], 'SUBMITTED')
                self.assertEqual(value['sources'], expected)

    def test_explicit_topological_source_order_requires_exact_changed_lean_set(self):
        expected = ['research/fixture/Proof.lean', 'coord/milestones/T/AllOwned.lean']
        value, _ = self.proof_with_reader(expected, explicit=True)
        self.assertEqual(value['sources'], expected)
        for bad in (None, 'Proof.lean', [], expected[:1], expected + [expected[0]],
                    expected + ['research/fixture/Foreign.lean'], [expected[0], 1]):
            with self.subTest(order=bad):
                value, _ = self.proof_with_reader(bad, explicit=True)
                self.assertEqual(value['state'], 'RETRYABLE_ERROR')
                self.assertNotIn('candidate_sha', value)

    def test_registration_rejects_injected_gate_fields(self):
        for key in ("review", "validation", "union_validation", "acceptance",
                    "acceptance_receipt", "integration_sha", "migration"):
            with self.subTest(field=key):
                value = task("T" + key.replace("_", ""), "BLOCKED")
                value[key] = {"status": "PASS"}
                with self.assertRaises(ValueError):
                    self.e.add_task(value)

    def test_label_only_dependency_cannot_unlock_ready(self):
        value = task()
        value["dependencies"] = ["A"]
        for state in ("VERIFIED", "MERGED"):
            with self.subTest(state=state):
                self.assertFalse(core.ready(value, {"A": dict(task("A"), state=state)}))

    def test_registration_is_deep_copied_and_approval_is_boolean(self):
        value = task("COPY", "BLOCKED")
        self.e.add_task(value)
        value["dependencies"].append("forged")
        value["allowed_paths"].append("tools/")
        self.assertEqual(self.e.state["tasks"]["COPY"]["dependencies"], [])
        self.assertEqual(self.e.state["tasks"]["COPY"]["allowed_paths"], ["research/fixture/"])
        bad = task("BADBOOL", "BLOCKED")
        bad["spec_approved"] = "false"
        with self.assertRaises(ValueError):
            self.e.add_task(bad)

    def test_ordinary_registration_still_accepts_unaccepted_tasks(self):
        self.e.add_task(task("READY"))
        blocked = task("BLOCKED", "BLOCKED")
        blocked["spec_approved"] = False
        self.e.add_task(blocked)
        submitted = task("SUBMITTED", "SUBMITTED")
        submitted.update(candidate_sha="a" * 40, base_sha="b" * 40)
        with patch.object(core, "git", side_effect=lambda _, *args, **kw: args[-1]):
            self.e.add_task(submitted)
        self.assertEqual(set(self.e.state["tasks"]), {"READY", "BLOCKED", "SUBMITTED"})

    def test_fake_migration_pointer_is_not_registration_authority(self):
        value = task("MIGRATED", "VERIFIED")
        value["migration"] = {"status": "ROOT_ACCEPTED", "sha256": "a" * 64}
        with self.assertRaises(ValueError):
            self.e.add_task(value)
        self.assertEqual(self.e.state["tasks"], {})

    def test_dependency_recovery_reuses_exact_opposite_peer_review_and_runs_fresh_gate(self):
        value = task('WAIT', 'PEER_REVIEWED')
        value.update(candidate_sha='a' * 40, base_sha='b' * 40, dependencies=['UPSTREAM'],
                     review={'status': 'PASS', 'candidate_sha': 'a' * 40, 'owner': 'codex',
                             'reviewer': 'claude', 'semantic_checked': True})
        original_review = copy.deepcopy(value['review'])
        self.e.state['tasks']['WAIT'] = value
        with patch.object(self.e, 'ready', return_value=False), \
             patch.object(validation, 'run_lean_gate') as gate:
            self.e.validate_and_merge(value)
            gate.assert_not_called()
        self.assertEqual(value['state'], 'BLOCKED')
        self.assertTrue(value['auto_unblock'])
        seen = []
        def fresh_gate(*args):
            seen.append((value['state'], args[1]))
            return {'status': 'FAIL', 'errors': ['Synthetic stop after entering the real fresh-gate path']}
        with patch.object(self.e, 'preflight'), patch.object(self.e, 'complete_jobs'), \
             patch.object(self.e, 'save'), patch.object(self.e, 'ready', return_value=True), \
             patch.object(validation, 'run_lean_gate', side_effect=fresh_gate) as gate, \
             patch.object(validation, 'validate_candidate', return_value={'status': 'FAIL'}), \
             patch.object(self.e, 'launch') as launch:
            self.e.tick()
            gate.assert_called_once()
            launch.assert_not_called()
        self.assertEqual(seen, [('PEER_REVIEWED', 'a' * 40)])
        self.assertEqual(value['review'], original_review)
        self.assertNotIn('auto_unblock', value)
        self.assertEqual(value['state'], 'RETRYABLE_ERROR')  # Synthetic gate failure is never acceptance.

    def test_dependency_recovery_cannot_reuse_review_after_candidate_changes(self):
        value = task('CHANGED', 'BLOCKED')
        value.update(candidate_sha='b' * 40, base_sha='c' * 40, dependencies=['UPSTREAM'],
                     auto_unblock=True,
                     review={'status': 'PASS', 'candidate_sha': 'a' * 40, 'owner': 'codex',
                             'reviewer': 'claude', 'semantic_checked': True})
        self.e.state['tasks']['CHANGED'] = value
        with patch.object(self.e, 'preflight'), patch.object(self.e, 'complete_jobs'), \
             patch.object(self.e, 'save'), patch.object(self.e, 'ready', return_value=True), \
             patch.object(self.e, 'worker_available', return_value=True), \
             patch.object(validation, 'run_lean_gate') as gate, \
             patch.object(self.e, 'launch', return_value=False) as launch:
            self.e.tick()
            gate.assert_not_called()
            launch.assert_called_once_with(value, 'review', 'claude')
        self.assertEqual(value['state'], 'SUBMITTED')
        self.assertEqual(value['candidate_sha'], 'b' * 40)
        self.assertNotIn('auto_unblock', value)

    def test_lean_child_environment_has_no_api_provider_or_git_overrides(self):
        keys = ("OPENAI_API_KEY", "ANTHROPIC_API_KEY", "ANTHROPIC_AUTH_TOKEN",
                "CLAUDE_CODE_OAUTH_TOKEN", "OPENAI_BASE_URL", "ANTHROPIC_BASE_URL",
                "GOOGLE_APPLICATION_CREDENTIALS", "AWS_ACCESS_KEY_ID", "AWS_SECRET_ACCESS_KEY",
                "AZURE_OPENAI_API_KEY", "RUN_CMD_PRIVATE_TOKEN", "GIT_DIR", "PYTHONSTARTUP")
        dummy = {name: "synthetic-fixture-only" for name in keys}
        with patch.dict(os.environ, dummy):
            clean = validation._env()
            for key in keys:
                self.assertFalse(key in clean, "Sensitive child key inherited: " + key)
                self.assertTrue(os.environ.get(key) == dummy[key], "Parent environment was mutated: " + key)
            code = "import os,json;print(json.dumps({k:(k in os.environ)for k in " + repr(list(keys)) + "}))"
            proc = subprocess.run([sys.executable, "-c", code], env=clean,
                                  text=True, capture_output=True, check=True)
        self.assertTrue(all(flag is False for flag in json.loads(proc.stdout).values()),
                        "Child inherited one or more sensitive fixture keys")

    def test_pause_before_launch_prevents_new_lease(self):
        (self.e.runtime / "pause-request").write_text("durable pause\n")
        self.e.config_path = self.root / "config.json"
        t = task()
        self.e.state["tasks"]["T"] = t
        with patch.object(self.e, "prepare_worktree", return_value=self.root / "worker"), \
             patch.object(self.e, "save"), patch.object(core, "git", return_value="a" * 40), \
             patch.object(core.subprocess, "Popen") as spawn:
            spawn.return_value.pid = 123
            self.assertFalse(self.e.launch(t, "proof", "codex"))
            spawn.assert_not_called()
        self.assertEqual(self.e.state["jobs"], {})
        self.assertEqual(t["state"], "READY")

    def test_shared_prepare_entry_blocks_desktop_claim(self):
        (self.e.runtime / "pause-request").write_text("durable pause\n")
        with patch.object(core, "git", return_value="") as git:
            with self.assertRaisesRegex(RuntimeError, "pause"):
                self.e.prepare_worktree("codex", task(), "review")
            git.assert_not_called()

    def test_pause_arriving_during_kernel_gate_blocks_same_tick_dispatch(self):
        accepted = task("GATE", "PEER_REVIEWED")
        pending = task("NEXT")
        self.e.state["tasks"] = {"GATE": accepted, "NEXT": pending}
        self.e.config_path = self.root / "config.json"
        def during_gate(t):
            (self.e.runtime / "pause-request").write_text("pause while lock held\n")
            t["state"] = "BLOCKED"
        with patch.object(self.e, "preflight"), patch.object(self.e, "save"), \
             patch.object(self.e, "complete_jobs"), \
             patch.object(self.e, "validate_and_merge", side_effect=during_gate), \
             patch.object(self.e, "prepare_worktree", return_value=self.root / "worker"), \
             patch.object(core, "git", return_value="a" * 40), \
             patch.object(core.subprocess, "Popen") as spawn:
            spawn.return_value.pid = 123
            self.e.tick()
            spawn.assert_not_called()
        self.assertFalse(self.e.state["enabled"])
        self.assertEqual(self.e.state["jobs"], {})

    def test_existing_lease_can_drain_after_pause(self):
        self.e.state["jobs"]["EXISTING"] = {"task": "T", "agent": "codex", "kind": "proof"}
        (self.e.runtime / "pause-request").write_text("drain existing\n")
        with patch.object(self.e, "preflight"), patch.object(self.e, "save"), \
             patch.object(self.e, "complete_jobs") as complete:
            self.e.tick()
            complete.assert_called_once()
        self.assertIn("EXISTING", self.e.state["jobs"])

    def test_pause_arriving_during_worktree_preparation_blocks_lease(self):
        self.e.config_path = self.root / "config.json"
        t = task()
        self.e.state['tasks']['T'] = t
        def prepare(*_):
            (self.e.runtime / 'pause-request').write_text('pause while preparing\n')
            return self.root / 'worker'
        with patch.object(self.e, 'prepare_worktree', side_effect=prepare), \
             patch.object(core.subprocess, 'Popen') as spawn:
            self.assertFalse(self.e.launch(t, 'proof', 'codex'))
            spawn.assert_not_called()
        self.assertEqual(self.e.state['jobs'], {})


class ReceiptAndBudgetTests(unittest.TestCase):
    def setUp(self):
        # Reuse the disposable Git/fake-tool fixture, not its test methods.
        import test_validation as fixture
        self.fixture_module = fixture
        self.fixture = fixture.RepositoryTest('test_valid_gate_and_independent_review')
        self.fixture.setUp()
        self.addCleanup(self.fixture.doCleanups)

    def engine(self):
        e = core.Engine.__new__(core.Engine)
        e.root = self.fixture.repo
        e.runtime = e.root / '.git/proof-orchestrator'
        e.runtime.mkdir(parents=True, exist_ok=True)
        e.common = e.root / '.git'
        e.cfg = self.fixture.config
        e.state = {'tasks': {}, 'jobs': {}, 'events': [], 'enabled': True}
        e.changed = False
        return e

    def migration(self, state='VERIFIED'):
        f = self.fixture
        receipt = f.gate()
        e = self.engine()
        t = dict(f.task(), state=state, spec_approved=True, dependencies=[],
                 theorem_statement='True', mathematical_source='Synthetic gate fixture')
        manifest = {'schema': 'proof-orchestrator/migration/v1', 'task_id': t['id'],
                    'owner': t['owner'], 'candidate_sha': t['candidate_sha'],
                    'base_sha': t['base_sha'], 'target_state': state,
                    'contract_sha256': core.contract_digest(t),
                    'review': f.review, 'validation': receipt}
        path = e.runtime / 'migrations/import.json'
        path.parent.mkdir(exist_ok=True)
        path.write_text(json.dumps(manifest))
        return e, t, manifest, path

    def test_explicit_migration_checks_real_receipts_and_unlocks_dependency(self):
        e, t, _, path = self.migration()
        e.migrate_accepted_task(t, path, core.digest(path))
        child = dict(task('CHILD'), dependencies=[t['id']])
        self.assertTrue(e.ready(child))
        self.assertFalse(core.ready(child, e.state['tasks']))  # No trusted store.
        e.state['tasks'][t['id']]['theorem_statement'] = 'False'
        self.assertFalse(e.ready(child))

    def test_migration_wrong_hash_missing_gate_and_unbound_merged_are_rejected(self):
        e, t, manifest, path = self.migration()
        with self.assertRaises(ValueError):
            e.migrate_accepted_task(t, path, '0' * 64)
        manifest['validation'] = {'status': 'PASS'}
        path.write_text(json.dumps(manifest))
        with self.assertRaises(ValueError):
            e.migrate_accepted_task(t, path, core.digest(path))
        self.assertEqual(e.state['tasks'], {})
        e, t, _, path = self.migration('MERGED')
        with self.assertRaises((ValueError, KeyError)):
            e.migrate_accepted_task(t, path, core.digest(path))
        self.assertEqual(e.state['tasks'], {})

    def test_acceptance_or_underlying_receipt_tamper_blocks_dependencies(self):
        e, t, _, path = self.migration()
        e.migrate_accepted_task(t, path, core.digest(path))
        child = dict(task('CHILD'), dependencies=[t['id']])
        accepted = e.state['tasks'][t['id']]
        anchor = Path(accepted['acceptance']['path'])
        original = anchor.read_bytes()
        anchor.write_text('{}')
        self.assertFalse(e.ready(child))
        anchor.write_bytes(original)
        receipt = Path(accepted['validation']['receipt_path'])
        receipt.write_text('{}')
        self.assertFalse(e.ready(child))

    def test_loaded_verified_label_cannot_auto_migrate_on_tick(self):
        e = self.engine()
        t = dict(task('OLD', 'VERIFIED'), candidate_sha='a' * 40,
                 base_sha='b' * 40, validation={'status': 'PASS'})
        e.state['tasks']['OLD'] = t
        with patch.object(core, 'git') as git:
            e.validate_and_merge(t)
            git.assert_not_called()
        self.assertEqual(t['state'], 'BLOCKED')
        self.assertIn('migration', t['next_step'])

    def budget_gate(self, expire=False):
        f, module = self.fixture, self.fixture_module.v
        sha = f.commit({'proofs/Other.lean': b'theorem other : True := True.intro\n'}, f.candidate)
        t = f.task(sha=sha, sources=['proofs/Proof.lean', 'proofs/Other.lean'])
        config = dict(f.config, validation_timeout_seconds=100)
        clock, observed = {'now': 0.0}, []
        real_run = subprocess.run
        def run(command, *args, **kwargs):
            result = real_run(command, *args, **kwargs)
            if str(command[0]) == str(f.tool):
                observed.append((list(command), kwargs.get('timeout')))
                if '--version' in command:
                    clock['now'] += 10
                elif '--stdin' in command:
                    clock['now'] += 15
                else:
                    clock['now'] += 120 if expire else (20 if len(observed) == 2 else 30)
            return result
        with patch.object(module.time, 'monotonic', side_effect=lambda: clock['now']), \
             patch.object(module.subprocess, 'run', side_effect=run):
            result = module.run_lean_gate(f.repo, sha, t, config)
        return result, observed

    def test_all_compilations_and_audit_share_one_monotonic_budget(self):
        result, observed = self.budget_gate()
        self.assertEqual(result['status'], 'PASS', result.get('errors'))
        self.assertEqual([timeout for _, timeout in observed], [100, 90, 70, 40])
        self.assertEqual(result['gate_elapsed_seconds'], 75)

    def test_budget_exhaustion_stops_second_source_and_retains_failure_evidence(self):
        result, observed = self.budget_gate(expire=True)
        self.assertEqual(result['status'], 'FAIL')
        self.assertEqual(len(observed), 2)  # Version and first source, no next compile/audit.
        self.assertTrue(any('timeout' in x for x in result['errors']))
        self.assertTrue(result['worktree_retained'])
        self.assertTrue(Path(result['receipt_path']).is_file())

    def test_budget_exhaustion_during_worktree_setup_also_retains_receipt(self):
        f, module = self.fixture, self.fixture_module.v
        clock = {'now': 0.0}
        original_git = module._git
        def timed_git(repo, *args, **kwargs):
            result = original_git(repo, *args, **kwargs)
            if args[:2] == ('worktree', 'add'):
                clock['now'] = 101.0
            return result
        with patch.object(module.time, 'monotonic', side_effect=lambda: clock['now']), \
             patch.object(module, '_git', side_effect=timed_git):
            result = module.run_lean_gate(f.repo, f.candidate, f.task(),
                                          dict(f.config, validation_timeout_seconds=100))
        self.assertEqual(result['status'], 'FAIL')
        self.assertTrue(any('timeout' in x for x in result['errors']))
        self.assertTrue(Path(result['worktree']).is_dir())
        self.assertTrue(Path(result['receipt_path']).is_file())

    def test_nonfinite_or_nonpositive_gate_budgets_fail_closed(self):
        f, module = self.fixture, self.fixture_module.v
        for timeout in (float('inf'), float('nan'), 0, -1, True):
            with self.subTest(timeout=str(timeout)):
                result = module.run_lean_gate(f.repo, f.candidate, f.task(),
                                              dict(f.config, validation_timeout_seconds=timeout))
                self.assertEqual(result['status'], 'FAIL')
                self.assertIn('Invalid validation timeout', result['errors'])

    def test_actual_lean_run_cmd_does_not_receive_fixture_api_key(self):
        f = self.fixture
        local_path = Path(__file__).resolve().parents[1] / 'coord/LOCAL_ENVIRONMENT.json'
        if not local_path.exists(): self.skipTest('Pinned Lean environment absent')
        local = json.loads(local_path.read_text())
        if not Path(local.get('lean', '')).is_file(): self.skipTest('Pinned Lean absent')
        (f.repo / 'coord/LOCAL_ENVIRONMENT.json').write_text(json.dumps(local))
        source = (b'import Lean\nopen Lean Elab Command in\nrun_cmd do\n'
                  b' let inherited <- liftIO <| IO.getEnv "OPENAI_API_KEY"\n'
                  b' if inherited.isSome then throwError "Credential environment inherited"\n'
                  b'theorem credential_free_smoke : True := True.intro\n')
        # Use the real Lean syntax for the monadic bind without an encoding trick.
        source = source.replace(b'<-', '\u2190'.encode())
        sha = f.commit({'proofs/Proof.lean': source}, f.base)
        with patch.dict(os.environ, {'OPENAI_API_KEY': 'synthetic-fixture-only'}):
            result = self.fixture_module.v.run_lean_gate(f.repo, sha, f.task(sha=sha), f.config)
            self.assertTrue(os.environ.get('OPENAI_API_KEY') == 'synthetic-fixture-only')
        self.assertEqual(result['status'], 'PASS', result.get('errors'))
        self.assertNotIn('fixture', result['tool_version'])


if __name__ == "__main__":
    unittest.main()
