"""Independent deterministic lease and disposable-repository assembly probes.

No model, service, production Git reference or production process is operated.
All Git writes are inside the inherited test fixture's temporary repository.
"""
import copy
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import time
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

W = Path(__file__).resolve().parent
ROOT = W.parents[2]
sys.path.insert(0, str(ROOT))
from tools.proof_orchestrator import core, validation, workers

spec = importlib.util.spec_from_file_location('review_validation_fixture', ROOT / 'tests/test_validation.py')
fixture = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fixture)


class LeaseProbes(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(dir=W)
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)

    def setup_lease(self, suffix='', legacy=False):
        root = self.root / ('case' + suffix)
        out = root / 'jobs/J'
        out.mkdir(parents=True)
        (out / 'stdout.log').write_text('{"outcome":"BLOCKED"}')
        job = {'id': 'J', 'task': 'TASK', 'agent': 'claude', 'kind': 'review',
               'cwd': str(root), 'out': str(out), 'deadline': time.time() + 60,
               'created': 'fixture-created', 'candidate_sha': 'a' * 40,
               'start_head': 'b' * 40, 'recovery_note': 'fixture-only'}
        if not legacy:
            job.update(worker_slot='claude', worker_branch='auto/claude')
        engine = SimpleNamespace(runtime=root, statepath=root / 'state.json',
                                 cfg={'worker_timeout_seconds': 1, 'agents': {
                                     'claude': {'worktree': str(root), 'branch': 'auto/claude',
                                                'model': 'fable'}}})
        (out / 'job.json').write_text(json.dumps(job))
        engine.statepath.write_text(json.dumps({'jobs': {'J': job}}))
        return engine, job, out

    def execute(self, engine):
        with patch.object(workers, 'capability_probe', return_value={'available': True}), \
             patch.object(workers, 'build_command', return_value=['never-executed']), \
             patch.object(workers, 'run_bounded', return_value={
                 'exit_code': 0, 'classification': 'success',
                 'stdout_path': str(engine.runtime / 'jobs/J/stdout.log')}) as run:
            core.run_job(engine, 'J')
            return run.call_count

    def test_new_and_legacy_pid_publication_survives_both_reads(self):
        for index, legacy in enumerate((False, True)):
            with self.subTest(legacy=legacy):
                engine, job, _ = self.setup_lease(str(index), legacy)
                engine.statepath.write_text(json.dumps({'jobs': {'J': {**job, 'pid': 11}}}))
                def publish(*_):
                    state = json.loads(engine.statepath.read_text())
                    state['jobs']['J']['pid'] = 12
                    engine.statepath.write_text(json.dumps(state))
                with patch.object(core.fcntl, 'flock', side_effect=publish):
                    self.assertEqual(self.execute(engine), 1)

    def test_first_read_rejects_every_non_pid_field_including_expired_deadline(self):
        mutations = {'id': 'OTHER', 'task': 'OTHER', 'agent': 'codex', 'kind': 'proof',
                     'worker_slot': 'codex-2', 'worker_branch': 'auto/wrong', 'cwd': '/wrong',
                     'out': '/wrong', 'candidate_sha': 'c' * 40, 'start_head': 'c' * 40,
                     'deadline': time.time() - 1, 'created': 'changed', 'recovery_note': 'changed'}
        for index, (key, value) in enumerate(mutations.items()):
            with self.subTest(field=key):
                engine, job, _ = self.setup_lease(str(index))
                changed = {**job, key: value}
                engine.statepath.write_text(json.dumps({'jobs': {'J': changed}}))
                with patch.object(workers, 'capability_probe') as cap:
                    with self.assertRaises(ValueError):
                        core.run_job(engine, 'J')
                    cap.assert_not_called()

    def test_lock_boundary_rejects_every_non_pid_field(self):
        fields = ['id', 'task', 'agent', 'kind', 'worker_slot', 'worker_branch', 'cwd', 'out',
                  'candidate_sha', 'start_head', 'deadline', 'created', 'recovery_note']
        for index, field in enumerate(fields):
            with self.subTest(field=field):
                engine, job, _ = self.setup_lease(str(index))
                def mutate(*_, key=field):
                    changed = copy.deepcopy(job)
                    changed[key] = 'changed' if key != 'deadline' else time.time() - 1
                    engine.statepath.write_text(json.dumps({'jobs': {'J': changed}}))
                with patch.object(core.fcntl, 'flock', side_effect=mutate), \
                     patch.object(workers, 'capability_probe') as cap:
                    with self.assertRaises(ValueError):
                        core.run_job(engine, 'J')
                    cap.assert_not_called()


class MetadataProbes(unittest.TestCase):
    setUp = fixture.RepositoryTest.setUp
    git = fixture.RepositoryTest.git
    commit = fixture.RepositoryTest.commit

    def select_head(self, sha):
        self.git('read-tree', '--reset', '-u', sha)
        self.git('update-ref', 'refs/heads/integration', sha)

    def state_snapshot(self):
        return (self.git('rev-parse', 'HEAD'), self.git('write-tree'),
                (self.repo / 'proofs/Proof.lean').read_bytes(), self.git('status', '--porcelain'))

    def probe(self, candidate, base=None):
        before = self.state_snapshot()
        result = validation.probe_cherry_pick(self.repo, candidate, base or self.base, self.config)
        self.assertEqual(self.state_snapshot(), before)
        self.assertFalse(result['integration_updated'])
        self.assertTrue(result['requires_union_gate'])
        return result

    def test_matching_metadata_does_not_hide_real_lean_conflict(self):
        path = 'coord/tasks/T.md'
        head = self.commit({path: b'contract\n', 'proofs/Proof.lean': b'HEAD conflict\n'}, self.base)
        candidate = self.commit({path: b'contract\n', 'proofs/Proof.lean': b'candidate conflict\n'}, self.base)
        self.select_head(head)
        result = self.probe(candidate)
        self.assertEqual(result['status'], 'FAIL')
        self.assertEqual([x['path'] for x in result['already_present_identical_contracts']], [path])

    def test_modified_contract_is_not_omitted_even_when_head_matches_candidate(self):
        path = 'coord/tasks/T.md'
        base = self.commit({path: b'old contract\n'}, self.base)
        head = self.commit({path: b'new contract\n'}, base)
        candidate = self.commit({path: b'new contract\n', 'proofs/Proof.lean': b'new proof\n'}, base)
        self.select_head(head)
        result = self.probe(candidate, base)
        self.assertEqual(result['status'], 'FAIL')
        self.assertEqual(result['already_present_identical_contracts'], [])

    def test_executable_contract_is_not_plain_metadata(self):
        path = 'coord/tasks/T.md'
        head = self.commit({path: ('100755', b'contract\n')}, self.base)
        candidate = self.commit({path: ('100755', b'contract\n'), 'proofs/Proof.lean': b'new proof\n'}, self.base)
        self.select_head(head)
        result = self.probe(candidate)
        self.assertEqual(result['status'], 'FAIL')
        self.assertEqual(result['already_present_identical_contracts'], [])

    def test_other_markdown_directory_is_not_metadata_exception(self):
        path = 'coord/taskspoof/T.md'
        head = self.commit({path: b'contract\n'}, self.base)
        candidate = self.commit({path: b'contract\n', 'proofs/Proof.lean': b'new proof\n'}, self.base)
        self.select_head(head)
        result = self.probe(candidate)
        self.assertEqual(result['status'], 'FAIL')
        self.assertEqual(result['already_present_identical_contracts'], [])

    def test_identical_metadata_alone_is_not_unapplied_proof(self):
        path = 'coord/tasks/T.md'
        head = self.commit({path: b'contract\n'}, self.base)
        self.select_head(head)
        result = self.probe(head)
        self.assertEqual(result['status'], 'FAIL')
        self.assertIn('No unapplied candidate content', ' '.join(result['errors']))


class MandatoryUnionGateProbes(unittest.TestCase):
    def test_probe_pass_never_merges_without_successful_bound_union_gate(self):
        for status in ('FAIL', 'PASS_UNBOUND'):
            with self.subTest(union=status), tempfile.TemporaryDirectory(dir=W) as temporary:
                root = Path(temporary)
                e = core.Engine.__new__(core.Engine)
                e.root, e.runtime, e.cfg = root, root / 'runtime', {}
                e.runtime.mkdir()
                e.state = {'milestones': []}
                e.ready, e.save, e.event, e._seal_acceptance = Mock(return_value=True), Mock(), Mock(), Mock()
                task = {'id': 'TASK', 'owner': 'codex', 'state': 'PEER_REVIEWED', 'history': [],
                        'candidate_sha': 'a' * 40, 'base_sha': 'b' * 40,
                        'allowed_paths': ['proofs/'], 'sources': ['proofs/Proof.lean'],
                        'review': {'status': 'PASS'}}
                def git_no_write(_, *args, **kwargs):
                    if args[:2] == ('rev-parse', 'HEAD'):
                        return 'c' * 40
                    if args == ('status', '--porcelain'):
                        return ''
                    raise AssertionError('Unexpected Git command: ' + repr(args))
                union = {'status': 'FAIL' if status == 'FAIL' else 'PASS'}
                with patch.object(core, 'git', side_effect=git_no_write) as git, \
                     patch.object(validation, 'run_lean_gate', side_effect=[{'status': 'PASS'}, union]) as gate, \
                     patch.object(validation, 'validate_candidate', return_value={'status': 'PASS'}), \
                     patch.object(validation, 'probe_cherry_pick', return_value={'status': 'PASS', 'assembled_sha': 'd' * 40}), \
                     patch.object(validation, '_anchored_receipt', side_effect=ValueError('unbound fixture')):
                    e.validate_and_merge(task)
                    self.assertEqual(task['state'], 'BLOCKED')
                    self.assertEqual(gate.call_count, 2)
                    self.assertEqual(gate.call_args.args[1], 'd' * 40)
                    self.assertEqual(gate.call_args.args[2]['base_sha'], 'c' * 40)
                    self.assertFalse(any(call.args[1:2] == ('merge',) for call in git.call_args_list))


if __name__ == '__main__':
    unittest.main(verbosity=2)
