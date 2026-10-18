"""Development protocol simulations: no LLM, Lean run or real Git mutation."""
import copy
import hashlib
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from proof_orchestrator.core import Engine, atomic, ready
from proof_orchestrator import fast_lane as lane


class FastLaneTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.e = Engine.__new__(Engine)
        self.e.root = self.root
        self.e.runtime = self.root / 'runtime'
        self.e.runtime.mkdir()
        self.e.statepath = self.root / 'state.json'
        self.e.changed = False
        self.e.cfg = {'agents': {'codex': {'worktree': str(self.root / 'codex'), 'branch': 'agent/codex'}},
                      'pull_workers': {'deepseek-4': {'owner': 'deepseek', 'worktree': str(self.root / 'ds4'), 'branch': 'agent/ds4'},
                                       'deepseek-5': {'owner': 'deepseek', 'worktree': str(self.root / 'ds5'), 'branch': 'agent/ds5'}},
                      'max_concurrency': 4, 'daily_calls_per_worker': 20}
        self.e.state = {'tasks': {}, 'external_reservations': {}, 'jobs': {}, 'events': [],
                        'workers': {'codex': {'status': 'AVAILABLE'}, 'deepseek': {'status': 'AVAILABLE'}},
                        'enabled': True, 'daily_calls': {}}
        self.source = b'theorem fixture : True := True.intro\n'
        self.sha_source = hashlib.sha256(self.source).hexdigest()
        self.fake_git = patch.object(lane, '_git_bytes', side_effect=self.git_read)
        self.git_mock = self.fake_git.start()
        self.addCleanup(self.fake_git.stop)

    def git_read(self, root, *args):
        if args[0] == 'rev-parse':
            return (args[-1].removesuffix('^{commit}') + '\n').encode()
        if args[0] == 'merge-base':
            return b''
        if args[0] == 'show':
            return self.source
        self.fail('Unexpected Git operation: ' + repr(args))

    def task(self, ident, deps=(), external=False, owner='codex'):
        t = {'id': ident, 'owner': owner, 'state': 'READY', 'spec_approved': True,
             'dependencies': list(deps), 'allowed_paths': ['research/' + ident + '/'],
             'sources': ['research/' + ident + '/Proof.lean'], 'history': []}
        registry = 'external_reservations' if external else 'tasks'
        self.e.state[registry][ident] = t
        if external:
            t.update(task_ids=[ident], status='HANDED_OFF')
        return t

    def evidence(self, ident, digit='a', pins=()):
        log = self.root / (ident + '-' + digit + '.log')
        log.write_text('')  # Lean successful runs may have an empty log.
        return {'candidate_sha': digit * 40, 'base_sha': '0' * 40,
                'sources': {'research/' + ident + '/Proof.lean': self.sha_source},
                'dependency_pins': copy.deepcopy(list(pins)),
                'build': {'command': ['lean', 'research/' + ident + '/Proof.lean'],
                          'cwd': str(self.root), 'exit_code': 0, 'finished_at': '2026-10-19T00:00:00Z',
                          'log_path': str(log), 'log_sha256': hashlib.sha256(b'').hexdigest()}}

    def record(self, ident, digit='a', pins=()):
        evidence = self.evidence(ident, digit, pins)
        with self.e.lock():
            lane.record_author_compiled(self.e, ident, evidence)
        return evidence

    def test_compiled_candidate_opens_development_not_formal_acceptance(self):
        a = self.task('A'); a['state'] = 'SUBMITTED'
        b = self.task('B', ['A'])
        self.assertFalse(lane.development_ready(self.e, b))
        self.record('A')
        self.assertTrue(lane.development_ready(self.e, b))
        self.assertFalse(ready(b, self.e.state['tasks'], self.e.runtime))
        self.assertEqual(a['state'], 'SUBMITTED')
        self.assertNotIn('acceptance', a)
        self.assertEqual(lane.dependency_pins(self.e, b), [{'task_id': 'A', 'candidate_sha': 'a' * 40}])

    def test_external_dependency_uses_same_journal(self):
        a = self.task('A', external=True, owner='deepseek')
        b = self.task('B', ['A'])
        self.record('A')
        self.assertTrue(lane.development_ready(self.e, b))
        self.assertNotIn('A', self.e.state['tasks'])
        self.assertIn('a' * 40, a['development_candidates']['A'])

    def test_missing_external_dependency_list_fails_closed(self):
        a = self.task('A', external=True)
        del a['dependencies']
        with self.assertRaises(ValueError):
            lane.record_author_compiled(self.e, 'A', self.evidence('A'))

    def test_failed_unbound_or_sorry_build_cannot_enable_candidate(self):
        self.task('A')
        cases = []
        e = self.evidence('A'); e['build']['exit_code'] = 1; cases.append(e)
        e = self.evidence('A'); e['build']['exit_code'] = False; cases.append(e)
        e = self.evidence('A'); e['build']['log_sha256'] = 'f' * 64; cases.append(e)
        e = self.evidence('A'); e['sources'][next(iter(e['sources']))] = 'e' * 64; cases.append(e)
        e = self.evidence('A'); del e['build']['command']; cases.append(e)
        for evidence in cases:
            with self.subTest(evidence=evidence), self.assertRaises(ValueError):
                lane.record_author_compiled(self.e, 'A', evidence)
        e = self.evidence('A')
        log = Path(e['build']['log_path']); log.write_text("warning: declaration uses 'sorry'\n")
        e['build']['log_sha256'] = hashlib.sha256(log.read_bytes()).hexdigest()
        with self.assertRaises(ValueError):
            lane.record_author_compiled(self.e, 'A', e)
        self.assertNotIn('development_heads', self.e.state['tasks']['A'])

    def test_commit_scope_and_exact_dependency_pins(self):
        self.task('A'); b = self.task('B', ['A'])
        self.record('A')
        e = self.evidence('B')
        with self.assertRaises(ValueError): lane.record_author_compiled(self.e, 'B', e)
        e['dependency_pins'] = [{'task_id': 'A', 'candidate_sha': 'b' * 40}]
        with self.assertRaises(ValueError): lane.record_author_compiled(self.e, 'B', e)
        e['dependency_pins'] = lane.dependency_pins(self.e, b)
        b['allowed_paths'] = ['research/B/Proof.lean/child']
        with self.assertRaises(ValueError): lane.record_author_compiled(self.e, 'B', e)

    def test_log_drift_and_record_drift_block(self):
        a = self.task('A'); b = self.task('B', ['A'])
        e = self.record('A')
        Path(e['build']['log_path']).write_text('changed')
        self.assertFalse(lane.development_ready(self.e, b))
        Path(e['build']['log_path']).write_text('')
        a['development_candidates']['A']['a' * 40]['sources']['research/A/Proof.lean'] = 'f' * 64
        self.assertFalse(lane.development_ready(self.e, b))

    def test_immutable_commit_records_and_latest_head(self):
        self.task('A'); b = self.task('B', ['A'])
        e = self.record('A')
        e['build']['command'].append('--changed')
        with self.assertRaises(ValueError): lane.record_author_compiled(self.e, 'A', e)
        self.record('A', 'b')
        self.assertEqual(lane.dependency_pins(self.e, b)[0]['candidate_sha'], 'b' * 40)
        self.assertEqual(len(self.e.state['tasks']['A']['development_candidates']['A']), 2)

    def test_quarantine_exact_version_transitive_consumers_and_replacement(self):
        a = self.task('A'); b = self.task('B', ['A']); c = self.task('C', ['B'])
        self.record('A', 'a')
        self.record('B', 'b', lane.dependency_pins(self.e, b))
        self.record('C', 'c', lane.dependency_pins(self.e, c))
        self.record('A', 'd')  # New valid A does not silently repair historical B.
        old = copy.deepcopy(self.e.state)
        with self.e.lock(): affected = lane.quarantine(self.e, 'A', 'a' * 40, 'Concrete counterexample')
        self.assertEqual({p['task_id'] for p in affected}, {'A', 'B', 'C'})
        self.assertTrue(lane.development_ready(self.e, b))  # Fresh development can use A@d.
        self.assertFalse(lane.development_ready(self.e, c))  # Existing B@b used A@a.
        for ident in ('A', 'B', 'C'):
            self.assertEqual(old['tasks'][ident]['state'], self.e.state['tasks'][ident]['state'])
            self.assertEqual(old['tasks'][ident]['development_candidates'], self.e.state['tasks'][ident]['development_candidates'])
        with self.assertRaises(ValueError): self.record('A', 'a')

    def test_dispute_blocks_and_uncompiled_state_labels_do_not_pass(self):
        a = self.task('A'); b = self.task('B', ['A'])
        a.update(candidate_sha='a' * 40, state='MERGED')
        self.assertFalse(lane.development_ready(self.e, b))
        self.record('A')
        lane.quarantine(self.e, 'A', 'a' * 40, 'Statement disputed', disposition='DISPUTED')
        self.assertFalse(lane.development_ready(self.e, b))
        self.assertEqual(a['state'], 'MERGED')

    def test_legacy_baseline_inherited_commits_propagate_without_backfill(self):
        legacy = self.task('Legacy', external=True)
        legacy['proof_accepted'] = True  # This label is NOT a formal acceptance.
        baseline = self.task('Baseline')
        self.task('Next', ['Baseline'])
        e = self.evidence('Baseline', 'b')
        e['build']['inherited_commits'] = ['a' * 40]
        lane.record_author_compiled(self.e, 'Baseline', e)
        self.assertTrue(lane.development_ready(self.e, self.e.state['tasks']['Next']))
        affected = lane.quarantine(self.e, 'Legacy', 'a' * 40, 'Defect in inherited legacy source')
        self.assertEqual({p['task_id'] for p in affected}, {'Legacy', 'Baseline'})
        self.assertFalse(lane.development_ready(self.e, self.e.state['tasks']['Next']))
        self.assertEqual(baseline['dependencies'], [])
        self.assertNotIn('development_candidates', legacy)

    def test_existing_engine_lock_excludes_concurrent_claimers(self):
        other = Engine.__new__(Engine)
        other.runtime, other.statepath = self.e.runtime, self.e.statepath
        with self.e.lock():
            with self.assertRaises(BlockingIOError):
                with other.lock():
                    self.fail('A second scheduler acquired the same lock')

    def test_restart_retains_small_record_in_existing_state(self):
        self.task('A'); self.task('B', ['A']); self.record('A')
        atomic(self.e.statepath, self.e.state)
        with self.e.lock():
            self.assertTrue(lane.development_ready(self.e, self.e.state['tasks']['B']))
        self.assertEqual(set(self.root.glob('*.json')), {self.e.statepath})

    def test_pull_claim_respects_existing_lock_and_no_fake_job(self):
        self.task('A'); b = self.task('B', ['A']); self.record('A')
        self.e.state['tasks']['A']['state'] = 'SUBMITTED'
        with self.e.lock():
            claim = lane.claim_next(self.e, 'codex')
            self.assertIsNone(lane.claim_next(self.e, 'codex'))
        self.assertEqual(claim['task_ids'], ['B'])
        self.assertEqual(claim['dependency_pins'], lane.dependency_pins(self.e, b))
        self.assertEqual(self.e.state['jobs'], {})
        self.assertEqual(b['state'], 'CLAIMED')
        with self.assertRaises(ValueError): lane.release_claim(self.e, claim['claim_id'], 'wrong', 'done')
        lane.release_claim(self.e, claim['claim_id'], claim['lease_token'], 'Author explicitly stopped')
        self.assertEqual(b['state'], 'BLOCKED')
        self.assertIsNotNone(lane.claim_next(self.e, 'codex'))

    def test_compiled_pull_submission_releases_only_its_lease(self):
        self.task('A')
        claim = lane.claim_next(self.e, 'codex')
        e = self.evidence('A')
        with self.assertRaises(ValueError): lane.record_author_compiled(self.e, 'A', e)
        e.update(claim_id=claim['claim_id'], claim_token=claim['lease_token'])
        lane.record_author_compiled(self.e, 'A', e)
        self.assertEqual(self.e.state['tasks']['A']['state'], 'SUBMITTED')
        self.assertEqual(self.e.state['external_reservations'][claim['claim_id']]['status'], 'HANDED_OFF')
        self.assertNotIn('acceptance', self.e.state['tasks']['A'])

    def test_external_deepseek_pull_workers_and_same_worktree(self):
        a = self.task('A', external=True, owner='deepseek'); a.pop('state'); a['status'] = 'READY'
        self.task('B', external=True, owner='deepseek')
        self.e.state['external_reservations']['desktop'] = {
            'status': 'AWAITING_HANDOFF', 'owner': 'deepseek', 'task_ids': [], 'allowed_paths': [],
            'worktree': str(self.root / 'ds4')}  # No worker_slot in a legacy Desktop reservation.
        with self.e.lock(): claim = lane.claim_next(self.e, 'deepseek')
        self.assertEqual(claim['worker_slot'], 'deepseek-5')
        self.assertIsNone(lane.claim_next(self.e, 'deepseek', 'deepseek-4'))
        e = self.evidence('A'); e.update(claim_id=claim['claim_id'], claim_token=claim['lease_token'])
        lane.record_author_compiled(self.e, 'A', e)
        self.assertEqual(a['state'], 'SUBMITTED')
        self.assertNotIn('A', self.e.state['tasks'])
        self.assertEqual(self.e.state['external_reservations']['desktop']['status'], 'AWAITING_HANDOFF')

    def test_external_scopes_and_active_job_conflicts_remain_blocking(self):
        self.task('A')
        self.e.state['external_reservations']['other'] = {'status': 'AWAITING_HANDOFF', 'task_ids': [],
                                                        'allowed_paths': ['research/A/**']}
        self.assertIsNone(lane.claim_next(self.e, 'codex'))
        self.e.state['external_reservations']['other']['status'] = 'HANDED_OFF'
        j = self.task('J', owner='claude'); j['allowed_paths'] = ['research/A/']
        self.e.state['jobs']['job'] = {'task': 'J', 'agent': 'claude', 'kind': 'review'}
        self.assertIsNone(lane.claim_next(self.e, 'codex'))

    def test_quarantine_marks_running_pull_without_releasing_scope(self):
        self.task('A')['state'] = 'SUBMITTED'; self.task('B', ['A']); self.record('A')
        claim = lane.claim_next(self.e, 'codex')
        lane.quarantine(self.e, 'A', 'a' * 40, 'Concrete defect')
        lease = self.e.state['external_reservations'][claim['claim_id']]
        self.assertIn('development_blocked', lease)
        self.assertEqual(lease['status'], 'AWAITING_HANDOFF')
        self.assertEqual(self.e.state['tasks']['B']['state'], 'CLAIMED')

    def test_pause_quota_capacity_and_unapproved_spec(self):
        a = self.task('A')
        self.e.state['enabled'] = False
        self.assertIsNone(lane.claim_next(self.e, 'codex'))
        self.e.state['enabled'] = True
        a['spec_approved'] = False
        self.assertFalse(lane.development_ready(self.e, a))
        self.assertIsNone(lane.claim_next(self.e, 'codex'))
        a['spec_approved'] = True
        self.e.cfg['max_concurrency'] = 0
        self.assertIsNone(lane.claim_next(self.e, 'codex'))


if __name__ == '__main__':
    unittest.main()
