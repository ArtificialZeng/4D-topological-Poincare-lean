"""Explicit obligation keys prevent duplicate production, not semantic claims."""
import unittest

import test_fast_lane as fixtures
from proof_orchestrator import fast_lane
from proof_orchestrator.core import CONTRACT_FIELDS, _json_digest, contract_digest


class ObligationTests(unittest.TestCase):
    def setUp(self):
        self.fixture = fixtures.FastLaneTests()
        self.fixture.setUp()
        self.addCleanup(self.fixture.doCleanups)
        self.e = self.fixture.e

    def test_completed_key_blocks_production_but_preserves_review_and_old_contracts(self):
        t = self.fixture.task('New')
        old_digest = _json_digest({key: t.get(key) for key in CONTRACT_FIELDS})
        self.assertEqual(contract_digest(t), old_digest)
        t['obligation_key'] = 'lemma:original-centers'
        keyed_digest = contract_digest(t)
        self.assertNotEqual(keyed_digest, old_digest)
        for status in ('AUTHOR_COMPILED', 'VERIFIED', 'MERGED'):
            self.e.state['obligations'] = {t['obligation_key']: {'status': status, 'candidate_sha': 'a' * 40}}
            self.assertFalse(self.e.task_dispatch_allowed(t))
        t['state'] = 'SUBMITTED'
        self.assertTrue(self.e.task_dispatch_allowed(t))  # Milestone review remains possible.
        t['state'] = 'READY'; t.pop('obligation_key')
        self.assertTrue(self.e.task_dispatch_allowed(t))
        self.assertEqual(contract_digest(t), old_digest)
        t['obligation_key'] = 'consumer:whole-holes'
        self.assertNotEqual(contract_digest(t), keyed_digest)
        self.assertTrue(self.e.task_dispatch_allowed(t))

    def test_active_job_and_pull_lease_block_same_key_across_disjoint_scopes(self):
        a = self.fixture.task('A'); b = self.fixture.task('B')
        a['obligation_key'] = b['obligation_key'] = 'lemma:original-centers'
        self.e.state['jobs']['J'] = {'task': 'A', 'agent': 'claude', 'kind': 'proof'}
        self.assertFalse(self.e.task_dispatch_allowed(b))  # Legacy job uses task key.
        self.e.state['jobs']['J']['obligation_key'] = a['obligation_key']
        a['obligation_key'] = 'renamed-after-claim'
        self.assertFalse(self.e.task_dispatch_allowed(b))  # Stored job key is fixed.
        self.e.state['jobs'].clear(); a['obligation_key'] = b['obligation_key']
        self.e.cfg['codex_slots'] = [{'id': 'codex-2', 'worktree': str(self.fixture.root / 'codex2'), 'branch': 'agent/codex2'}]
        with self.e.lock():
            claim = fast_lane.claim_next(self.e, 'codex', 'codex')
            self.assertEqual(claim['obligation_key'], a['obligation_key'])
            self.assertIsNone(fast_lane.claim_next(self.e, 'codex', 'codex-2'))
            c = self.fixture.task('Consumer'); c['obligation_key'] = 'consumer:whole-holes'
            self.assertEqual(fast_lane.claim_next(self.e, 'codex', 'codex-2')['task_ids'], ['Consumer'])

    def test_author_record_publishes_exact_key_without_granting_acceptance(self):
        a = self.fixture.task('A'); a['obligation_key'] = 'lemma:original-centers'
        self.fixture.record('A')
        result = self.e.state['obligations'][a['obligation_key']]
        self.assertEqual((result['task_id'], result['candidate_sha'], result['status']), ('A', 'a' * 40, 'AUTHOR_COMPILED'))
        self.assertNotIn('acceptance', a)
        b = self.fixture.task('B'); b['obligation_key'] = a['obligation_key']
        self.assertFalse(self.e.task_dispatch_allowed(b))
        result['status'] = 'MERGED'
        self.fixture.record('A')
        self.assertEqual(self.e.state['obligations'][a['obligation_key']]['status'], 'MERGED')

    def test_explicit_desktop_lease_and_quarantined_repair(self):
        a = self.fixture.task('A'); a['obligation_key'] = 'lemma:original-centers'
        b = self.fixture.task('B'); b['obligation_key'] = a['obligation_key']
        self.e.state['external_reservations']['Desktop'] = {
            'status': 'AWAITING_HANDOFF', 'obligation_key': a['obligation_key'],
            'task_ids': ['Desktop'], 'allowed_paths': ['other/scope/']}
        self.assertFalse(self.e.task_dispatch_allowed(b))
        self.e.state['external_reservations']['Desktop']['status'] = 'HANDED_OFF'
        self.fixture.record('A')
        fast_lane.quarantine(self.e, 'A', 'a' * 40, 'Actual semantic defect fixture')
        self.assertEqual(self.e.state['obligations'][a['obligation_key']]['status'], 'QUARANTINED')
        self.assertTrue(self.e.task_dispatch_allowed(b))


if __name__ == '__main__':
    unittest.main()
