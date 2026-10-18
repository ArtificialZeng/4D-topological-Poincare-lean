"""Independent adversarial checks; only disposable repositories are mutated."""
import copy
import json
import os
import sys
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path('/Users/zeng/Lean4D-worktrees/codex')
sys.path.insert(0, str(ROOT / 'tests'))
import test_snapshot_backend as fixtures
v = fixtures.v


class IndependentSnapshotTest(unittest.TestCase):
    setUp = fixtures.SnapshotBackendTest.setUp
    git = fixtures.SnapshotBackendTest.git
    commit = fixtures.SnapshotBackendTest.commit
    task = fixtures.SnapshotBackendTest.task
    gate = fixtures.SnapshotBackendTest.gate
    validate = fixtures.SnapshotBackendTest.validate
    runs = fixtures.SnapshotBackendTest.runs
    resign = fixtures.SnapshotBackendTest.resign
    update_artifact = fixtures.SnapshotBackendTest.update_artifact
    identity = fixtures.SnapshotBackendTest.identity

    def test_manifest_new_blob_does_not_authorize_wrong_candidate_rows(self):
        receipt = self.gate()
        path = Path(receipt['source_snapshot']['manifest'])
        body = json.loads(path.read_bytes())
        body['inputs'][0]['roles'].append('forged_role')
        payload = v._json_bytes(body)
        path.write_bytes(payload)
        receipt['source_snapshot']['sha256'] = v._digest(payload)
        receipt['source_snapshot']['git_blob'] = self.git('hash-object', '-w', '--stdin', data=payload).decode().strip()
        self.update_artifact(receipt, path)
        result = self.validate(self.resign(receipt))
        self.assertFalse(result['ok'])
        self.assertIn('exact candidate inputs', ' '.join(result['errors']))

    def test_source_drift_after_actual_compile_is_not_a_pass(self):
        original = v.subprocess.run
        invoked = []
        def run(argv, *args, **kwargs):
            result = original(argv, *args, **kwargs)
            if isinstance(argv, list) and '-o' in argv and str(argv[0]) == str(self.tool):
                source = next(Path(x) for x in argv if str(x).endswith('.lean'))
                source.write_bytes(b'theorem drift : True := True.intro\n')
                invoked.append(str(source))
            return result
        with mock.patch.object(v.subprocess, 'run', side_effect=run):
            result = v.run_lean_gate(self.repo, self.candidate, self.task(), self.config)
        self.assertTrue(invoked)
        self.assertEqual(result['status'], 'FAIL')
        self.assertIn('Source changed during compilation', ' '.join(result['errors']))
        self.assertTrue(Path(result['receipt_path']).is_file())
        self.assertFalse(self.validate(result)['ok'])

    def test_source_drift_during_native_audit_is_not_a_pass(self):
        original = v.subprocess.run
        invoked = []
        def run(argv, *args, **kwargs):
            result = original(argv, *args, **kwargs)
            if isinstance(argv, list) and '--stdin' in argv and str(argv[0]) == str(self.tool):
                source = self.runs()[-1] / 'snapshot/proofs/Proof.lean'
                source.write_bytes(b'theorem drift : True := True.intro\n')
                invoked.append(str(source))
            return result
        with mock.patch.object(v.subprocess, 'run', side_effect=run):
            result = v.run_lean_gate(self.repo, self.candidate, self.task(), self.config)
        self.assertTrue(invoked)
        self.assertEqual(result['status'], 'FAIL')
        self.assertIn('Source drift during audit', ' '.join(result['errors']))
        self.assertFalse(self.validate(result)['ok'])

    def test_snapshot_does_not_weaken_opposite_owner_review(self):
        receipt = self.gate()
        for edit in ({'reviewer': 'codex'}, {'owner': 'claude'}, {'candidate_sha': self.base},
                     {'semantic_checked': False}, {'status': 'FAIL'}):
            with self.subTest(edit=edit):
                self.assertFalse(self.validate(receipt, dict(self.review, **edit))['ok'])

    def test_separate_index_detects_actual_head_change_and_retains_it(self):
        newer = self.commit({'unrelated.txt': b'concurrent external update'}, self.base)
        before_index = (self.repo / '.git/index').read_bytes()
        before_source = (self.repo / 'proofs/Proof.lean').read_bytes()
        original = v._git
        changed = []
        def git(repo, *args, **kwargs):
            result = original(repo, *args, **kwargs)
            if args == ('write-tree',) and kwargs.get('_index') is not None:
                self.git('update-ref', 'refs/heads/integration', newer)
                changed.append(True)
            return result
        with mock.patch.object(v, '_git', side_effect=git):
            result = v.probe_cherry_pick(self.repo, self.candidate, self.base, self.config)
        self.assertTrue(changed)
        self.assertEqual(result['status'], 'FAIL')
        self.assertEqual(self.git('rev-parse', 'HEAD').decode().strip(), newer)
        self.assertEqual((self.repo / '.git/index').read_bytes(), before_index)
        self.assertEqual((self.repo / 'proofs/Proof.lean').read_bytes(), before_source)
        self.assertNotIn('assembled_sha', result)
        self.assertTrue((Path(result['run_dir']) / 'candidate.patch').is_file())

    def test_separate_index_detects_external_index_change_without_restoring_it(self):
        old = self.identity()
        index = self.repo / '.git/index'
        altered = old[1] + b'EXTERNAL-INDEX-SENTINEL'
        original = v._git
        changed = []
        def git(repo, *args, **kwargs):
            result = original(repo, *args, **kwargs)
            if args == ('write-tree',) and kwargs.get('_index') is not None:
                index.write_bytes(altered)
                changed.append(True)
            return result
        with mock.patch.object(v, '_git', side_effect=git):
            result = v.probe_cherry_pick(self.repo, self.candidate, self.base, self.config)
        self.assertTrue(changed)
        self.assertEqual(result['status'], 'FAIL')
        self.assertEqual(index.read_bytes(), altered)
        self.assertEqual(self.git('rev-parse', 'HEAD'), old[0])
        self.assertEqual((self.repo / 'proofs/Proof.lean').read_bytes(), old[2])
        self.assertNotIn('assembled_sha', result)

    def test_common_snapshot_lock_blocks_assembly_without_writes(self):
        before = self.identity()
        lease = v._SnapshotBudget(self.repo, self.config)
        try:
            result = v.probe_cherry_pick(self.repo, self.candidate, self.base, self.config)
            self.assertEqual(result['status'], 'FAIL')
            self.assertIn('locked', ' '.join(result['errors']))
            self.assertEqual(self.identity(), before)
            self.assertEqual(self.runs(), [])
        finally:
            lease.close()

    def test_entire_probe_preserves_index_when_clean_status_would_refresh_it(self):
        source = self.repo / 'proofs/Proof.lean'
        st = source.stat()
        os.utime(source, ns=(st.st_atime_ns, st.st_mtime_ns + 3_000_000_000))
        before = self.identity()
        result = v.probe_cherry_pick(self.repo, self.candidate, self.base, self.config)
        self.assertEqual(result['status'], 'PASS', result)
        self.assertEqual(self.identity(), before)
        self.assertTrue(result['requires_union_gate'])

    def test_process_output_over_budget_retained_fail_blocks_later_allocations(self):
        self.config['max_gate_snapshot_bytes'] = 1024 * 1024
        original = v.subprocess.run
        def run(argv, *args, **kwargs):
            result = original(argv, *args, **kwargs)
            if isinstance(argv, list) and '-o' in argv and str(argv[0]) == str(self.tool):
                result.stdout = result.stdout + ('x' * (2 * 1024 * 1024))
            return result
        with mock.patch.object(v.subprocess, 'run', side_effect=run):
            result = v.run_lean_gate(self.repo, self.candidate, self.task(), self.config)
        self.assertEqual(result['status'], 'FAIL')
        self.assertIn('byte limit', ' '.join(result['errors']))
        self.assertEqual(len(self.runs()), 1)
        log = self.runs()[0] / 'Proof.txt'
        self.assertEqual(log.stat().st_size, 2 * 1024 * 1024)
        again = v.run_lean_gate(self.repo, self.candidate, self.task(), self.config)
        self.assertEqual(again['status'], 'FAIL')
        self.assertEqual(len(self.runs()), 1)
        self.assertEqual(log.stat().st_size, 2 * 1024 * 1024)


if __name__ == '__main__':
    unittest.main(verbosity=2)
