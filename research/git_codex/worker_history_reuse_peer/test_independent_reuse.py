"""Reviewer-added preservation probes; all Git/state mutation is in fixtures.

The acceptance records are synthetic software fixtures, not mathematical
receipts or an opposite-engineer proof review.
"""
import copy
import importlib.util
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch


W = Path(__file__).resolve().parent
ROOT = W.parents[2]
sys.path.insert(0, str(ROOT))
SPEC = importlib.util.spec_from_file_location('author_worker_reuse_fixtures', ROOT / 'tests/test_worker_reuse.py')
fixtures = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(fixtures)
core, validation = fixtures.core, fixtures.validation


class IndependentReuseTests(unittest.TestCase):
    def setUp(self):
        self.h = fixtures.WorkerReuseTests(methodName='runTest')
        self.h.setUp()
        self.addCleanup(self.h.doCleanups)

    def observe(self, name, data):
        out = W / 'evidence/independent-observations'
        out.mkdir(parents=True, exist_ok=True)
        data.update(shared_project_git_operations=False, synthetic_software_acceptances_only=True)
        (out / (name + '.json')).write_text(json.dumps(data, indent=2) + '\n')

    def hidden_wip_case(self, route, flag, operation, physical='bytes'):
        """A clean-status fixture must be refused before any native merge."""
        h = fixtures.WorkerReuseTests(methodName='runTest')
        h.setUp()
        try:
            if operation == 'delete':
                h.integration = h.commit(h.root, {'README.md': None})
            if route == 'fast-forward':
                worker = h.directory / 'independent-ff-worker'
                h.git(h.root, 'worktree', 'add', '-q', '-b', 'auto/independent-ff', str(worker), h.base)
                h.worker = worker
                h.worker_head = h.base
                h.engine.cfg['agents']['codex'].update(worktree=str(worker), branch='auto/independent-ff')
            path = h.worker / 'README.md'
            before_blob = path.read_bytes()
            h.git(h.worker, 'update-index', flag, '--', 'README.md')
            if physical == 'bytes':
                path.write_bytes(('Independent hidden WIP: ' + route + '-' + flag + '-' + operation + '\n').encode())
            elif physical == 'mode':
                h.git(h.worker, 'config', 'core.filemode', 'false')
                path.chmod(0o755)
            elif physical == 'missing':
                path.unlink()
            else:
                raise AssertionError('Unknown physical fixture')
            before_raw = path.read_bytes() if path.exists() else None
            before_mode = path.lstat().st_mode if path.exists() else None
            before_head = h.head(h.worker)
            before_index = h.git(h.worker, 'write-tree')
            self.assertEqual(h.git(h.worker, 'status', '--porcelain'), '')
            merges = []
            old_native, old_legacy = validation._git, core.git

            def native(repo, *args, **kwargs):
                if 'merge' in args:
                    merges.append({'route': 'validation._git', 'args': list(args)})
                return old_native(repo, *args, **kwargs)

            def legacy(repo, *args, **kwargs):
                if 'merge' in args:
                    merges.append({'route': 'core.git', 'args': list(args)})
                return old_legacy(repo, *args, **kwargs)

            error = None
            with patch.object(validation, '_git', side_effect=native), patch.object(core, 'git', side_effect=legacy):
                try:
                    h.prepare()
                except Exception as exc:
                    error = exc
            after_raw = path.read_bytes() if path.exists() else None
            after_mode = path.lstat().st_mode if path.exists() else None
            after_head = h.head(h.worker)
            after_index = h.git(h.worker, 'write-tree')
            name = '-'.join([route, flag[2:], operation, physical])
            self.observe('hidden-wip-' + name, {'route': route, 'flag': flag, 'operation': operation,
                'physical_change': physical, 'status_before': '', 'error': str(error) if error else None,
                'error_type': type(error).__name__ if error else None, 'native_merge_calls': merges,
                'physical_bytes_preserved': before_raw == after_raw,
                'physical_mode_preserved': before_mode == after_mode,
                'worker_head_before': before_head, 'worker_head_after': after_head,
                'index_tree_before': before_index, 'index_tree_after': after_index,
                'integration_head_before_and_after': h.integration,
                'head_blob_differed_from_physical_bytes': before_raw != before_blob})
            self.assertIsInstance(error, RuntimeError, 'Refuse the actual unsafe physical state')
            self.assertEqual(merges, [], 'The guard must stop before Git can alter worktree files')
            self.assertEqual(after_raw, before_raw, 'Actual manual bytes must survive')
            self.assertEqual(after_mode, before_mode, 'Actual physical mode must survive')
            self.assertEqual(after_head, before_head)
            self.assertEqual(after_index, before_index)
            self.assertEqual(h.head(h.root), h.integration)
        finally:
            h.doCleanups()

    def test_hidden_index_flags_cannot_reach_native_history_merge(self):
        for flag in ['--assume-unchanged', '--skip-worktree']:
            for operation in ['replace', 'delete']:
                with self.subTest(flag=flag, operation=operation):
                    self.hidden_wip_case('reuse', flag, operation)

    def test_hidden_index_flags_cannot_reach_native_fast_forward(self):
        for flag in ['--assume-unchanged', '--skip-worktree']:
            for operation in ['replace', 'delete']:
                with self.subTest(flag=flag, operation=operation):
                    self.hidden_wip_case('fast-forward', flag, operation)

    def test_hidden_executable_mode_cannot_be_overwritten(self):
        for route in ['reuse', 'fast-forward']:
            with self.subTest(route=route):
                self.hidden_wip_case(route, '--assume-unchanged', 'replace', physical='mode')

    def test_hidden_physical_deletion_cannot_be_recreated(self):
        for route in ['reuse', 'fast-forward']:
            with self.subTest(route=route):
                self.hidden_wip_case(route, '--assume-unchanged', 'replace', physical='missing')

    def test_durable_pause_after_preview_preserves_both_heads(self):
        h = self.h
        original = validation._git
        fired = []

        def request_pause(path, *args, **kwargs):
            result = original(path, *args, **kwargs)
            if args[:1] == ('merge-tree',) and not fired:
                fired.append(True)
                (h.engine.runtime / 'pause-request').write_text('reviewer fixture stop\n')
            return result

        with patch.object(validation, '_git', side_effect=request_pause):
            with self.assertRaisesRegex(RuntimeError, '(?i)pause'):
                h.prepare()
        h.unchanged()
        self.assertTrue((h.engine.runtime / 'pause-request').is_file())
        self.observe('pause-between-preview-and-merge', {'pause_injected': True,
            'worker_head_before_and_after': h.worker_head, 'integration_head_before_and_after': h.integration})

    def test_pause_during_physical_write_scan_is_rechecked_before_merge(self):
        h = self.h
        original = validation._tree_entry
        fired = []

        def pause_during_scan(repo, tree, path):
            result = original(repo, tree, path)
            if Path(repo) == h.worker and path == 'README.md' and not fired:
                fired.append(True)
                (h.engine.runtime / 'pause-request').write_text('stop during physical guard\n')
            return result

        with patch.object(validation, '_tree_entry', side_effect=pause_during_scan):
            with self.assertRaisesRegex(RuntimeError, '(?i)pause'):
                h.prepare()
        self.assertTrue(fired, 'The actual head-to-preview write scan was exercised')
        h.unchanged()
        self.observe('pause-during-physical-scan', {'pause_injected_in_actual_write_scan': True,
            'worker_head_before_and_after': h.worker_head, 'integration_head_before_and_after': h.integration})

    def test_candidate_and_union_receipt_byte_tampering_are_not_status_labels(self):
        h = self.h
        for field in ['validation', 'union_validation']:
            with self.subTest(field=field):
                path = Path(h.old[field]['receipt_path'])
                body = path.read_bytes()
                path.write_bytes(body + b'\n')
                with self.assertRaisesRegex(RuntimeError, 'sealed merged acceptance'):
                    h.prepare()
                h.unchanged()
                path.write_bytes(body)
                self.assertTrue(core._accepted(h.old, h.engine.runtime))
        self.observe('receipt-byte-binding', {'candidate_receipt_tamper_rejected': True,
            'union_receipt_tamper_rejected': True, 'worker_head_unchanged': h.worker_head})

    def test_valid_own_seal_still_requires_actual_dependency_readiness(self):
        h = self.h
        dependency = copy.deepcopy(h.old)
        dependency.update(id='DEPENDENCY', state='VERIFIED', dependencies=[])
        dependency.pop('acceptance')
        h.engine.state['tasks']['DEPENDENCY'] = dependency
        h.engine._seal_acceptance(dependency)
        self.assertTrue(core._accepted(dependency, h.engine.runtime))
        h.old['dependencies'] = ['DEPENDENCY']
        h.engine._seal_acceptance(h.old)
        self.assertTrue(core._accepted(h.old, h.engine.runtime))
        self.assertTrue(h.engine.ready(h.old))
        dependency['acceptance']['sha256'] = '0' * 64
        self.assertTrue(core._accepted(h.old, h.engine.runtime), 'Own seal remains exact in this negative')
        self.assertFalse(h.engine.ready(h.old))
        with self.assertRaisesRegex(RuntimeError, 'sealed merged acceptance'):
            h.prepare()
        h.unchanged()
        self.observe('dependency-ready-not-label', {'own_seal_valid': True,
            'dependency_ready': False, 'reuse_rejected': True, 'worker_head_unchanged': h.worker_head})

    def test_sealed_integration_receipt_must_be_ancestral_to_current_integration(self):
        h = self.h
        tree = h.git(h.root, 'rev-parse', 'HEAD^{tree}')
        unrelated = validation._git(h.root, 'commit-tree', tree, data=b'Software fixture unrelated root\n').stdout.decode().strip()
        h.old['integration_sha'] = unrelated
        h.old['union_validation'] = h.kernel('unrelated-union', unrelated, h.integration_before_pick)
        h.engine._seal_acceptance(h.old)
        self.assertTrue(core._accepted(h.old, h.engine.runtime))
        with self.assertRaisesRegex(RuntimeError, 'not ancestral'):
            h.prepare()
        h.unchanged()
        self.observe('accepted-union-history-binding', {'synthetic_seal_valid': True,
            'unrelated_accepted_integration_sha': unrelated, 'reuse_rejected': True,
            'worker_head_unchanged': h.worker_head, 'actual_integration_head': h.integration})

    def test_registry_alias_cannot_borrow_another_task_seal_for_a_different_path_id(self):
        h = self.h
        actual = copy.deepcopy(h.old)
        actual['id'] = 'ACTUAL'
        actual.pop('acceptance')
        h.engine.state['tasks']['ACTUAL'] = actual
        h.engine._seal_acceptance(actual)
        self.assertTrue(core._accepted(actual, h.engine.runtime))
        h.engine.state['tasks']['OLD'] = actual  # Corrupted/historical key, not ordinary registration.
        packet = dict(h.envelope, task_id='ACTUAL')
        before = h.commit(h.worker, {h.handoff: json.dumps(packet)})
        with self.assertRaises(RuntimeError):
            h.prepare()
        h.unchanged(before)
        self.observe('literal-path-id-binding', {'accepted_record_itself_valid': True,
            'task_record_id': 'ACTUAL', 'packet_path_task_id': 'OLD',
            'mismatched_registry_key_rejected': True, 'worker_head_preserved': before})

    def test_literal_handoff_does_not_exempt_sibling_metadata_or_executable_packet(self):
        h = self.h
        sibling = 'coord/handoffs/OLD/notes.json'
        before = h.commit(h.worker, {sibling: json.dumps(h.envelope)})
        with self.assertRaisesRegex(RuntimeError, 'unaccepted source/code'):
            h.prepare()
        h.unchanged(before)
        h.commit(h.worker, {sibling: None})
        (h.worker / h.handoff).chmod(0o755)
        h.git(h.worker, 'update-index', '--chmod=+x', '--', h.handoff)
        h.git(h.worker, 'commit', '-q', '-m', 'Software fixture executable packet')
        before = h.head(h.worker)
        self.assertEqual(h.git(h.worker, 'status', '--porcelain'), '')
        with self.assertRaisesRegex(RuntimeError, 'literal scoped new regular file'):
            h.prepare()
        h.unchanged(before)
        self.observe('no-broad-coord-exemption', {'sibling_metadata_rejected': True,
            'executable_literal_packet_rejected': True, 'worker_head_preserved': before})

    def test_ignored_parent_file_and_symlink_survive_but_unrelated_cache_is_allowed(self):
        h = self.h
        raw = h.git(h.worker, 'rev-parse', '--git-path', 'info/exclude')
        exclude = Path(raw)
        if not exclude.is_absolute():
            exclude = h.worker / exclude
        with exclude.open('a') as stream:
            stream.write('\nblocked-parent\n.lake/\n')
        incoming = h.root / 'blocked-parent/new.txt'
        incoming.parent.mkdir()
        incoming.write_text('trusted integration addition\n')
        h.git(h.root, 'add', '-f', '--', 'blocked-parent/new.txt')
        h.git(h.root, 'commit', '-q', '-m', 'Software fixture tracked incoming parent')
        h.integration = h.head(h.root)
        blocker = h.worker / 'blocked-parent'
        blocker.write_text('ignored manual parent file\n')
        self.assertEqual(h.git(h.worker, 'status', '--porcelain'), '')
        with self.assertRaises(RuntimeError):
            h.prepare()
        h.unchanged()
        self.assertEqual(blocker.read_text(), 'ignored manual parent file\n')
        blocker.unlink()
        external = h.directory / 'outside-parent'
        external.mkdir()
        (external / 'keep.txt').write_text('external data preserved\n')
        blocker.symlink_to(external, target_is_directory=True)
        self.assertEqual(h.git(h.worker, 'status', '--porcelain'), '')
        with self.assertRaises(RuntimeError):
            h.prepare()
        h.unchanged()
        self.assertTrue(blocker.is_symlink())
        self.assertEqual((external / 'keep.txt').read_text(), 'external data preserved\n')
        blocker.unlink()
        cache = h.worker / '.lake/local-cache.keep'
        cache.parent.mkdir()
        cache.write_text('unrelated ignored cache preserved\n')
        self.assertEqual(h.git(h.worker, 'status', '--porcelain'), '')
        h.prepare()
        self.assertEqual(cache.read_text(), 'unrelated ignored cache preserved\n')
        self.assertEqual((h.worker / 'blocked-parent/new.txt').read_text(), 'trusted integration addition\n')
        self.assertEqual(h.engine.state['milestones'], [])
        self.observe('physical-parent-collisions', {'ignored_parent_file_preserved': True,
            'ignored_parent_symlink_and_external_data_preserved': True,
            'unrelated_ignored_lake_cache_allowed': True, 'integration_head_unchanged': h.integration})


if __name__ == '__main__':
    unittest.main(verbosity=2)
