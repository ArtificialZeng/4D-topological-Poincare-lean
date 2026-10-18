"""Snapshot v2 adversarial tests. All Git writes use disposable fixture repos.

The fake compiler proves orchestration properties only. The pinned Lean smoke
case is separately marked in the test output and remains a software fixture.
"""
import ast
import copy
import hashlib
import importlib.util
import json
import os
import stat
import unittest
from pathlib import Path
from unittest import mock

import test_validation as fixture
ROOT, v = fixture.ROOT, fixture.v


class SnapshotBackendTest(unittest.TestCase):
    git = fixture.RepositoryTest.git
    commit = fixture.RepositoryTest.commit
    task = fixture.RepositoryTest.task
    gate = fixture.RepositoryTest.gate
    validate = fixture.RepositoryTest.validate
    duplicate_audit_task = fixture.RepositoryTest.duplicate_audit_task

    def setUp(self):
        fixture.RepositoryTest.setUp(self)
        self.config.update(validation_backend='git_blob_snapshot',
                           max_retained_gate_snapshots=16,
                           max_gate_snapshot_bytes=32 * 1024**2,
                           minimum_free_disk_bytes=0)

    def runs(self):
        root = Path(self.config['runtime_dir']) / 'blob-snapshots'
        return sorted(root.iterdir()) if root.exists() else []

    def resign(self, receipt):
        value = copy.deepcopy(receipt)
        path = Path(value.pop('receipt_path'))
        value.pop('receipt_sha256')
        payload = v._json_bytes(value)
        path.write_bytes(payload)
        return dict(value, receipt_path=str(path), receipt_sha256=v._digest(payload))

    def update_artifact(self, receipt, path):
        run = Path(receipt['receipt_path']).parent
        for row in receipt['artifacts']:
            if row['path'] == str(path.relative_to(run)):
                row['sha256'] = v._digest(path.read_bytes())

    def identity(self):
        return (self.git('rev-parse', 'HEAD'), (self.repo / '.git/index').read_bytes(),
                (self.repo / 'proofs/Proof.lean').read_bytes(), self.git('symbolic-ref', 'HEAD'))

    def test_default_v1_and_opt_in_v2_both_anchored_without_more_worktrees(self):
        old = dict(self.config)
        old.pop('validation_backend')
        v1 = v.run_lean_gate(self.repo, self.candidate, self.task(), old)
        self.assertEqual(v1['schema'], 'proof-orchestrator/lean-gate/v1')
        self.assertTrue(self.validate(v1)['ok'])
        before = self.git('worktree', 'list', '--porcelain')
        (self.repo / 'proofs/Proof.lean').write_text('compile_fail -- private author WIP\n')
        wip = (self.repo / 'proofs/Proof.lean').read_bytes()
        with mock.patch.object(v, '_isolated', side_effect=AssertionError('must not create worktree')):
            receipt = self.gate()
        self.assertEqual(receipt['schema'], 'proof-orchestrator/lean-gate/v2')
        self.assertTrue(self.validate(receipt)['ok'], receipt)
        self.assertEqual(before, self.git('worktree', 'list', '--porcelain'))
        self.assertEqual(wip, (self.repo / 'proofs/Proof.lean').read_bytes())
        self.assertNotIn('worktree', receipt)
        self.assertEqual(receipt['resource_budget']['prior_retained_worktrees'], 1)

    def test_manifest_exact_sources_tracked_environments_modes_and_raw_evidence(self):
        env = self.directory / 'cache'; env.mkdir()
        body = json.dumps({'LEAN_PATH': str(env)}).encode()
        candidate = self.commit({'proofs/Proof.lean': ('100755', b'theorem exact : True := True.intro\n'),
                                 'proofs/environment.json': body}, self.base)
        task = self.task(candidate); task['environment'] = 'proofs/environment.json'
        receipt = self.gate(candidate, task)
        manifest = json.loads(Path(receipt['source_snapshot']['manifest']).read_bytes())
        rows = {row['path']: row for row in manifest['inputs']}
        self.assertEqual(set(rows), {'proofs/Proof.lean', 'proofs/environment.json', 'coord/LOCAL_ENVIRONMENT.json'})
        self.assertEqual(rows['proofs/Proof.lean']['mode'], '100755')
        self.assertEqual(rows['proofs/environment.json']['sha256'], v._digest(body))
        self.assertEqual(self.git('cat-file', 'blob', receipt['source_snapshot']['git_blob']), v._json_bytes(manifest))
        evidence = {row['path'] for row in receipt['artifacts']}
        self.assertTrue({'snapshot-manifest.json', 'snapshot/proofs/Proof.lean', 'snapshot/proofs/environment.json',
                         'axioms.txt', 'AllOwned.lean', 'Proof.txt', 'objects/Proof.olean'} <= evidence)
        review = dict(self.review, candidate_sha=candidate)
        self.assertTrue(self.validate(receipt, review, candidate)['ok'])

    def test_manifest_rewrite_with_updated_hashes_cannot_change_candidate_or_omit_source(self):
        for kind in ('candidate', 'omit'):
            with self.subTest(kind=kind):
                receipt = self.gate()
                path = Path(receipt['source_snapshot']['manifest'])
                manifest = json.loads(path.read_bytes())
                if kind == 'candidate':
                    manifest['candidate_sha'] = self.base
                else:
                    manifest['inputs'] = manifest['inputs'][:-1]
                path.write_bytes(v._json_bytes(manifest))
                receipt['source_snapshot']['sha256'] = v._digest(path.read_bytes())
                self.update_artifact(receipt, path)
                result = self.validate(self.resign(receipt))
                self.assertFalse(result['ok'])
                self.assertIn('Immutable snapshot manifest', ' '.join(result['errors']))

    def test_source_bytes_mode_omission_extra_and_symlink_all_fail_closed(self):
        for operation in ('bytes', 'mode', 'missing', 'extra', 'leaf_symlink', 'parent_symlink'):
            with self.subTest(operation=operation):
                receipt = self.gate()
                root = Path(receipt['source_snapshot']['root']); source = root / 'proofs/Proof.lean'
                if operation == 'bytes': source.write_bytes(b'other source')
                elif operation == 'mode': source.chmod(0o755)
                elif operation == 'missing': source.unlink()
                elif operation == 'extra': (root / 'Hidden.lean').write_bytes(b'theorem hidden : True := by trivial')
                elif operation == 'leaf_symlink':
                    source.unlink(); source.symlink_to(self.repo / 'proofs/Proof.lean')
                else:
                    source.unlink(); (root / 'proofs').rmdir(); (root / 'proofs').symlink_to(self.repo / 'proofs')
                self.assertFalse(self.validate(receipt)['ok'])
                # Restore this deliberately corrupted retained run before the
                # next subcase. The common budget must reject ANY old symlink.
                if (root / 'proofs').is_symlink():
                    (root / 'proofs').unlink(); (root / 'proofs').mkdir()
                if source.is_symlink(): source.unlink()
                (root / 'Hidden.lean').unlink(missing_ok=True)
                source.write_bytes(self.git('show', self.candidate + ':proofs/Proof.lean'))
                source.chmod(0o644)

    def test_manifest_path_escape_and_forged_candidate_sha_rejected(self):
        receipt = self.gate()
        forged = copy.deepcopy(receipt)
        forged['source_snapshot']['root'] = str(self.repo)
        self.assertFalse(self.validate(self.resign(forged))['ok'])
        other = self.commit({'proofs/note.txt': b'another candidate, same Lean blob'}, self.candidate)
        forged = copy.deepcopy(receipt); forged['candidate_sha'] = other
        result = self.validate(self.resign(forged), dict(self.review, candidate_sha=other), other)
        self.assertFalse(result['ok'])
        self.assertIn('exact candidate', ' '.join(result['errors']))

    def test_all_artifacts_and_compile_commands_and_fresh_loader_still_required(self):
        receipt = self.gate()
        for kind in ('artifact', 'command', 'loader'):
            with self.subTest(kind=kind):
                forged = copy.deepcopy(receipt)
                if kind == 'artifact': forged['artifacts'] = [r for r in forged['artifacts'] if r['path'] != 'Proof.txt']
                elif kind == 'command': forged['kernel']['runs'][0]['command'][3] = '--root=/forged'
                else: forged['actual_loader'][-1][1] = '/author/fallback/Proof.olean'
                result = self.validate(self.resign(forged))
                self.assertFalse(result['ok'], result)
        obj = Path(receipt['receipt_path']).parent / 'objects/Proof.olean'
        obj.write_bytes(b'not the audited object')
        self.assertFalse(self.validate(receipt)['ok'])

    def test_changed_source_omission_git_symlink_and_untracked_environment_rejected(self):
        sha = self.commit({'proofs/Other.lean': b'theorem other : True := True.intro'}, self.candidate)
        result = v.run_lean_gate(self.repo, sha, self.task(sha), self.config)
        self.assertEqual(result['status'], 'FAIL'); self.assertIn('omitted', ' '.join(result['errors']))
        sha = self.commit({'proofs/Proof.lean': ('120000', b'Other.lean')}, self.base)
        result = v.run_lean_gate(self.repo, sha, self.task(sha), self.config)
        self.assertEqual(result['status'], 'FAIL'); self.assertIn('Symlink', ' '.join(result['errors']))
        task = self.task(); task['environment'] = 'proofs/missing.json'
        (self.repo / 'proofs/missing.json').write_text('{"LEAN_PATH":"/untrusted"}')
        result = v.run_lean_gate(self.repo, self.candidate, task, self.config)
        self.assertEqual(result['status'], 'FAIL'); self.assertIn('tracked source', ' '.join(result['errors']))

    def test_target_object_fallback_and_missing_relative_deps_have_no_checkout_fallback(self):
        cache = self.directory / 'cache'; cache.mkdir(); (cache / 'Proof.olean').write_bytes(b'author target')
        for dependency in (str(cache), 'checkout-only-cache'):
            with self.subTest(dependency=dependency):
                candidate = self.commit({'proofs/env.json': json.dumps({'LEAN_PATH': dependency}).encode()}, self.candidate)
                task = self.task(candidate); task['environment'] = 'proofs/env.json'
                (self.repo / 'checkout-only-cache').mkdir(exist_ok=True)
                result = v.run_lean_gate(self.repo, candidate, task, self.config)
                self.assertEqual(result['status'], 'FAIL')
                self.assertIn('fallback', ' '.join(result['errors']))

    def test_failed_compilation_and_audit_retained_as_fail_not_new_worktree(self):
        for body in (b'compile_fail', b'forbidden_axiom'):
            sha = self.commit({'proofs/Proof.lean': body}, self.base)
            result = v.run_lean_gate(self.repo, sha, self.task(sha), self.config)
            self.assertEqual(result['status'], 'FAIL'); self.assertTrue(result['snapshot_retained'])
            self.assertTrue(Path(result['receipt_path']).is_file())
            self.assertFalse(self.validate(result, dict(self.review, candidate_sha=sha), sha)['ok'])
        self.assertEqual(len(self.git('worktree', 'list', '--porcelain').split(b'worktree ')) - 1, 1)

    def test_duplicate_audits_still_compile_each_copy_zero_owned_and_exact_receipt(self):
        candidate, task, _ = self.duplicate_audit_task()
        receipt = self.gate(candidate, task)
        self.assertEqual(len(receipt['kernel']['runs']), 3)
        self.assertEqual(len(receipt['zero_owned_audits']), 2)
        self.assertTrue(self.validate(receipt, dict(self.review, candidate_sha=candidate), candidate,
                                      scopes=task['allowed_paths'])['ok'])

    def test_explicit_common_budget_no_child_reset_or_v1_cap_override(self):
        self.config['max_retained_gate_worktrees'] = 0
        self.config['max_retained_gate_snapshots'] = 2
        self.gate(); self.gate()
        third = v.probe_cherry_pick(self.repo, self.candidate, self.base, self.config)
        self.assertEqual(third['status'], 'FAIL'); self.assertIn('snapshot limit', ' '.join(third['errors']))
        self.assertEqual(len(self.runs()), 2)
        child = dict(self.config, runtime_dir=str(Path(self.config['runtime_dir']) / 'other'))
        result = v.run_lean_gate(self.repo, self.candidate, self.task(), child)
        self.assertEqual(result['status'], 'FAIL'); self.assertIn('no budget reset', ' '.join(result['errors']))
        self.assertEqual(len(self.runs()), 2)
        old = dict(self.config); old.pop('validation_backend')
        result = v.run_lean_gate(self.repo, self.candidate, self.task(), old)
        self.assertEqual(result['status'], 'FAIL'); self.assertIn('worktree limit', ' '.join(result['errors']))

    def test_required_limits_byte_accounting_free_floor_and_global_lease(self):
        for edit in ({'max_gate_snapshot_bytes': 1}, {'max_retained_gate_snapshots': None},
                     {'max_retained_gate_snapshots': True}, {'validation_backend': 'other'}):
            result = v.run_lean_gate(self.repo, self.candidate, self.task(), dict(self.config, **edit))
            self.assertEqual(result['status'], 'FAIL', result)
        self.gate()
        used = sum(p.stat().st_size for run in self.runs() for p in v._regular_files(run))
        result = v.run_lean_gate(self.repo, self.candidate, self.task(),
                                 dict(self.config, max_gate_snapshot_bytes=used))
        self.assertEqual(result['status'], 'FAIL'); self.assertIn('byte limit', ' '.join(result['errors']))
        with mock.patch('shutil.disk_usage', return_value=type('Disk', (), {'free': 0})()):
            result = v.run_lean_gate(self.repo, self.candidate, self.task(), dict(self.config, minimum_free_disk_bytes=1))
            self.assertEqual(result['status'], 'FAIL'); self.assertIn('free disk', ' '.join(result['errors']))
        lease = v._SnapshotBudget(self.repo, self.config)
        try:
            result = v.run_lean_gate(self.repo, self.candidate, self.task(), self.config)
            self.assertEqual(result['status'], 'FAIL'); self.assertIn('locked', ' '.join(result['errors']))
        finally: lease.close()

    def test_snapshot_and_budget_symlink_paths_cannot_redirect_writes(self):
        parent = Path(self.config['runtime_dir']); parent.mkdir()
        outside = self.directory / 'outside'; outside.mkdir()
        (parent / 'blob-snapshots').symlink_to(outside, target_is_directory=True)
        result = v.run_lean_gate(self.repo, self.candidate, self.task(), self.config)
        self.assertEqual(result['status'], 'FAIL'); self.assertEqual(list(outside.iterdir()), [])

    def test_separate_index_success_preserves_integration_and_requires_new_union_gate(self):
        before = self.identity(); worktrees = self.git('worktree', 'list', '--porcelain')
        with mock.patch.object(v, '_isolated', side_effect=AssertionError('must not create worktree')):
            result = v.probe_cherry_pick(self.repo, self.candidate, self.base, self.config)
        self.assertEqual(result['status'], 'PASS', result)
        self.assertTrue(result['requires_union_gate']); self.assertFalse(result['integration_updated'])
        self.assertEqual(before, self.identity()); self.assertEqual(worktrees, self.git('worktree', 'list', '--porcelain'))
        self.assertEqual(self.git('show', result['assembled_sha'] + ':proofs/Proof.lean'),
                         self.git('show', self.candidate + ':proofs/Proof.lean'))
        candidate = self.gate()
        review = dict(self.review, candidate_sha=result['assembled_sha'])
        self.assertFalse(self.validate(candidate, review, result['assembled_sha'])['ok'])
        task = self.task(result['assembled_sha'], result['integration_head'])
        union = self.gate(result['assembled_sha'], task)
        self.assertTrue(self.validate(union, review, result['assembled_sha'])['ok'])
        self.assertNotEqual(candidate['receipt_path'], union['receipt_path'])

    def test_v2_status_cannot_refresh_real_index_when_only_mtime_changed(self):
        source = self.repo / 'proofs/Proof.lean'
        metadata = source.stat()
        os.utime(source, ns=(metadata.st_atime_ns, metadata.st_mtime_ns + 10_000_000_000))
        before = self.identity()
        result = v.probe_cherry_pick(self.repo, self.candidate, self.base, self.config)
        self.assertEqual(result['status'], 'PASS', result)
        self.assertEqual(before, self.identity())

    def test_separate_index_conflict_and_failed_write_tree_preserve_head_index_files_patch(self):
        local = self.commit({'proofs/Proof.lean': b'conflicting integration content'}, self.base)
        self.git('read-tree', '--reset', '-u', local); self.git('update-ref', 'refs/heads/integration', local)
        before = self.identity()
        conflict = v.probe_cherry_pick(self.repo, self.candidate, self.base, self.config)
        self.assertEqual(conflict['status'], 'FAIL', conflict); self.assertEqual(before, self.identity())
        self.assertTrue((Path(conflict['run_dir']) / 'candidate.patch').is_file())
        self.assertTrue(Path(conflict['assembly_index']).is_file()); self.assertNotIn('assembled_sha', conflict)
        self.git('read-tree', '--reset', '-u', self.base); self.git('update-ref', 'refs/heads/integration', self.base)
        before = self.identity(); original = v._git
        def fail_tree(repo, *args, **kwargs):
            if args == ('write-tree',) and kwargs.get('_index') is not None: raise v.ValidationError('fixture write-tree failure')
            return original(repo, *args, **kwargs)
        with mock.patch.object(v, '_git', side_effect=fail_tree):
            failed = v.probe_cherry_pick(self.repo, self.candidate, self.base, self.config)
        self.assertEqual(failed['status'], 'FAIL'); self.assertEqual(before, self.identity())
        self.assertTrue((Path(failed['run_dir']) / 'candidate.patch').is_file())

    def test_separate_index_never_reads_inherited_index_and_rejects_dirty_or_symlink_source(self):
        poison = self.directory / 'poison-index'; poison.write_bytes(b'preserve external index')
        with mock.patch.dict(os.environ, {'GIT_INDEX_FILE': str(poison)}):
            result = v.probe_cherry_pick(self.repo, self.candidate, self.base, self.config)
        self.assertEqual(result['status'], 'PASS', result); self.assertEqual(poison.read_bytes(), b'preserve external index')
        (self.repo / 'proofs/Proof.lean').write_bytes(b'private WIP')
        before = self.identity()
        dirty = v.probe_cherry_pick(self.repo, self.candidate, self.base, self.config)
        self.assertEqual(dirty['status'], 'FAIL'); self.assertEqual(before, self.identity())
        (self.repo / 'proofs/Proof.lean').write_bytes(self.git('show', self.base + ':proofs/Proof.lean'))
        symlink = self.commit({'proofs/Proof.lean': ('120000', b'../outside')}, self.base)
        result = v.probe_cherry_pick(self.repo, symlink, self.base, self.config)
        self.assertEqual(result['status'], 'FAIL'); self.assertIn('Symlink', ' '.join(result['errors']))

    def test_narrow_core_kernel_binding_accepts_v1_v2_but_not_unknown_schema(self):
        import sys
        sys.path.insert(0, str(ROOT / 'tools'))
        try:
            from proof_orchestrator.core import _kernel_binding
            receipt = self.gate()
            self.assertTrue(_kernel_binding(receipt, self.candidate, self.base, Path(self.config['runtime_dir'])))
            altered = copy.deepcopy(receipt); altered['schema'] = 'proof-orchestrator/lean-gate/v9'
            self.assertFalse(_kernel_binding(self.resign(altered), self.candidate, self.base, Path(self.config['runtime_dir'])))
        finally: sys.path.pop(0)

    def test_pinned_lean_snapshot_actual_native_all_owned(self):
        local_path = ROOT / 'coord/LOCAL_ENVIRONMENT.json'
        if not local_path.is_file(): self.skipTest('Pinned environment unavailable')
        local = json.loads(local_path.read_text())
        if not Path(local.get('lean', '')).is_file(): self.skipTest('Pinned Lean unavailable')
        base = self.commit({'coord/LOCAL_ENVIRONMENT.json': json.dumps(local).encode()}, self.base)
        (self.repo / 'coord/LOCAL_ENVIRONMENT.json').write_text(json.dumps(local))
        candidate = self.commit({'proofs/Proof.lean': b'theorem native_snapshot_smoke : True := True.intro\n'}, base)
        receipt = self.gate(candidate, self.task(candidate, base))
        self.assertNotIn('fixture', receipt['tool_version']); self.assertEqual(receipt['axioms']['count'], 1)
        self.assertTrue(self.validate(receipt, dict(self.review, candidate_sha=candidate), candidate, base)['ok'])
        print('REAL_SNAPSHOT_NATIVE_FIXTURE ' + json.dumps({
            'tool_version': receipt['tool_version'], 'source_sha256': receipt['source_sha256'],
            'native_owned': receipt['axioms']['count'], 'compile_exit_codes':
                [r['exit_code'] for r in receipt['kernel']['runs']], 'schema': receipt['schema'],
            'temporary_fixture_only': True}, sort_keys=True))

    def test_python39_syntax(self):
        ast.parse((ROOT / 'tools/proof_orchestrator/validation.py').read_text(), feature_version=(3, 9))
        ast.parse(Path(__file__).read_text(), feature_version=(3, 9))


if __name__ == '__main__':
    unittest.main()
