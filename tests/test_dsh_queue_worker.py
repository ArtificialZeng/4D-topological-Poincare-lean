"""Temporary Git repositories and fake bounded runners; never calls a model."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import dsh_queue_worker as queue
from proof_orchestrator.core import Engine


def git(root, *args):
    return subprocess.run(['git', *args], cwd=root, capture_output=True, check=True).stdout.decode().strip()


class QueueTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.top = Path(self.tmp.name).resolve()
        self.root = self.top / 'integration'
        self.root.mkdir()
        git(self.root, 'init', '-q', '-b', 'integration')
        git(self.root, 'config', 'user.name', 'Fixture author')
        git(self.root, 'config', 'user.email', 'fixture@local.invalid')
        (self.root / 'README.md').write_text('Initial fixture\n')
        git(self.root, 'add', 'README.md'); git(self.root, 'commit', '-qm', 'initial')
        self.worktree = self.top / 'deepseek-4'
        self.branch = 'agent/deepseek-4'
        git(self.root, 'worktree', 'add', '-qb', self.branch, str(self.worktree))
        self.base = git(self.worktree, 'rev-parse', 'HEAD')
        self.scope = 'research/git_deepseek/T/'
        self.source = self.scope + 'Proof.lean'
        self.log = self.scope + 'compile.log'
        self.manifest = self.scope + 'READY_FOR_COMMIT.json'
        self.task = {'id': 'T', 'owner': 'deepseek', 'state': 'READY', 'status': 'READY',
                     'task_ids': ['T'], 'spec_approved': True, 'dependencies': [],
                     'allowed_paths': [self.scope], 'sources': [self.source],
                     'worker_slot': 'deepseek-4', 'worktree': str(self.worktree),
                     'prompt_path': str(self.root / 'prompt.txt')}
        (self.root / 'prompt.txt').write_text('Synthetic fixture; never sent to a model.\n')

    def handoff(self):
        folder = self.worktree / self.scope
        folder.mkdir(parents=True, exist_ok=True)
        source = b'theorem fixture : True := True.intro\n'
        (self.worktree / self.source).write_bytes(source)
        (self.worktree / self.log).write_text('')
        receipt = {'source_files': {self.source: hashlib.sha256(source).hexdigest()},
                   'files': [self.source, self.log, self.manifest],
                   'build': {'command': ['lean', 'Proof.lean'], 'exit_code': 0,
                             'cwd': str(folder), 'finished_at': '2026-10-19T00:00:00Z',
                             'log_path': str(self.worktree / self.log),
                             'log_sha256': hashlib.sha256(b'').hexdigest()},
                   'next_step': 'Use the exact compiled candidate'}
        self.write_receipt(receipt)
        return receipt

    def write_receipt(self, receipt):
        (self.worktree / self.manifest).write_text(json.dumps(receipt, indent=2) + '\n')

    def commit(self):
        return queue.host_commit(self.worktree, self.branch, self.base, self.task, self.manifest)

    def engine(self):
        config = self.top / 'config.json'
        config.write_text(json.dumps({'root': str(self.root), 'agents': {}, 'max_concurrency': 2,
                                      'daily_calls_per_worker': 20,
                                      'pull_workers': {'deepseek-4': {'owner': 'deepseek',
                                          'worktree': str(self.worktree), 'branch': self.branch}}}))
        e = Engine(config)
        e.state['enabled'] = True
        e.state['workers']['deepseek'] = {'status': 'AVAILABLE'}
        e.state['external_reservations'] = {'T': self.task.copy()}
        e.event('fixture_initialized')
        with e.lock(): e.save()
        return e

    def assert_uncommitted(self):
        self.assertEqual(git(self.worktree, 'rev-parse', 'HEAD'), self.base)
        self.assertTrue((self.worktree / self.source).exists())

    def test_exact_host_commit_authorship_and_no_command_execution(self):
        receipt = self.handoff()
        marker = self.top / 'must-not-exist'
        receipt['build']['command'] = ['sh', '-c', 'touch ' + str(marker)]
        self.write_receipt(receipt)
        (self.worktree / 'unrelated.txt').write_text('Preserve unrelated WIP\n')
        result = self.commit()
        self.assertFalse(marker.exists())
        self.assertEqual(git(self.worktree, 'show', '-s', '--format=%an'), 'DeepSeek')
        self.assertEqual(git(self.worktree, 'rev-parse', 'HEAD^'), self.base)
        self.assertEqual(set(git(self.worktree, 'diff', '--name-only', self.base, 'HEAD').splitlines()), set(receipt['files']))
        self.assertEqual(git(self.worktree, 'diff', '--cached', '--name-only'), '')
        self.assertEqual((self.worktree / 'unrelated.txt').read_text(), 'Preserve unrelated WIP\n')
        self.assertEqual(result['sources'], receipt['source_files'])

    def test_existing_foreign_stage_is_not_committed_or_reset(self):
        self.handoff()
        (self.worktree / 'README.md').write_text('Foreign staged edit\n')
        git(self.worktree, 'add', 'README.md')
        with self.assertRaisesRegex(ValueError, 'staged'): self.commit()
        self.assert_uncommitted()
        self.assertEqual(git(self.worktree, 'diff', '--cached', '--name-only'), 'README.md')

    def test_explicit_bound_log_can_override_ignore_without_staging_other_logs(self):
        receipt = self.handoff()
        (self.worktree / '.gitignore').write_text('*.log\n')
        unrelated = self.worktree / 'unrelated.log'
        unrelated.write_text('Preserve unrelated ignored WIP\n')
        result = self.commit()
        committed = set(git(self.worktree, 'diff', '--name-only', self.base, 'HEAD').splitlines())
        self.assertEqual(committed, set(receipt['files']))
        self.assertEqual(git(self.worktree, 'show', result['candidate_sha'] + ':' + self.log), '')
        self.assertEqual(unrelated.read_text(), 'Preserve unrelated ignored WIP\n')
        self.assertNotIn('.gitignore', committed)
        self.assertNotIn('unrelated.log', committed)

    def test_source_hash_and_failed_build_are_rejected(self):
        receipt = self.handoff()
        receipt['source_files'][self.source] = 'f' * 64
        self.write_receipt(receipt)
        with self.assertRaisesRegex(ValueError, 'source bytes'): self.commit()
        receipt = self.handoff(); receipt['build']['exit_code'] = 1
        self.write_receipt(receipt)
        with self.assertRaisesRegex(ValueError, 'Build failed'): self.commit()
        self.assert_uncommitted()

    def test_log_hash_and_sorry_are_rejected(self):
        receipt = self.handoff()
        (self.worktree / self.log).write_text('drift\n')
        with self.assertRaisesRegex(ValueError, 'unbound'): self.commit()
        data = b"warning: declaration uses 'sorry'\n"
        (self.worktree / self.log).write_bytes(data)
        receipt['build']['log_sha256'] = hashlib.sha256(data).hexdigest()
        self.write_receipt(receipt)
        with self.assertRaisesRegex(ValueError, 'sorry'): self.commit()
        self.assert_uncommitted()

    def test_symlinks_caches_and_credentials_cannot_enter_commit(self):
        receipt = self.handoff()
        outside = self.top / 'external.lean'; outside.write_text('theorem fixture : True := True.intro\n')
        (self.worktree / self.source).unlink()
        (self.worktree / self.source).symlink_to(outside)
        with self.assertRaisesRegex(ValueError, 'Symlink'): self.commit()
        (self.worktree / self.source).unlink()
        for name in ('objects/cache.json', 'credentials.txt'):
            receipt = self.handoff()
            path = self.worktree / self.scope / name
            path.parent.mkdir(parents=True, exist_ok=True); path.write_text('data\n')
            receipt['files'].append(self.scope + name); self.write_receipt(receipt)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, 'allowed code'): self.commit()
        self.assert_uncommitted()

    def test_out_of_scope_and_omitted_lean_are_rejected(self):
        receipt = self.handoff()
        receipt['files'].append('README.md'); self.write_receipt(receipt)
        with self.assertRaisesRegex(ValueError, 'outside'): self.commit()
        self.handoff()
        (self.worktree / self.scope / 'Omitted.lean').write_text('theorem omitted : True := True.intro\n')
        with self.assertRaisesRegex(ValueError, 'Unlisted'): self.commit()
        self.assert_uncommitted()

    def test_branch_or_base_drift_rejected_without_history_changes(self):
        self.handoff()
        with self.assertRaisesRegex(ValueError, 'HEAD changed'):
            queue.host_commit(self.worktree, self.branch, '1' * 40, self.task, self.manifest)
        with self.assertRaisesRegex(ValueError, 'branch changed'):
            queue.host_commit(self.worktree, 'wrong-branch', self.base, self.task, self.manifest)
        self.assert_uncommitted()

    def test_queue_claim_runner_release_and_development_record(self):
        e = self.engine()
        calls = []
        def fake_runner(argv, check):
            calls.append(argv)
            self.assertFalse(check)
            # The expensive subprocess is not run under the scheduler lock.
            with e.lock(): pass
            self.handoff()
            return subprocess.CompletedProcess(argv, 130)  # Step-limit is not mathematical failure.
        result = queue.run_queue(e, 'deepseek-4', runner=fake_runner)
        self.assertEqual(result[0]['status'], 'AUTHOR_COMPILED')
        self.assertEqual(len(calls), 1)
        self.assertEqual(calls[0][-8:], ['--seconds', '1200', '--steps', '40', '--output-tokens', '80000', '--request-tokens', '24000'])
        self.assertEqual(e.state['external_reservations']['T']['state'], 'SUBMITTED')
        self.assertEqual(e.state['jobs'], {})
        self.assertTrue(all(v['status'] == 'HANDED_OFF' for v in e.state['external_reservations'].values() if v.get('pull_claim')))
        self.assertIn(result[0]['candidate_sha'], e.state['external_reservations']['T']['development_candidates']['T'])

    def test_missing_or_stale_handoff_blocks_without_automatic_repeat(self):
        e = self.engine()
        self.handoff()  # Historical handoff must not be silently reused.
        calls = []
        result = queue.run_queue(e, 'deepseek-4', max_tasks=2, runner=lambda *a, **k: calls.append(a))
        self.assertEqual(result[0]['status'], 'BLOCKED')
        self.assertEqual(len(calls), 1)
        self.assert_uncommitted()
        task = e.state['external_reservations']['T']
        self.assertEqual(task['state'], 'BLOCKED')
        self.assertFalse(task['auto_unblock'])
        self.assertEqual(queue.run_queue(e, 'deepseek-4', runner=lambda *a, **k: self.fail('Unexpected retry')), [])

    def test_missing_handoff_keeps_new_wip(self):
        e = self.engine()
        def fake_runner(*args, **kwargs):
            folder = self.worktree / self.scope; folder.mkdir(parents=True)
            (self.worktree / self.source).write_text('-- partial work\n')
        result = queue.run_queue(e, 'deepseek-4', runner=fake_runner)
        self.assertEqual(result[0]['status'], 'BLOCKED')
        self.assert_uncommitted()
        self.assertEqual((self.worktree / self.source).read_text(), '-- partial work\n')

    def test_task_slot_assignment_and_bounded_queue(self):
        e = self.engine()
        wrong = self.task.copy(); wrong.update(id='Wrong', task_ids=['Wrong'], worker_slot='deepseek-5')
        with e.lock():
            e.state['external_reservations'] = {'Wrong': wrong, **e.state['external_reservations']}
            e.event('fixture_wrong_slot'); e.save()
        result = queue.run_queue(e, 'deepseek-4', runner=lambda *a, **k: self.handoff())
        self.assertEqual(result[0]['task'], 'T')
        self.assertEqual(e.state['external_reservations']['Wrong']['state'], 'READY')
        with self.assertRaises(ValueError): queue.run_queue(e, 'deepseek-4', max_tasks=3)

    def test_at_most_two_registered_tasks_run_sequentially(self):
        e = self.engine()
        second = self.task.copy()
        second_scope = 'research/git_deepseek/T2/'
        second.update(id='T2', task_ids=['T2'], allowed_paths=[second_scope], sources=[second_scope + 'Proof.lean'])
        with e.lock():
            e.state['external_reservations']['T2'] = second
            e.event('fixture_second_task'); e.save()
        calls = []
        def fake_runner(argv, check):
            ident = argv[argv.index('--task') + 1]; calls.append(ident)
            if ident == 'T2':
                self.scope = second_scope
                self.source, self.log, self.manifest = [self.scope + p for p in ('Proof.lean', 'compile.log', 'READY_FOR_COMMIT.json')]
            self.handoff()
        result = queue.run_queue(e, 'deepseek-4', max_tasks=2, runner=fake_runner)
        self.assertEqual(calls, ['T', 'T2'])
        self.assertEqual([r['status'] for r in result], ['AUTHOR_COMPILED', 'AUTHOR_COMPILED'])
        self.assertEqual(git(self.worktree, 'rev-parse', 'HEAD~2'), self.base)

    def test_explicitly_released_claim_is_not_overwritten_on_return(self):
        e = self.engine()
        def fake_runner(argv, check):
            self.handoff()
            with e.lock():
                key, lease = next((k, v) for k, v in e.state['external_reservations'].items() if v.get('pull_claim'))
                queue.release_claim(e, key, lease['lease_token'], 'Explicit operator stop')
                e.state['external_reservations']['T']['auto_unblock'] = False
                e.save()
        result = queue.run_queue(e, 'deepseek-4', runner=fake_runner)
        self.assertEqual(result[0]['status'], 'BLOCKED')
        self.assert_uncommitted()
        self.assertEqual(e.state['external_reservations']['T']['next_step'], 'Explicit operator stop')

    def test_daily_budget_reserved_before_runner_and_failed_start_still_counts(self):
        e = self.engine()
        e.cfg['daily_calls_per_worker'] = 1
        second = self.task.copy()
        second.update(id='T2', task_ids=['T2'], allowed_paths=['research/git_deepseek/T2/'],
                      sources=['research/git_deepseek/T2/Proof.lean'])
        with e.lock():
            e.state['external_reservations']['T2'] = second
            e.event('fixture_second_task'); e.save()
        calls = []
        def failed_start(argv, check):
            calls.append(argv)
            saved = json.loads(e.statepath.read_text())
            self.assertEqual(saved['daily_calls'][queue.now()[:10]]['deepseek'], 1)
            self.assertEqual(saved['events'][-1]['kind'], 'dsh_call_reserved')
            raise OSError('Synthetic process startup failure')
        result = queue.run_queue(e, 'deepseek-4', max_tasks=2, runner=failed_start)
        self.assertEqual(result[0]['status'], 'BLOCKED')
        self.assertEqual(len(calls), 1)
        self.assertEqual(e.state['daily_calls'][queue.now()[:10]]['deepseek'], 1)
        self.assertEqual(e.state['external_reservations']['T2']['state'], 'READY')
        self.assertEqual(queue.run_queue(e, 'deepseek-4', runner=lambda *a, **k: self.fail('Exceeded daily budget')), [])
        self.assertEqual(e.state['daily_calls'][queue.now()[:10]]['deepseek'], 1)


if __name__ == '__main__':
    unittest.main()
