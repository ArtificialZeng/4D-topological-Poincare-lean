"""Independent no-model slot probes; only synthetic metadata and temporary files.

No Git commands, services, real worker processes, or credentials are invoked.
The proof command builder is real; capability and process execution are mocked.
"""
import fcntl
import json
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from tools.proof_orchestrator import core, workers


class IndependentSlotProbes(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(dir=Path(__file__).parent)
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.common = self.root / 'synthetic-common'
        (self.common / 'objects').mkdir(parents=True)
        self.runtime = self.root / 'runtime'
        self.runtime.mkdir()
        self.dirs = {}
        for name in ('codex', 'codex-2'):
            worktree = self.root / name
            worktree.mkdir()
            gitdir = self.common / 'worktrees' / name
            gitdir.mkdir(parents=True)
            (worktree / '.git').write_text('gitdir: ' + str(gitdir) + '\n')
            (gitdir / 'commondir').write_text('../..\n')
            (gitdir / 'gitdir').write_text(str(worktree / '.git') + '\n')
            (gitdir / 'HEAD').write_text('ref: refs/heads/auto/' + name + '\n')
            self.dirs[name] = worktree
        self.engine = core.Engine.__new__(core.Engine)
        self.engine.root = self.root
        self.engine.runtime = self.runtime
        self.engine.statepath = self.root / 'state.json'
        self.engine.cfg = {
            'agents': {'codex': {'worktree': str(self.dirs['codex']),
                                'branch': 'auto/codex', 'model': 'test-model'},
                       'claude': {'worktree': str(self.root / 'claude'),
                                  'branch': 'auto/claude', 'model': 'fable'}},
            'codex_slots': [{'id': 'codex-2', 'worktree': str(self.dirs['codex-2']),
                             'branch': 'auto/codex-2'}],
            'git_common_dir': str(self.common), 'worker_timeout_seconds': 1}
        self.job = None
        self.observed = []

    def publish(self, slot='codex-2', legacy=False):
        out = self.runtime / 'jobs' / 'JOB'
        out.mkdir(parents=True)
        (out / 'prompt.txt').write_text('Synthetic no-model independent probe.')
        (out / 'stdout.log').write_text('{"outcome":"BLOCKED"}')
        self.job = {'id': 'JOB', 'task': 'TASK', 'agent': 'codex', 'kind': 'proof',
                    'cwd': str(self.dirs[slot]), 'out': str(out),
                    'start_head': 'a' * 40, 'candidate_sha': None,
                    'deadline': time.time() + 60}
        if not legacy:
            self.job['worker_slot'] = slot
            self.job['worker_branch'] = 'auto/' + slot
        self.persist()
        return out

    def persist(self):
        out = Path(self.job['out'])
        (out / 'job.json').write_text(json.dumps(self.job))
        self.engine.statepath.write_text(json.dumps({'jobs': {'JOB': self.job}}))

    def execute(self):
        def no_process(argv, cwd, out, timeout, env):
            self.observed.append({'cwd': cwd, 'argv': argv})
            return {'exit_code': 0, 'classification': 'success',
                    'stdout_path': str(Path(out) / 'stdout.log')}
        with patch.object(workers, 'capability_probe', return_value={'available': True}) as probe, \
             patch.object(workers, 'run_bounded', side_effect=no_process):
            core.run_job(self.engine, 'JOB')
        return probe

    def test_lifetime_lock_rejects_second_runner_before_probe(self):
        self.publish()
        with (self.runtime / 'codex-2.lock').open('a+') as handle:
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
            with self.assertRaises(BlockingIOError):
                self.execute()
        self.assertEqual(self.observed, [])
        self.execute()
        self.assertEqual(len(self.observed), 1)

    def test_primary_lock_does_not_block_independent_secondary(self):
        self.publish()
        with (self.runtime / 'codex.lock').open('a+') as handle:
            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
            self.execute()
        self.assertEqual(len(self.observed), 1)

    def test_legacy_missing_slot_uses_primary_lock_and_branch(self):
        self.publish('codex', legacy=True)
        self.execute()
        self.assertTrue((self.runtime / 'codex.lock').exists())
        self.assertFalse((self.runtime / 'codex-2.lock').exists())
        self.assertIn('refs/heads/auto/codex', ' '.join(self.observed[0]['argv']))

    def test_changed_disk_slot_cannot_rebind_active_lease(self):
        out = self.publish()
        changed = {**self.job, 'worker_slot': 'codex', 'cwd': str(self.dirs['codex'])}
        (out / 'job.json').write_text(json.dumps(changed))
        with self.assertRaises(ValueError):
            self.execute()
        self.assertEqual(self.observed, [])

    def test_actual_branch_mismatch_is_rejected_by_real_profile_builder(self):
        self.publish()
        gitdir = self.common / 'worktrees' / 'codex-2'
        (gitdir / 'HEAD').write_text('ref: refs/heads/incorrect\n')
        with self.assertRaisesRegex(ValueError, 'branch mismatch'):
            self.execute()
        self.assertEqual(self.observed, [])

    def test_removed_slot_rejects_restart(self):
        self.publish()
        self.engine.cfg['codex_slots'] = []
        with self.assertRaises(ValueError):
            self.execute()
        self.assertEqual(self.observed, [])

    def test_state_changed_at_lock_boundary_rejects_restart(self):
        self.publish()
        real_flock = fcntl.flock
        def changed_state(fd, operation):
            real_flock(fd, operation)
            changed = {**self.job, 'candidate_sha': 'b' * 40}
            self.engine.statepath.write_text(json.dumps({'jobs': {'JOB': changed}}))
        with patch.object(core.fcntl, 'flock', side_effect=changed_state):
            with self.assertRaisesRegex(ValueError, 'lease completed or changed'):
                self.execute()
        self.assertEqual(self.observed, [])

    def test_fixed_config_retarget_cannot_reuse_old_branch_lease(self):
        self.publish()
        self.engine.cfg['codex_slots'][0]['branch'] = 'auto/rebound'
        gitdir = self.common / 'worktrees' / 'codex-2'
        (gitdir / 'HEAD').write_text('ref: refs/heads/auto/rebound\n')
        with self.assertRaises(ValueError):
            self.execute()
        self.assertEqual(self.observed, [])


if __name__ == '__main__':
    unittest.main(verbosity=2)
