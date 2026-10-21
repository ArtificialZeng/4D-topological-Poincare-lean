"""Pure fake Engine/clock/queue tests: no model, Git, or proof-source writes."""
import contextlib
import copy
import fcntl
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'tools'))
import dsh_goal_supervisor as goal
from proof_orchestrator.fast_lane import claim_next


class FakeClock:
    def __init__(self):
        self.value = 0.0

    def __call__(self):
        return self.value

    def sleep(self, seconds):
        self.value += seconds


class FakeEngine:
    def __init__(self, top):
        self.runtime = top / 'runtime'
        self.runtime.mkdir()
        self.root = top
        self.cfg = {'agents': {}, 'max_concurrency': 4,
                    'pull_workers': {'deepseek-4': {'owner': 'deepseek',
                        'worktree': str(top / 'ds4'), 'branch': 'agent/deepseek-4'}}}
        self.state = {'enabled': True, 'tasks': {}, 'jobs': {}, 'events': [],
                      'workers': {'deepseek': {'status': 'AVAILABLE'}},
                      'external_reservations': {
                          goal.DEFAULT_GOAL: {'id': goal.DEFAULT_GOAL, 'owner': 'deepseek',
                              'state': 'IN_PROGRESS', 'status': 'ACTIVE_CONTINUOUS_MODULE_GOAL',
                              'child_task_ids': ['T1', 'T2']}}}
        for ident in ['T1', 'T2']:
            self.state['external_reservations'][ident] = {
                'id': ident, 'owner': 'deepseek', 'state': 'READY', 'status': 'READY',
                'spec_approved': True, 'dependencies': [], 'allowed_paths': ['proof/' + ident + '/'],
                'worker_slot': 'deepseek-4', 'worktree': str(top / 'ds4'), 'ready': True}
        self.quota = True
        self.changed = False
        self.saves = 0

    @contextlib.contextmanager
    def lock(self):
        yield

    def claiming_allowed(self):
        return self.state['enabled']

    def worker_available(self, agent):
        return self.state['workers'][agent]['status'] == 'AVAILABLE'

    def quota_ok(self, agent):
        return self.quota

    def task_dispatch_allowed(self, task):
        return True

    def event(self, kind, **details):
        self.state['events'].append({'kind': kind, **details})
        self.changed = True

    def save(self):
        self.saves += 1
        self.changed = False


class SupervisorTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.top = Path(self.temp.name)
        self.engine = FakeEngine(self.top)
        self.clock = FakeClock()
        self.calls = []
        self.live = []

    def test_new_observation_does_not_retain_stale_live_processes(self):
        supervisor = self.supervisor()
        supervisor.write('WAITING_ACTIVE', live_processes=[{'pid': 999}], reservations=['old'])
        supervisor.write('PAUSED', reason='actual finished process; root repair required')
        saved = json.loads(supervisor.path.read_text())
        self.assertNotIn('live_processes', saved)
        self.assertNotIn('reservations', saved)
        self.assertEqual(saved['started_calls'], 0)
        self.assertEqual(saved['status'], 'PAUSED')

    def success_queue(self, engine, slot, max_tasks, runner):
        self.assertEqual(max_tasks, 1)
        self.assertEqual(slot, 'deepseek-4')
        with engine.lock():
            claim = claim_next(engine, 'deepseek', slot)
            self.assertIsNotNone(claim)
            ident = claim['task_ids'][0]
            self.calls.append(ident)
        with engine.lock():
            task = engine.state['external_reservations'][ident]
            task.update(state='SUBMITTED', status='SUBMITTED', author_compiled=True)
            lease = engine.state['external_reservations'][claim['claim_id']]
            lease.update(status='HANDED_OFF', released_at=ident,
                         reason='Author compiled ' + 'a' * 40)
            engine.state['workers']['deepseek']['status'] = 'BUSY'
        return [{'task': ident, 'status': 'AUTHOR_COMPILED', 'candidate_sha': 'a' * 40}]

    def supervisor(self, **changes):
        options = dict(clock=self.clock, sleep=self.clock.sleep,
                       process_probe=lambda engine: copy.deepcopy(self.live),
                       ready=lambda engine, task: task.get('ready', False),
                       compiled=lambda engine, task: task.get('author_compiled', False),
                       queue=self.success_queue)
        options.update(changes)
        return goal.Supervisor(self.engine, 'deepseek-4', **options)

    def test_real_ordered_preview_only_mutates_snapshot(self):
        before = copy.deepcopy(self.engine.state)
        claim = goal.preview_claim(self.engine, 'deepseek-4')
        self.assertEqual(claim['task_ids'], ['T1'])
        self.assertEqual(self.engine.state, before)

    def test_two_true_submissions_continue_and_parent_never_completes(self):
        supervisor = self.supervisor()
        self.assertEqual(supervisor.run()['status'], 'NEEDS_ROOT_SPEC')
        self.assertEqual(self.calls, ['T1', 'T2'])
        self.assertEqual(supervisor.record['started_calls'], 2)
        self.assertEqual(supervisor.record['successful_calls'], 2)
        self.assertEqual(self.engine.state['external_reservations'][goal.DEFAULT_GOAL]['state'], 'IN_PROGRESS')
        self.assertEqual(self.engine.state['workers']['deepseek']['status'], 'AVAILABLE')
        self.assertTrue((supervisor.folder / (goal.DEFAULT_GOAL + '-diagnostic.json')).exists())

    def test_existing_actual_cli_process_waits_without_any_claim(self):
        self.live = [{'pid': 27505, 'kind': 'dsh_cli'}]
        self.assertEqual(self.supervisor().run(once=True)['status'], 'WAITING_ACTIVE')
        self.assertEqual(self.calls, [])
        self.assertEqual(self.engine.state['external_reservations']['T1']['state'], 'READY')

    def test_any_existing_deepseek_worktree_lease_blocks(self):
        self.engine.state['external_reservations']['existing'] = {
            'owner': 'deepseek', 'pull_claim': True, 'status': 'AWAITING_HANDOFF',
            'task_ids': ['Other'], 'worker_slot': 'deepseek-5'}
        self.assertEqual(self.supervisor().run(once=True)['status'], 'WAITING_ACTIVE')
        self.assertFalse(self.calls)

    def test_explicit_handoff_outranks_historical_in_progress_registry(self):
        self.engine.state['external_reservations']['historical'] = {
            'owner': 'deepseek', 'state': 'IN_PROGRESS', 'status': 'HANDED_OFF',
            'worktree': self.engine.cfg['pull_workers']['deepseek-4']['worktree']}
        supervisor = self.supervisor()
        self.assertEqual(supervisor.run()['status'], 'NEEDS_ROOT_SPEC')
        self.assertEqual(self.calls, ['T1', 'T2'])

    def test_saved_runtime_detects_live_package_named_node_and_not_reused_pid(self):
        folder = self.engine.runtime / 'dsh-queue' / 'T1-old'
        folder.mkdir(parents=True)
        (folder / 'state.json').write_text(json.dumps({'task': 'T1', 'pid': 4321, 'runner_pid': 4322}))
        output = '4321 node /package/cli.js --patch ' + str(folder / 'overlay.yml') + '\n4322 unrelated-job\n'
        completed = mock.Mock(stdout=output)
        with mock.patch.object(goal.subprocess, 'run', return_value=completed):
            found = goal.live_dsh_processes(self.engine)
        self.assertEqual(found, [{'pid': 4321, 'kind': 'recorded_dsh_cli', 'task': 'T1'}])

    def test_idle_web_and_desktop_hosts_do_not_block_real_headless_cli_does(self):
        output = ('26970 npm exec @deepseek-ai/dsh web\n'
                  '28412 node /installed/node_modules/.bin/dsh web\n'
                  '64942 node /installed/dsh/dist/DesktopHost.js\n'
                  '52001 node /installed/node_modules/.bin/dsh --profile headless --json -\n'
                  '52002 node /installed/dsh/dist/cli.js --profile=headless --json -\n'
                  '52003 python3 /tools/dsh_bounded_worker.py --task T1\n')
        with mock.patch.object(goal.subprocess, 'run', return_value=mock.Mock(stdout=output)):
            found = goal.live_dsh_processes(self.engine)
        self.assertEqual(found, [{'pid': 52001, 'kind': 'dsh_cli'},
                                 {'pid': 52002, 'kind': 'dsh_cli'},
                                 {'pid': 52003, 'kind': 'bounded_runner'}])

    def test_busy_without_owned_success_is_not_reset(self):
        self.engine.state['workers']['deepseek']['status'] = 'BUSY'
        self.assertEqual(self.supervisor().run(once=True)['status'], 'PAUSED')
        self.assertEqual(self.engine.state['workers']['deepseek']['status'], 'BUSY')

    def test_explicit_auth_pause_is_never_reset(self):
        self.engine.state['workers']['deepseek']['status'] = 'PAUSED'
        self.assertEqual(self.supervisor().run(once=True)['status'], 'PAUSED')
        self.assertFalse(self.calls)

    def test_existing_daily_quota_is_respected(self):
        self.engine.quota = False
        result = self.supervisor().run(once=True)
        self.assertEqual(result['status'], 'PAUSED')
        self.assertIn('daily', result['reason'])
        self.assertFalse(self.calls)

    def test_no_ready_dependencies_means_no_model(self):
        for key in ['T1', 'T2']:
            self.engine.state['external_reservations'][key]['ready'] = False
        self.assertEqual(self.supervisor().run(once=True)['status'], 'WAITING_DEPENDENCIES')
        self.assertFalse(self.calls)

    def test_blocked_child_is_not_automatically_retried(self):
        self.engine.state['external_reservations']['T1'].update(state='BLOCKED', auto_unblock=True)
        self.assertEqual(self.supervisor().run(once=True)['status'], 'BLOCKED')
        self.assertFalse(self.calls)

    def test_other_first_eligible_task_is_not_stolen_or_reordered(self):
        foreign = copy.deepcopy(self.engine.state['external_reservations']['T1'])
        foreign.update(id='Foreign', allowed_paths=['foreign/'])
        self.engine.state['tasks']['Foreign'] = foreign
        result = self.supervisor().run(once=True)
        self.assertEqual(result['status'], 'NEEDS_ROOT_SPEC')
        self.assertEqual(result['selected_task_ids'], ['Foreign'])
        self.assertFalse(self.calls)

    def test_queue_first_lock_rechecks_selection_and_prevents_race(self):
        def race(engine, slot, max_tasks, runner):
            foreign = copy.deepcopy(engine.state['external_reservations']['T1'])
            foreign.update(id='Race', allowed_paths=['race/'])
            engine.state['tasks']['Race'] = foreign
            with engine.lock():
                self.fail('Guard allowed stale selection to reach actual claim')
        supervisor = self.supervisor(queue=race)
        self.assertEqual(supervisor.run(once=True)['status'], 'WAITING_RECHECK')
        self.assertEqual(supervisor.record['started_calls'], 0)

    def test_call_counter_survives_restart_and_is_not_infinite(self):
        supervisor = self.supervisor(max_calls=1)
        self.assertEqual(supervisor.run()['status'], 'CALL_BUDGET_REACHED')
        self.assertEqual(self.calls, ['T1'])
        restarted = self.supervisor(max_calls=1)
        self.assertEqual(restarted.run()['status'], 'CALL_BUDGET_REACHED')
        self.assertEqual(self.calls, ['T1'])

    def test_uncapped_wall_time_keeps_ready_successor_available(self):
        self.engine.state['external_reservations']['T1'].update(
            state='SUBMITTED', status='SUBMITTED', author_compiled=True)
        queue = mock.Mock(side_effect=AssertionError('Inspection must not dispatch'))
        runner = mock.Mock(side_effect=AssertionError('Inspection must not start a process'))
        supervisor = self.supervisor(queue=queue, runner=runner)
        self.assertIsNone(supervisor.max_seconds)
        self.clock.value = 365 * 24 * 60 * 60
        before = copy.deepcopy(self.engine.state)

        self.assertEqual(supervisor.inspect(), {'status': 'READY', 'task': 'T2'})
        self.assertEqual(self.engine.state, before)
        queue.assert_not_called()
        runner.assert_not_called()
        self.assertFalse(self.calls)

    def test_wall_and_host_margin_prevent_late_new_calls(self):
        supervisor = self.supervisor(max_seconds=7200)
        self.clock.value = 6000
        self.assertEqual(supervisor.run(once=True)['status'], 'WALL_BUDGET_REACHED')
        self.assertFalse(self.calls)

    def test_failed_submission_stops_without_retry_and_pauses_auth(self):
        def blocked(engine, slot, max_tasks, runner):
            with engine.lock():
                claim = claim_next(engine, 'deepseek', slot)
                ident = claim['task_ids'][0]
                self.calls.append(ident)
            folder = engine.runtime / 'dsh-queue' / (ident + '-fixture')
            folder.mkdir(parents=True)
            (folder / 'state.json').write_text(json.dumps({'task': ident, 'error_code': 'insufficient_quota'}))
            return [{'task': ident, 'status': 'BLOCKED'}]
        result = self.supervisor(queue=blocked).run()
        self.assertEqual(result['status'], 'BLOCKED')
        self.assertEqual(self.calls, ['T1'])
        self.assertEqual(self.engine.state['workers']['deepseek']['status'], 'PAUSED')

    def test_goal_status_and_exact_child_contract_are_required(self):
        del self.engine.state['external_reservations'][goal.DEFAULT_GOAL]['child_task_ids']
        self.assertEqual(self.supervisor().run(once=True)['status'], 'CONFIG_ERROR')
        self.assertFalse(self.calls)

    def test_global_supervisor_mutex_and_graceful_stop(self):
        supervisor = self.supervisor()
        with (self.engine.runtime / 'dsh-goal-supervisor.lock').open('a+') as lock:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
            self.assertEqual(supervisor.run(once=True)['status'], 'ALREADY_RUNNING')
        (self.engine.runtime / 'dsh-supervisor-stop-request').touch()
        self.assertEqual(supervisor.run(once=True)['status'], 'STOP_REQUESTED')
        self.assertFalse(self.calls)


if __name__ == '__main__':
    unittest.main()
