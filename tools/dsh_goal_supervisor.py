#!/usr/bin/env python3
"""Bounded child-task supervisor over the EXISTING Engine and DeepSeek queue.

The shared Engine goal/tasks/leases are authoritative. Only observational
runtime status/counters/diagnostics live under Engine.runtime; this is not a
second task database. No GUI, source generation, account/API switch or new
model route. Normal entry: --config coord/orchestrator/config.json --slot
deepseek-4. Stop gracefully by creating runtime/dsh-supervisor-stop-request;
an already-running bounded task is allowed to finish. --once inspects once.

Do not interpret AUTHOR_COMPILED as mathematical acceptance. Exhausting the
registered children yields NEEDS_ROOT_SPEC and NEVER completes the parent.
Python 3.9 standard library only.
"""
import argparse
import contextlib
import copy
import fcntl
import json
import os
from pathlib import Path
import re
import subprocess
import time

from dsh_queue_worker import run_queue
from proof_orchestrator.core import Engine, now
from proof_orchestrator.fast_lane import claim_next, development_ready, lookup, _resolve

DEFAULT_GOAL = 'DS-CONTINUOUS-FREEDMAN'
ACTIVE = {'AWAITING_HANDOFF', 'CLAIMED', 'IN_PROGRESS', 'RUNNING', 'STARTING', 'STOPPING'}
PROTECTED = {'PAUSED', 'PROBE_REQUIRED', 'AUTH_FAILED', 'QUOTA_EXHAUSTED', 'DISABLED'}
HANDED_OFF = {'HANDED_OFF', 'RELEASED', 'SUBMITTED', 'AUTHOR_COMPILED',
              'PEER_REVIEWED', 'VERIFIED', 'MERGED', 'COMPLETED', 'COMPLETE'}


def atomic(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + '.tmp-' + str(os.getpid()))
    temporary.write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n')
    temporary.replace(path)


def compiled_candidate(engine, task):
    """Check the existing exact successful build record, without rebuilding."""
    sha = task.get('development_heads', {}).get(task['id']) or task.get('candidate_sha')
    if not sha:
        return False
    try:
        _resolve(engine, [{'task_id': task['id'], 'candidate_sha': sha}])
        return True
    except (OSError, ValueError, TypeError, KeyError, AttributeError):
        return False


def live_dsh_processes(engine):
    """Read actual CLI/runner processes; never log full process arguments.

    A failed process inspection fails closed. Desktop's generic application
    process is not a CLI writer; its formal Engine reservations still block.
    """
    result = subprocess.run(['/bin/ps', '-axo', 'pid=,command='], capture_output=True,
                            text=True, timeout=10, check=True)
    rows, processes = {}, {}
    for line in result.stdout.splitlines():
        parts = line.strip().split(None, 1)
        if len(parts) != 2:
            continue
        pid, command = int(parts[0]), parts[1]
        if pid == os.getpid():
            continue
        processes[pid] = command
        bounded = re.search(r'(?:^|[/\s])dsh_(?:bounded|queue)_worker\.py(?:\s|$)', command)
        # Preserved dsh web servers / Desktop hosts are not proof writers.
        # Generic process matching therefore requires the actual headless
        # profile; GUI writing is governed by its formal Engine reservation.
        cli = (re.search(r'(?:^|[/\s])dsh(?:/|\s|$)', command)
               and re.search(r'--profile(?:=|\s+)headless(?:\s|$)', command))
        if bounded or cli:
            rows[pid] = {'pid': pid, 'kind': 'bounded_runner' if bounded else 'dsh_cli'}
    # The node process can have a package-specific executable name. Its
    # literal --patch/--runtime directory links it to the real saved run and
    # distinguishes it from unrelated reused process IDs.
    for path in (engine.runtime / 'dsh-queue').glob('*/state.json'):
        try:
            record = json.loads(path.read_text())
            for key in ('pid', 'runner_pid'):
                pid = record.get(key)
                if type(pid) is int and str(path.parent) in processes.get(pid, ''):
                    rows[pid] = {'pid': pid, 'kind': 'recorded_dsh_cli' if key == 'pid' else 'recorded_runner',
                                 'task': record.get('task')}
        except (OSError, ValueError, TypeError):
            continue
    return [rows[key] for key in sorted(rows)]


def _goal(engine, goal_id):
    goal = engine.state.get('external_reservations', {}).get(goal_id)
    if not isinstance(goal, dict):
        raise ValueError('Missing shared goal ' + goal_id)
    if not any(goal.get(k) in {'ACTIVE', 'IN_PROGRESS'} for k in ('state', 'status')):
        raise ValueError('Shared goal is not ACTIVE/IN_PROGRESS')
    children = goal.get('child_task_ids', goal.get('children'))
    if (not isinstance(children, list) or not children
            or any(not isinstance(t, str) or not t for t in children)
            or len(set(children)) != len(children) or goal_id in children):
        raise ValueError('Goal needs an explicit nonempty unique child-task list')
    return goal, children


def active_reservations(engine, goal_id, slot):
    worktree = engine.cfg['pull_workers'][slot]['worktree']
    busy = []
    for key, node in list(engine.state.get('jobs', {}).items()) + list(
            engine.state.get('external_reservations', {}).items()):
        if key == goal_id:
            continue
        # Registry nodes and actual writer leases share this dictionary.
        # Explicit handoff outranks stale mathematical IN_PROGRESS metadata;
        # the separate live process check still guards an actual writer.
        if key not in engine.state.get('jobs', {}) and node.get('status') in HANDED_OFF:
            continue
        own = (node.get('owner', node.get('agent')) == 'deepseek'
               or node.get('worker_slot') == slot
               or node.get('worktree', node.get('cwd')) == worktree)
        # Ordinary task nodes are not leases; a CLAIMED/IN_PROGRESS task is
        # conservatively busy until an explicit terminal handoff is recorded.
        status = node.get('state') if key in engine.state.get('jobs', {}) else node.get('status', node.get('state'))
        if own and (key in engine.state.get('jobs', {}) or status in ACTIVE
                    or node.get('state') in {'CLAIMED', 'IN_PROGRESS', 'RUNNING'}):
            busy.append(key)
    return busy


def prior_goal_submission(engine, children, complete):
    """Only the latest real DeepSeek pull handoff may clear stale BUSY."""
    leases = [v for v in engine.state.get('external_reservations', {}).values()
              if v.get('pull_claim') and v.get('owner') == 'deepseek']
    if not leases:
        return False
    latest = max(leases, key=lambda v: (v.get('released_at', v.get('claimed_at', '')),
                                       v.get('claimed_at', '')))
    ids = latest.get('task_ids', [])
    return (latest.get('status') == 'HANDED_OFF' and len(ids) == 1
            and ids[0] in children and ids[0] in complete
            and latest.get('reason', '').startswith('Author compiled '))


def preview_claim(engine, slot):
    """Run the EXACT existing ordered selector on an in-memory snapshot."""
    snapshot = copy.copy(engine)
    snapshot.cfg = copy.deepcopy(engine.cfg)
    snapshot.state = copy.deepcopy(engine.state)
    snapshot.changed = False
    return claim_next(snapshot, 'deepseek', slot)


class SelectionChanged(RuntimeError):
    pass


class GuardedEngine:
    """First queue claim is rechecked INSIDE its own existing Engine lock."""
    def __init__(self, supervisor, expected):
        self.supervisor, self.engine, self.expected = supervisor, supervisor.engine, expected
        self.first = True

    def __getattr__(self, key):
        return getattr(self.engine, key)

    @contextlib.contextmanager
    def lock(self):
        with self.engine.lock():
            if self.first:
                decision = self.supervisor.inspect(restore_busy=False)
                if decision.get('status') != 'READY' or decision.get('task') != self.expected:
                    raise SelectionChanged('Goal/lease/process/readiness changed before queue claim')
                self.first = False
                # Durable attempt accounting precedes any actual subprocess.
                self.supervisor.record['started_calls'] += 1
                self.supervisor.record['last_task'] = self.expected
                self.supervisor.write('DISPATCHING', task=self.expected)
            yield


class Supervisor:
    def __init__(self, engine, slot, goal_id=DEFAULT_GOAL, poll_seconds=30,
                 max_seconds=None, max_calls=None, clock=time.monotonic,
                 sleep=time.sleep, process_probe=live_dsh_processes,
                 ready=development_ready, compiled=compiled_candidate,
                 preview=preview_claim, queue=run_queue, runner=subprocess.run):
        if (not 1 <= poll_seconds <= 30 or
                (max_seconds is not None and max_seconds < 1) or
                (max_calls is not None and max_calls < 1)):
            raise ValueError('Polling must be 1..30s; optional wall/call bounds must be positive')
        config = engine.cfg.get('pull_workers', {}).get(slot)
        if not config or config.get('owner') != 'deepseek':
            raise ValueError('An existing configured DeepSeek pull slot is required')
        if not re.fullmatch(r'[A-Za-z0-9_-]+', goal_id):
            raise ValueError('Invalid goal identifier')
        self.engine, self.slot, self.goal_id = engine, slot, goal_id
        self.poll_seconds, self.max_seconds, self.max_calls = poll_seconds, max_seconds, max_calls
        self.clock, self.sleep, self.process_probe = clock, sleep, process_probe
        self.ready, self.compiled, self.preview, self.queue, self.runner = ready, compiled, preview, queue, runner
        self.folder = engine.runtime / 'dsh-goal-supervisor'
        self.path = self.folder / (goal_id + '.json')
        self.record = json.loads(self.path.read_text()) if self.path.exists() else {
            'goal': goal_id, 'slot': slot, 'started_calls': 0, 'successful_calls': 0,
            'elapsed_seconds': 0.0, 'attempts': [], 'proof_accepted': False}
        if self.record.get('goal') != goal_id or self.record.get('slot') != slot:
            raise ValueError('Existing runtime record belongs to another goal/slot')
        self.previous_elapsed = float(self.record.get('elapsed_seconds', 0))
        self.started = self.clock()

    def elapsed(self):
        return self.previous_elapsed + max(0.0, self.clock() - self.started)

    def write(self, status, **detail):
        # A new observation must not carry stale live PIDs/reservations or
        # errors from a previous state. Retain only cumulative run metadata.
        durable = {'goal', 'slot', 'started_calls', 'successful_calls',
                   'elapsed_seconds', 'attempts', 'proof_accepted', 'last_task'}
        for key in list(self.record):
            if key not in durable:
                self.record.pop(key)
        self.record.update(status=status, supervisor_pid=os.getpid(), updated_at=now(),
                           elapsed_seconds=self.elapsed(), **detail)
        atomic(self.path, self.record)
        if status in {'NEEDS_ROOT_SPEC', 'BLOCKED', 'PAUSED', 'CONFIG_ERROR', 'CALL_ERROR'}:
            atomic(self.folder / (self.goal_id + '-diagnostic.json'), {
                'at': now(), 'goal': self.goal_id, 'slot': self.slot, 'status': status,
                'detail': detail, 'parent_goal_completed': False,
                'next_step': 'Root/heartbeat supplies an exact new contract or repairs the recorded blocker; no automatic model retry.'})

    def inspect(self, restore_busy=True):
        if (self.engine.runtime / 'dsh-supervisor-stop-request').exists():
            return {'status': 'STOP_REQUESTED'}
        if self.max_seconds is not None and self.elapsed() >= self.max_seconds:
            return {'status': 'WALL_BUDGET_REACHED'}
        if self.max_calls is not None and self.record['started_calls'] >= self.max_calls:
            return {'status': 'CALL_BUDGET_REACHED'}
        goal, children = _goal(self.engine, self.goal_id)
        busy = active_reservations(self.engine, self.goal_id, self.slot)
        live = self.process_probe(self.engine)
        if busy or live:
            return {'status': 'WAITING_ACTIVE', 'reservations': busy, 'live_processes': live}
        complete = []
        for ident in children:
            task = lookup(self.engine.state, ident)
            if task.get('owner') != 'deepseek':
                raise ValueError('Goal child is not owned by DeepSeek: ' + ident)
            if self.compiled(self.engine, task):
                complete.append(ident)
        worker = self.engine.state.get('workers', {}).get('deepseek', {})
        status = worker.get('status', 'UNKNOWN')
        if status == 'BUSY' and restore_busy and prior_goal_submission(self.engine, children, complete):
            worker.update(status='AVAILABLE', checked_at=now(),
                          reason='Goal-owned successful host handoff; no active lease or actual DS CLI/runner remains.')
            self.engine.event('dsh_goal_worker_released', goal=self.goal_id, worker_slot=self.slot)
            self.engine.save()
            status = 'AVAILABLE'
        if len(complete) == len(children):
            return {'status': 'NEEDS_ROOT_SPEC', 'completed_children': complete,
                    'reason': 'All exact registered children author-compiled; parent remains ACTIVE.'}
        if status in PROTECTED:
            return {'status': 'PAUSED', 'reason': 'Existing worker safety/auth/quota pause: ' + status}
        if status != 'AVAILABLE':
            return {'status': 'PAUSED', 'reason': 'Worker unavailable without a safely finished goal-owned submission: ' + status}
        if not self.engine.claiming_allowed():
            return {'status': 'PAUSED', 'reason': 'Shared scheduler is disabled or draining'}
        if not self.engine.quota_ok('deepseek'):
            return {'status': 'PAUSED', 'reason': 'Existing DeepSeek daily call cap exhausted'}
        pending = [ident for ident in children if ident not in complete]
        expected = None
        for ident in pending:
            task = lookup(self.engine.state, ident)
            task_state = task.get('state', task.get('status'))
            if task_state == 'BLOCKED':
                return {'status': 'BLOCKED', 'task': ident,
                        'reason': task.get('next_step', 'Explicit child blocker; no automatic retry')}
            if task_state != 'READY':
                return {'status': 'NEEDS_ROOT_SPEC', 'task': ident,
                        'reason': 'Unfinished child has no exact READY contract: ' + str(task_state)}
            if self.ready(self.engine, task):
                expected = ident
                break
        if expected is None:
            return {'status': 'WAITING_DEPENDENCIES', 'pending': pending}
        selected = self.preview(self.engine, self.slot)
        if not selected:
            return {'status': 'WAITING_CAPACITY', 'task': expected}
        if selected.get('task_ids') != [expected]:
            return {'status': 'NEEDS_ROOT_SPEC', 'task': expected,
                    'reason': 'Existing ordered queue selects another task; supervisor will not steal or reorder it.',
                    'selected_task_ids': selected.get('task_ids')}
        # Leave the existing worker's full 1200s limit unchanged. Do not begin
        # a new call close to the supervisor deadline; allow host handoff time.
        if self.max_seconds is not None and self.max_seconds - self.elapsed() < 1500:
            return {'status': 'WALL_BUDGET_REACHED', 'reason': 'Less than 1200s worker + 300s host margin remains'}
        return {'status': 'READY', 'task': expected}

    def pause_on_provider_fault(self, task):
        """Only explicit existing-run error codes pause the shared worker."""
        folders = self.engine.runtime / 'dsh-queue'
        if not folders.exists():
            return
        candidates = []
        for path in folders.glob(task + '-*/state.json'):
            try:
                value = json.loads(path.read_text())
                if value.get('task') == task:
                    candidates.append((path.stat().st_mtime, value))
            except (OSError, ValueError, TypeError):
                continue
        if not candidates:
            return
        value = max(candidates, key=lambda p: p[0])[1]
        code = ' '.join(str(value.get(k, '')) for k in ('error_code', 'stop_reason', 'turn_reason')).lower()
        if not re.search(r'auth|quota|rate.?limit|billing|insufficient|permission.?denied|forbidden', code):
            return
        with self.engine.lock():
            worker = self.engine.state.setdefault('workers', {}).setdefault('deepseek', {})
            worker.update(status='PAUSED', checked_at=now(), reason='Existing bounded DeepSeek run reported an auth/quota/billing/permission fault; root intervention required.')
            self.engine.event('dsh_goal_provider_paused', goal=self.goal_id, task=task)
            self.engine.save()

    def tick(self):
        with self.engine.lock():
            decision = self.inspect()
        if decision['status'] != 'READY':
            self.write(**decision)
            return decision
        task = decision['task']
        call_started = self.clock()
        try:
            result = self.queue(GuardedEngine(self, task), self.slot, max_tasks=1, runner=self.runner)
        except SelectionChanged as exc:
            decision = {'status': 'WAITING_RECHECK', 'reason': str(exc)}
            self.write(**decision)
            return decision
        except (OSError, ValueError, RuntimeError, KeyError, TypeError, subprocess.SubprocessError) as exc:
            decision = {'status': 'CALL_ERROR', 'task': task,
                        'reason': type(exc).__name__ + ': ' + str(exc)[:500]}
            self.write(**decision)
            return decision
        self.record['attempts'].append({'task': task, 'at': now(),
                                       'elapsed_seconds': max(0.0, self.clock() - call_started),
                                       'results': result})
        successes = [r for r in result if r.get('task') == task and r.get('status') == 'AUTHOR_COMPILED']
        self.record['successful_calls'] += len(successes)
        if not successes:
            self.pause_on_provider_fault(task)
            decision = {'status': 'BLOCKED', 'task': task,
                        'reason': 'Existing bounded host queue did not author-compile this child; WIP retained, no automatic retry.',
                        'results': result}
        else:
            decision = {'status': 'CHILD_SUBMITTED', 'task': task, 'results': result}
        self.write(**decision)
        return decision

    def run(self, once=False):
        self.folder.mkdir(parents=True, exist_ok=True)
        # One supervisor for the whole DeepSeek agent, not one per worktree.
        with (self.engine.runtime / 'dsh-goal-supervisor.lock').open('a+') as handle:
            try:
                fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                return {'status': 'ALREADY_RUNNING'}
            while True:
                try:
                    result = self.tick()
                except BlockingIOError:
                    result = {'status': 'WAITING_ENGINE_LOCK'}
                    self.write(**result)
                except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as exc:
                    result = {'status': 'CONFIG_ERROR', 'reason': type(exc).__name__ + ': ' + str(exc)[:500]}
                    self.write(**result)
                if once or result['status'] in {'NEEDS_ROOT_SPEC', 'BLOCKED', 'PAUSED', 'CONFIG_ERROR',
                                               'CALL_ERROR', 'WALL_BUDGET_REACHED', 'CALL_BUDGET_REACHED', 'STOP_REQUESTED'}:
                    return result
                self.sleep(self.poll_seconds)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--config', required=True)
    parser.add_argument('--slot', default='deepseek-4')
    parser.add_argument('--goal', default=DEFAULT_GOAL)
    parser.add_argument('--poll-seconds', type=int, default=30)
    parser.add_argument('--max-seconds', type=int, default=None,
                        help='Optional local wall-time limit; omitted means no local time cap')
    parser.add_argument('--max-calls', type=int, default=None,
                        help='Optional local call-count limit; omitted means no local call cap')
    parser.add_argument('--once', action='store_true')
    args = parser.parse_args()
    supervisor = Supervisor(Engine(args.config), args.slot, args.goal, args.poll_seconds,
                            args.max_seconds, args.max_calls)
    print(json.dumps(supervisor.run(args.once), ensure_ascii=False, indent=2))


if __name__ == '__main__':
    main()
