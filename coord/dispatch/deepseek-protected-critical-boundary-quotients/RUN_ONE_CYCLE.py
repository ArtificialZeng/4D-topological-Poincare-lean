"""Explicit fifth bounded cycle; reuse existing queue/lock/provider/daily cap.

One exact task, one model call at most. The previous supervisor's cumulative
three-call ledger is retained unchanged; no counter reset or global change.
"""
import contextlib
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'tools'))
from proof_orchestrator.core import Engine, now
from dsh_goal_supervisor import live_dsh_processes, preview_claim
from dsh_queue_worker import run_queue, shared_lock

TASK = 'DS-088-PROTECTED-CRITICAL-BOUNDARY-QUOTIENTS'
CYCLE = 'explicit-cycle-005-DS088'


class ExactTaskEngine:
    def __init__(self, engine):
        self.engine, self.first = engine, True

    def __getattr__(self, name):
        return getattr(self.engine, name)

    @contextlib.contextmanager
    def lock(self):
        with self.engine.lock():
            if self.first:
                parent = self.engine.state['external_reservations']['DS-CONTINUOUS-FREEDMAN']
                cycle = parent['bounded_cycles'][CYCLE]
                if cycle['status'] != 'APPROVED' or cycle['max_calls'] != 1:
                    raise ValueError('Cycle already used or not explicitly approved')
                if live_dsh_processes(self.engine):
                    raise ValueError('Actual DeepSeek writer already running; preserve it')
                claim = preview_claim(self.engine, 'deepseek-4')
                if claim is None or claim['task_ids'] != [TASK]:
                    raise ValueError('Exact task selection changed before claim')
                cycle.update(status='RUNNING', started_at=now())
                self.engine.event('explicit_bounded_cycle_started', cycle=CYCLE, task=TASK)
                self.first = False
            yield


if __name__ == '__main__':
    engine = Engine(ROOT / 'coord/orchestrator/config.json')
    start = time.monotonic()
    results = run_queue(ExactTaskEngine(engine), 'deepseek-4', max_tasks=1)
    with shared_lock(engine):
        parent = engine.state['external_reservations']['DS-CONTINUOUS-FREEDMAN']
        cycle = parent['bounded_cycles'][CYCLE]
        cycle.update(status='FINISHED', finished_at=now(), seconds=time.monotonic()-start,
                     results=results, full_original_theorem_proved=False)
        engine.event('explicit_bounded_cycle_finished', cycle=CYCLE, results=results)
        engine.save()
    print(json.dumps(results, indent=2))
