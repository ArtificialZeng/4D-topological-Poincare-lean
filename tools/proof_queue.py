#!/usr/bin/env python3
"""Pull work and publish author builds through the existing scheduler journal.

No model calls, GUI control, Git resets or mathematical acceptance. All mutations
use the same Engine lock and commit the same integration state as orchestrate.py.
"""
import argparse
import json
from pathlib import Path

from proof_orchestrator.core import Engine
from proof_orchestrator import fast_lane


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--config', default=str(
        Path(__file__).resolve().parents[1] / 'coord/orchestrator/config.json'))
    sub = parser.add_subparsers(dest='command', required=True)
    sub.add_parser('status')
    claim = sub.add_parser('claim-next')
    claim.add_argument('--agent', required=True)
    claim.add_argument('--slot', required=True)
    submit = sub.add_parser('submit')
    submit.add_argument('--task', required=True)
    submit.add_argument('--evidence', required=True)
    release = sub.add_parser('release')
    release.add_argument('--claim', required=True)
    release.add_argument('--token', required=True)
    release.add_argument('--reason', required=True)
    quarantine = sub.add_parser('quarantine')
    quarantine.add_argument('--task', required=True)
    quarantine.add_argument('--sha', required=True)
    quarantine.add_argument('--reason', required=True)
    review = sub.add_parser('request-milestone-review')
    review.add_argument('--task', required=True)
    review.add_argument('--reason', required=True)
    args = parser.parse_args()
    engine = Engine(args.config)
    with engine.lock():
        if args.command == 'status':
            rows = []
            for collection in ('tasks', 'external_reservations'):
                for ident, task in engine.state.get(collection, {}).items():
                    if task.get('development_heads') or task.get('pull_claim'):
                        rows.append({key: task.get(key) for key in
                                     ('owner', 'state', 'status', 'development_heads',
                                      'worker_slot', 'next_step')} | {'id': ident})
            result = {'policy': engine.state.get('validation_cadence'), 'tasks': rows}
        elif args.command == 'claim-next':
            result = fast_lane.claim_next(engine, args.agent, worker_slot=args.slot)
            if result is None:
                result = {'status': 'NO_TASK', 'model_called': False}
        elif args.command == 'submit':
            evidence = json.loads(Path(args.evidence).read_text())
            result = fast_lane.record_author_compiled(engine, args.task, evidence)
        elif args.command == 'release':
            fast_lane.release_claim(engine, args.claim, args.token, args.reason)
            result = {'status': 'RELEASED', 'claim': args.claim}
        elif args.command == 'quarantine':
            result = fast_lane.quarantine(engine, args.task, args.sha, args.reason)
        else:
            task = engine.state['tasks'].get(args.task)
            if task is None:
                raise ValueError('Milestone terminal must be registered as a formal task')
            task['milestone_review_requested'] = True
            task['milestone_review_reason'] = args.reason
            engine.event('milestone_review_requested', task=args.task, reason=args.reason)
            result = {'status': 'REVIEW_REQUESTED', 'task': args.task}
        engine.save()
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == '__main__':
    try:
        main()
    except BlockingIOError:
        print(json.dumps({'status': 'BUSY', 'reason': 'Shared scheduler lock held; retry later'}))
