"""Compiled development dependencies, separate from formal acceptance.

All mutations below require the caller's existing ``with engine.lock():`` and
``engine.save()``. There is no second journal, Git mutation, model invocation or
Lean rerun. A build is an author's recorded successful run, NOT a trusted kernel
or semantic-review receipt. ``core.ready`` and acceptance sealing stay unchanged.

``record_author_compiled(engine, task_id, evidence)`` takes::

    {"candidate_sha": "<40 hex>", "base_sha": "<40 hex>",
     "sources": {"research/example/Proof.lean": "<sha256 of compiled bytes>"},
     "dependency_pins": [{"task_id": "A", "candidate_sha": "<40 hex>"}],
     "build": {"command": ["lean", "research/example/Proof.lean"],
               "cwd": "/absolute/worktree", "exit_code": 0,
               "finished_at": "2026-10-19T00:00:00Z",
               "log_path": "/absolute/success.log", "log_sha256": "<64 hex>"}}

Pins name ALL direct dependencies at their actual build versions, not today's
versions. An external-only node must have explicit ``dependencies`` metadata
(an empty list is valid); missing metadata fails closed. Sources are checked
against immutable Git blobs once at registration; the exact small build log is
bound and checked on use. No old library inventory is regenerated. Active pull
claims additionally require ``claim_id`` and ``claim_token`` in the evidence.
Existing explicit task/slot/scope reservations are never implicitly released.
An optional ``build.inherited_commits`` list records an inherited baseline's
exact legacy commits. It is not an acceptance receipt or an assertion that the
baseline has no Lean imports when its scheduler ``dependencies`` list is empty.
"""
import copy
import hashlib
from pathlib import Path
import re
import subprocess
import uuid

from .core import SHA, _accepted, _json_digest, now, overlaps, ready, safe_relative, transition, worker_slots

HASH = re.compile(r'^[0-9a-f]{64}$')
ACTIVE = {'AWAITING_HANDOFF'}


def lookup(state, task_id):
    """Resolve a task or an unambiguous external task, ignoring pull leases."""
    if task_id in state.get('tasks', {}):
        return state['tasks'][task_id]
    external = state.get('external_reservations', {})
    if task_id in external and not external[task_id].get('pull_claim'):
        return external[task_id]
    found = [v for v in external.values() if not v.get('pull_claim')
             and (v.get('id') == task_id or task_id in v.get('task_ids', []))]
    if len(found) != 1:
        raise ValueError('Missing or ambiguous development dependency: ' + task_id)
    return found[0]


def _nodes(state):
    return list(state.get('tasks', {}).values()) + list(state.get('external_reservations', {}).values())


def _records(state, task_id, sha):
    return [n['development_candidates'][task_id][sha] for n in _nodes(state)
            if sha in n.get('development_candidates', {}).get(task_id, {})]


def _held(state, task_id, sha):
    return any(n.get('development_holds', {}).get(task_id, {}).get(sha)
               for n in _nodes(state))


def _git_bytes(root, *args):
    return subprocess.run(['git', *args], cwd=root, capture_output=True,
                          check=True, timeout=90).stdout


def _log_ok(build):
    if (not isinstance(build, dict) or type(build.get('exit_code')) is not int
            or build['exit_code'] != 0 or not isinstance(build.get('command'), list)
            or not build['command'] or not all(isinstance(x, str) and x for x in build['command'])
            or not isinstance(build.get('finished_at'), str) or not build['finished_at'].strip()
            or not isinstance(build.get('cwd'), str) or not Path(build['cwd']).is_absolute()
            or not isinstance(build.get('log_path'), str) or not Path(build['log_path']).is_absolute()
            or not isinstance(build.get('log_sha256'), str) or not HASH.fullmatch(build['log_sha256'])):
        return False
    inherited = build.get('inherited_commits', [])
    if (not isinstance(inherited, list) or not all(isinstance(s, str) and SHA.fullmatch(s) for s in inherited)
            or len(set(inherited)) != len(inherited)):
        return False
    data = Path(build['log_path']).read_bytes()
    # Lean can exit zero after inserting sorry. This common diagnostic cannot be
    # treated as a successful development proof. This is not an axiom audit.
    return (hashlib.sha256(data).hexdigest() == build['log_sha256']
            and not re.search(rb"declaration uses ['\"]sorry['\"]|\bsorryAx\b", data))


def _pin(task_id, sha):
    if not isinstance(task_id, str) or not task_id or not isinstance(sha, str) or not SHA.fullmatch(sha):
        raise ValueError('Dependencies require exact task IDs and full commit SHAs')
    return {'task_id': task_id, 'candidate_sha': sha}


def _pins(value):
    if not isinstance(value, list):
        raise ValueError('Missing explicit dependency pins')
    result = [_pin(v['task_id'], v['candidate_sha']) for v in value]
    if value != result or len({v['task_id'] for v in result}) != len(result):
        raise ValueError('Malformed or duplicate dependency pins')
    return result


def _head(state, task_id):
    node = lookup(state, task_id)
    sha = node.get('development_heads', {}).get(task_id) or node.get('candidate_sha')
    return _pin(task_id, sha)


def _formal_ok(engine, node, sha):
    return (node.get('candidate_sha') == sha and _accepted(node, engine.runtime)
            and ready(node, engine.state['tasks'], engine.runtime))


def _resolve(engine, pins):
    """Resolve exact historical versions; reject cycles, holds and log drift."""
    active, checked = set(), set()
    def visit(pin):
        ident, sha = pin['task_id'], pin['candidate_sha']
        key = (ident, sha)
        if _held(engine.state, ident, sha):
            raise ValueError('Disputed/quarantined dependency: ' + ident + '@' + sha)
        if key in active:
            raise ValueError('Cyclic development dependency')
        if key in checked:
            return
        node = lookup(engine.state, ident)
        active.add(key)
        records = _records(engine.state, ident, sha)
        if records:
            if any(r != records[0] for r in records):
                raise ValueError('Conflicting records for one development commit')
            record = records[0]
            body = {k: v for k, v in record.items() if k not in {'record_sha256', 'recorded_at'}}
            if (record.get('schema') != 'proof-orchestrator/author-compiled/v1'
                    or record.get('task_id') != ident or record.get('candidate_sha') != sha
                    or record.get('record_sha256') != _json_digest(body)
                    or not _log_ok(record.get('build'))):
                raise ValueError('Unbound successful author build: ' + ident)
            children = _pins(record.get('dependency_pins'))
        elif _formal_ok(engine, node, sha):
            children = [_pin(d, engine.state['tasks'][d].get('candidate_sha'))
                        for d in node['dependencies']]
        else:
            raise ValueError('No compiled candidate or sealed acceptance: ' + ident)
        for child in children:
            visit(child)
        active.remove(key)
        checked.add(key)
    for pin in _pins(pins):
        visit(pin)
    return checked


def dependency_pins(engine, task):
    """Return available direct dependencies, without changing formal states."""
    deps = task.get('dependencies')
    if task.get('spec_approved') is not True or not isinstance(deps, list) or not all(isinstance(d, str) for d in deps):
        raise ValueError('Development requires an approved specification and dependency list')
    if len(set(deps)) != len(deps):
        raise ValueError('Duplicate dependencies')
    current = task.get('candidate_sha')
    if current and _held(engine.state, task.get('id'), current):
        raise ValueError('This candidate is disputed/quarantined')
    pins = [_head(engine.state, d) for d in deps]
    _resolve(engine, pins)
    return pins


def development_ready(engine, task):
    try:
        dependency_pins(engine, task)
        return True
    except (OSError, ValueError, TypeError, KeyError, AttributeError):
        return False


def _claim(engine, claim_id, token):
    lease = engine.state.get('external_reservations', {}).get(claim_id)
    if (not lease or not lease.get('pull_claim') or lease.get('status') not in ACTIVE
            or not isinstance(token, str) or lease.get('lease_token') != token):
        raise ValueError('No active pull claim with that token')
    return lease


def record_author_compiled(engine, task_id, evidence):
    """Record an actual author run; do not execute or grant acceptance for it."""
    node = lookup(engine.state, task_id)
    obligation_key = node.get('obligation_key')
    if obligation_key is not None and (not isinstance(obligation_key, str) or not obligation_key.strip()):
        raise ValueError('obligation_key must be a nonempty string')
    sha, base = evidence.get('candidate_sha'), evidence.get('base_sha')
    _pin(task_id, sha); _pin(task_id, base)
    for value in (sha, base):
        if _git_bytes(engine.root, 'rev-parse', '--verify', value + '^{commit}').decode().strip() != value:
            raise ValueError('Build must name full immutable commits')
    _git_bytes(engine.root, 'merge-base', '--is-ancestor', base, sha)
    sources = evidence.get('sources')
    if not isinstance(sources, dict) or not sources:
        raise ValueError('Missing compiled source hashes')
    if node.get('sources') and set(node['sources']) != set(sources):
        raise ValueError('Build does not cover the registered sources')
    for path, expected in sources.items():
        if (not isinstance(path, str) or not safe_relative(path) or not path.endswith('.lean')
                or not any(path == s.rstrip('/').removesuffix('/**')
                           or path.startswith(s.rstrip('/').removesuffix('/**') + '/')
                           for s in node.get('allowed_paths', []))
                or not isinstance(expected, str) or not HASH.fullmatch(expected)
                or hashlib.sha256(_git_bytes(engine.root, 'show', sha + ':' + path)).hexdigest() != expected):
            raise ValueError('Compiled source does not match the scoped Git blob: ' + str(path))
    build = evidence.get('build')
    if not _log_ok(build):
        raise ValueError('Missing bound successful build (or Lean reports sorry)')
    pins = _pins(evidence.get('dependency_pins'))
    if node.get('dependencies') != [p['task_id'] for p in pins]:
        raise ValueError('Build pins must match the explicit direct dependency list')
    if (task_id, sha) in _resolve(engine, pins):
        raise ValueError('Candidate cannot depend on itself')
    if _held(engine.state, task_id, sha):
        raise ValueError('Cannot reactivate a disputed/quarantined commit')
    leases = [(key, value) for key, value in engine.state.get('external_reservations', {}).items()
              if value.get('pull_claim') and value.get('status') in ACTIVE and task_id in value.get('task_ids', [])]
    if leases:
        lease = _claim(engine, evidence.get('claim_id'), evidence.get('claim_token'))
        if (len(leases) != 1 or leases[0][1] is not lease or lease.get('dependency_pins') != pins
                or lease.get('obligation_key') != obligation_key
                or node.get('state') != 'CLAIMED'):
            raise ValueError('Build changed its claimed dependencies')
    record = {'schema': 'proof-orchestrator/author-compiled/v1', 'task_id': task_id,
              'candidate_sha': sha, 'base_sha': base, 'sources': copy.deepcopy(sources),
              'build': copy.deepcopy(build), 'dependency_pins': copy.deepcopy(pins)}
    record['record_sha256'] = _json_digest(record)
    old = _records(engine.state, task_id, sha)
    if any(r.get('record_sha256') != record['record_sha256'] for r in old):
        raise ValueError('Existing commit/build record is immutable')
    record = copy.deepcopy(old[0]) if old else {**record, 'recorded_at': now()}
    node.setdefault('development_candidates', {}).setdefault(task_id, {})[sha] = record
    node.setdefault('development_heads', {})[task_id] = sha
    if obligation_key is not None:
        obligations = engine.state.setdefault('obligations', {})
        previous = obligations.get(obligation_key, {})
        # Do not downgrade an existing formal status for this exact candidate.
        status = previous.get('status') if (previous.get('task_id') == task_id
            and previous.get('candidate_sha') == sha and previous.get('status') in {'VERIFIED', 'MERGED'}) else 'AUTHOR_COMPILED'
        obligations[obligation_key] = {'task_id': task_id, 'candidate_sha': sha,
            'status': status, 'record_sha256': record['record_sha256'], 'updated_at': now()}
    if leases:
        release_claim(engine, evidence['claim_id'], evidence['claim_token'], 'Author compiled ' + sha)
        node.update(candidate_sha=sha, base_sha=base)
        transition(node, 'SUBMITTED', 'Author compilation recorded; milestone validation remains pending')
        node.pop('auto_unblock', None)
    engine.event('author_compiled', task=task_id, candidate_sha=sha, record_sha256=record['record_sha256'])
    return copy.deepcopy(record)


def quarantine(engine, task_id, candidate_sha, reason, disposition='QUARANTINED'):
    """Isolate this commit and recorded transitive consumers; retain Git/state."""
    _pin(task_id, candidate_sha)
    if not isinstance(reason, str) or not reason.strip() or disposition not in {'QUARANTINED', 'DISPUTED'}:
        raise ValueError('A concrete reason and supported disposition are required')
    lookup(engine.state, task_id)
    affected = {(task_id, candidate_sha)}
    while True:
        previous = set(affected)
        for node in _nodes(engine.state):
            for ident, records in node.get('development_candidates', {}).items():
                for sha, record in records.items():
                    if (any((p['task_id'], p['candidate_sha']) in affected for p in record['dependency_pins'])
                            or any(s in {value for _, value in affected}
                                   for s in record.get('build', {}).get('inherited_commits', []))):
                        affected.add((ident, sha))
            if node.get('state') in {'VERIFIED', 'MERGED'} and node.get('candidate_sha'):
                # A sealed acceptance already pins these direct dependency SHAs.
                # Read the receipt rather than today's potentially newer heads.
                from .core import _read_bound
                anchor = node.get('acceptance', {})
                if anchor:
                    try:
                        payload = _read_bound(anchor['path'], anchor['sha256'], engine.runtime / 'acceptances')
                    except (OSError, ValueError, KeyError, TypeError):
                        continue  # Already unusable as acceptance; do not stop isolating the defect.
                    if any((p['id'], p['candidate_sha']) in affected for p in payload.get('dependencies', [])):
                        affected.add((node['id'], node['candidate_sha']))
        if affected == previous:
            break
    for ident, sha in sorted(affected):
        lookup(engine.state, ident).setdefault('development_holds', {}).setdefault(ident, {})[sha] = {
            'disposition': disposition, 'reason': reason, 'origin': _pin(task_id, candidate_sha), 'at': now()}
    for result in engine.state.get('obligations', {}).values():
        if (result.get('task_id'), result.get('candidate_sha')) in affected:
            result.update(status=disposition, reason=reason, updated_at=now())
    for lease in list(engine.state.get('jobs', {}).values()) + list(engine.state.get('external_reservations', {}).values()):
        pins = lease.get('dependency_pins', lease.get('development_dependency_pins', []))
        if any((p['task_id'], p['candidate_sha']) in affected for p in pins):
            lease['development_blocked'] = {'origin': _pin(task_id, candidate_sha), 'reason': reason}
    result = [_pin(ident, sha) for ident, sha in sorted(affected)]
    engine.event('development_quarantine', affected=result, reason=reason, disposition=disposition)
    return result


def claim_next(engine, agent, worker_slot=None):
    """Pull one registered development task; no model, worktree prep or fake job.

    The returned external reservation is a real task/scope/slot lease. The caller
    must use these exact dependencies and explicitly release or submit its build.
    It is not an assertion that those commits were merged into the worktree.
    """
    if not engine.claiming_allowed() or not engine.worker_available(agent) or not engine.quota_ok(agent):
        return None
    jobs = list(engine.state.get('jobs', {}).values())
    leases = [v for v in engine.state.get('external_reservations', {}).values() if v.get('status') in ACTIVE]
    if len(jobs) + sum(bool(v.get('pull_claim')) for v in leases) >= engine.cfg['max_concurrency']:
        return None
    slots = worker_slots(engine.cfg, agent) if agent in engine.cfg.get('agents', {}) else {}
    for name, config in engine.cfg.get('pull_workers', {}).items():
        if config.get('owner') == agent:
            if name in slots or not all(isinstance(config.get(k), str) and config[k]
                                        for k in ('worktree', 'branch')):
                raise ValueError('Invalid or duplicate pull worker slot')
            slots[name] = config
    if worker_slot is not None and worker_slot not in slots:
        raise ValueError('Unconfigured worker slot')
    occupied = {v.get('worker_slot', v.get('agent')) for v in jobs + leases}
    slot = next((s for s in slots if s not in occupied and (worker_slot is None or s == worker_slot)
                 and not any(v.get('worktree', v.get('cwd')) == slots[s]['worktree'] for v in jobs + leases)), None)
    if slot is None:
        return None
    pool = list(engine.state['tasks'].values()) + [v for v in engine.state.get('external_reservations', {}).values()
            if not v.get('pull_claim') and v.get('id') and v['id'] not in engine.state['tasks']]
    for task in pool:
        task_state = task.get('state', task.get('status'))
        if (task.get('owner') != agent or task_state not in {'READY', 'BLOCKED'}
                or (task.get('worker_slot') is not None and task['worker_slot'] != slot)
                or (task.get('worktree') is not None
                    and Path(task['worktree']).resolve() != Path(slots[slot]['worktree']).resolve())
                or (task_state == 'BLOCKED' and not task.get('auto_unblock'))
                or not development_ready(engine, task) or not engine.task_dispatch_allowed(task)):
            continue
        if any(j.get('task') == task['id'] for j in jobs):
            continue
        if any(overlaps(task['allowed_paths'], engine.state['tasks'][j['task']]['allowed_paths']) for j in jobs):
            continue
        if any(task['id'] in v.get('task_ids', []) or overlaps(task['allowed_paths'], v.get('allowed_paths', [])) for v in leases):
            continue
        pins = dependency_pins(engine, task)
        key = 'development-pull-' + uuid.uuid4().hex
        lease = {'status': 'AWAITING_HANDOFF', 'pull_claim': True, 'task_ids': [task['id']],
                 'obligation_key': task.get('obligation_key'),
                 'allowed_paths': copy.deepcopy(task['allowed_paths']), 'owner': agent,
                 'worker_slot': slot, 'worktree': slots[slot]['worktree'],
                 'branch': slots[slot]['branch'], 'lease_token': uuid.uuid4().hex,
                 'dependency_pins': pins, 'claimed_at': now(), 'reason': 'Explicit development pull claim'}
        engine.state.setdefault('external_reservations', {})[key] = lease
        task['development_dependency_pins'] = copy.deepcopy(pins)
        task.setdefault('state', task_state)
        if task_state == 'BLOCKED':
            transition(task, 'READY', 'Exact development prerequisites available')
        transition(task, 'CLAIMED', 'Development pull claim ' + key)
        engine.event('development_claimed', task=task['id'], claim_id=key, worker_slot=slot)
        return {'claim_id': key, **copy.deepcopy(lease)}
    return None


def release_claim(engine, claim_id, token, reason):
    """Explicitly release a pull lease without implying proof acceptance."""
    lease = _claim(engine, claim_id, token)
    if not isinstance(reason, str) or not reason.strip():
        raise ValueError('Release needs a reason')
    lease.update(status='HANDED_OFF', released_at=now(), reason=reason)
    # A pull claim has no scheduler process that would perform these transitions.
    # Submission/build metadata remain distinct from the formal task lifecycle.
    task = lookup(engine.state, lease['task_ids'][0])
    if task and task.get('state') == 'CLAIMED':
        transition(task, 'BLOCKED', reason)
        task['auto_unblock'] = True
    engine.event('development_claim_released', claim_id=claim_id, reason=reason)
