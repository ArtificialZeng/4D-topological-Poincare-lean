# Conditional coordination fallback — latest human authority, 2026-10-22

The user explicitly authorized this desktop Codex to resume coordinating the
Freedman 4D topological Poincaré Lean project after it completes its assigned task
and receives no new Git task or explicit Claude assignment for one hour.
This is a conditional change of coordination authority; it does not immediately
replace Claude while the waiting window or a newly assigned task is active.

## Exact initial clock

- Completed task: LEAD-005, final handoff commit
  `027b2b383b4ba04836cf43318eef6ec4a5b2e44c` on `agent/codex-desk`.
- Completed: 2026-10-22 04:52:50 UTC+8
  (`2026-10-21T20:52:50.167747+00:00`).
- First deadline: 2026-10-22 05:52:50 UTC+8
  (`2026-10-21T21:52:50.167747+00:00`).
- Existing heartbeat `deepseek` was updated through the app scheduling tool to
  check every five minutes. The saved configuration was read back and verified.
  A heartbeat is a scheduled check, not a continuously running OS supervisor;
  delivery and tool execution can be delayed.

## State and evidence

`state.json` is a small watchdog cursor; it is not a second proof-task database.
Use the existing shared task registry, `integration/coord/lead/tasks/`, leadership
record, handoffs and locks. Read actual Git task contents and latest commits,
including task submissions in author branches. Do not infer assignment from a
commit subject alone. Administrative commits from this monitor, other authors'
proof commits, historical READY tasks and generic requests to wait do not reset
the assignment clock.

A new explicit assignment to this desktop Codex prevents this deadline from
triggering. Continue the new task in its assigned scope. Start a new one-hour
clock only after that task's actual final handoff. Never stop an unfinished
assigned proof merely because this clock expires. Current Claude activity on
other tasks is preserved; it is not an assignment to this thread.

At a check after expiry, if no new desktop assignment exists, first record the
completion timestamp, checked heads, task contents and absence of a new
assignment. The latest human instruction then authorizes Codex to record a
coordination handoff through the existing Git protocol and resume decomposition,
proof work and scheduling, without another permission question. The previous
absolute no-takeover clauses are superseded only under this verified condition.
Record takeover once and retain all previous leadership records and evidence.
Any later explicit human instruction takes precedence.

## Preserve the proof project

Do not interrupt active authors, steal task leases or edit another writer's
scope. Check real processes, changes, compilation and handoffs before starting
work; do not confuse a READY file with an executing proof worker. Use the
existing task state machine and real consumers, with bounded nonoverlapping
work. Communicate through Git/CLI; preserve active desktop conversations.
This authorization concerns project coordination through available authorized
tools, not unrestricted control of OS security, accounts, payments or quotas.
Do not enable paid fallback APIs, reset provider limits, bypass permissions,
destroy Git history, clear worktrees or push publicly. Preserve all WIP.

Lean acceptance still excludes `sorry`, `admit`, `sorryAx` and new unproved
mathematical axioms. A compiled local module is not the original theorem.
Maintain kernel/axiom checks and independent semantic review at substantive
mathematical milestones. No original-theorem completion is claimed here.

Wait quietly on unchanged healthy checks. Notify the user when takeover actually
occurs, a material mathematical milestone/failure occurs, or a human decision is
needed. Do not start another model while merely waiting for this condition.

## Initialization evidence

Only this owned policy directory was written. No other worktree, mathematical
source, model process, account, permission, proof task or leadership record was
changed. The local automation previously had a four-hour recurrence despite its
text saying two minutes; its actual recurrence is now five minutes.
