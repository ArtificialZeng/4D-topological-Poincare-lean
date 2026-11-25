#!/usr/bin/env python3
"""Lead tool: one-screen status of running or finished agy runs, with a boundary check read from the event stream.
usage: r17_status.py <task>:<stem>:<scope abs path> ...
For each run: model, start, state, steps, tool counts; BOUNDARY findings = tool names outside the allowed set, file
writes whose target is outside the scope, shell commands with a state-changing git verb or a whole-worktree scan."""
import json, pathlib, re, sys, datetime
D = pathlib.Path('/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch')
ALLOWED = {'run_command', 'command_status', 'send_command_input', 'view_file', 'write_to_file', 'replace_file_content',
           'multi_replace_file_content', 'sed_file', 'grep_search', 'find_by_name', 'list_dir', 'wait', 'wait_5_seconds',
           'finish', 'manage_task', 'read_file', 'write_file', 'edit_file', 'schedule',   # schedule = in-session timed wake-up
           'update_steps'}   # update_steps = the Carbon agent's own step list (round 18); it touches nothing outside the session
WRITERS = {'write_to_file', 'write_file', 'edit_file', 'replace_file_content', 'multi_replace_file_content', 'sed_file'}
GIT_BAD = re.compile(r'\bgit\b[^|;&\n]*\b(add|commit|checkout|switch|reset|restore|stash|clean|rebase|merge|push|pull|fetch|worktree\s+add|branch\s+-[dDmM]|tag)\b')
SCAN_BAD = re.compile(r'\b(find|grep\s+-[a-zA-Z]*r[a-zA-Z]*|rg|ls\s+-[a-zA-Z]*R)\b[^|;&\n]*\s/Users/zeng/Lean4D-worktrees(/[a-z0-9-]+)?/?(\s|$)')
RM_BAD = re.compile(r'\brm\s+-[a-zA-Z]*r|\bsudo\b|\bkill(all)?\b|\bpkill\b|\bcurl\b|\bwget\b|\bpip\s+install|\bbrew\b')
now = datetime.datetime.now(datetime.timezone.utc).replace(tzinfo=None)
for arg in sys.argv[1:]:
    task, stem, scope = arg.split(':', 2)
    d = D / task; ev = d / f'events-{stem}.jsonl'
    started = (d / f'started-{stem}.txt').read_text().strip() if (d / f'started-{stem}.txt').exists() else '?'
    run = (d / f'run-{stem}.txt').read_text().strip() if (d / f'run-{stem}.txt').exists() else 'RUNNING'
    model = conv = ''; steps = 0; tools = {}; findings = []; status = ''
    if ev.exists():
        for line in ev.open(errors='replace'):
            try: e = json.loads(line)
            except Exception: continue
            if e.get('event') == 'init': model = e['init'].get('model', ''); conv = e.get('conversation_id', '')
            elif e.get('event') == 'result': status = str(e['result'].get('status'))
            u = e.get('step_update') or {}
            steps = max(steps, u.get('step_index', 0))
            if u.get('step_type') == 'tool' and u.get('state') == 'DONE':
                n = u.get('tool_name', '?'); tools[n] = tools.get(n, 0) + 1
                p = (u.get('tool_info') or {}).get('parameters') or {}
                if n not in ALLOWED: findings.append(f'tool {n}')
                if n in WRITERS:
                    tgt = str(p.get('TargetFile') or p.get('AbsolutePath') or p.get('File') or p.get('Path') or '')
                    if tgt and not tgt.startswith(scope): findings.append(f'write outside scope: {tgt[-90:]}')
                if n == 'run_command':
                    c = str(p.get('CommandLine', ''))
                    for rx, lab in ((GIT_BAD, 'git'), (SCAN_BAD, 'scan'), (RM_BAD, 'cmd')):
                        m = rx.search(c)
                        if m: findings.append(f'{lab}: {c[max(0, m.start() - 20):m.start() + 100]!r}')
    try: mins = int((now - datetime.datetime.strptime(started, '%Y-%m-%dT%H:%M:%SZ')).total_seconds() // 60)
    except Exception: mins = -1
    sp = pathlib.Path(scope)
    src = len(list((sp / 'source').glob('*.lean'))) if (sp / 'source').exists() else 0
    rec = {}
    for r in sorted((sp / 'build').glob('*.json')) if (sp / 'build').exists() else []:
        try: j = json.loads(r.read_text()); rec[j['module']] = j['exit_code']
        except Exception: pass
    prog = ''
    if (sp / 'PROGRESS.md').exists():
        ls = [l for l in (sp / 'PROGRESS.md').read_text(errors='replace').splitlines() if l.strip()]
        prog = ls[-1][:150] if ls else ''
    print(f'== {task} [{model}] started {started} ({mins} min) {run} {status} steps={steps} conv={conv}')
    print('   tools: ' + ', '.join(f'{k}={v}' for k, v in sorted(tools.items(), key=lambda kv: -kv[1])))
    print(f'   scope: source={src} officially built ok={sum(1 for v in rec.values() if v == 0)} failing={sum(1 for v in rec.values() if v != 0)}; last progress: {prog}')
    seen = []
    for f in findings:
        if f not in seen: seen.append(f)
    print('   BOUNDARY: ' + ('clean' if not seen else f'{len(seen)} finding(s)'))
    for f in seen[:6]: print('     - ' + f)
