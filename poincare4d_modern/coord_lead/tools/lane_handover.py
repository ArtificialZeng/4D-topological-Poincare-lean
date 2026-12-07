#!/usr/bin/env python3
"""Lead tool: (re)write coord_lead/W2/<TASK>/HANDOVER.md and FILES.tsv for the Codex lanes of wave W2
(S1B, S2, S3, P1A, P1B, P1C, FR). Same format as agy_handover.py (the Antigravity lanes A1-A10).

Read-only except for HANDOVER.md / FILES.tsv. Run again whenever a lane's run ends: the files describe the state on
disk at the time printed in the first line. Prints a one-line summary per lane; with the argument `--table` it also
prints a markdown table of all lanes (Codex and Antigravity) for the checkpoint.
"""
import glob
import os
import re
import sys
import time

P = '/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern'
W = P + '/coord_lead/W2'
LIBS = [P + '/.lake/build/lib/lean', P + '/Poincare4DModern/Accept/.direct', W + '/FR/.direct', W + '/A9/.direct',
        P + '/vendor/oai_smooth_sphere/.lake/build/lib/lean']
WAVE_START = time.mktime(time.strptime('2026-12-05 10:30', '%Y-%m-%d %H:%M')) - time.timezone  # 10:30Z
HELPER = re.compile(r'_A\d+_|_A\d+\.lean$|/A\d+[a-z]?\.lean$|FAB\d|Attack_A10|Frontier_A9')

LANES = {
    'S1B': dict(what='Step 1B of the proper h-cobordism layer: `BKKPR20Step1BObligation5D_v2`',
                pats=['Poincare4DModern/Outer/BKKPR20_Step1_*.lean', 'Poincare4DModern/Accept/S1B.lean']),
    'S2': dict(what='Step 2: `BKKPR20Step2Obligation5D_v2` (CLOSED, lane retired by decision 12)',
               pats=['Poincare4DModern/Outer/BKKPR20_Step2_*.lean', 'Poincare4DModern/Accept/S2.lean']),
    'S3': dict(what='Step 3: `BKKPR20Step3Obligation5D_preparedSmoothNecks`',
               pats=['Poincare4DModern/Outer/BKKPR20_Step3_*.lean', 'Poincare4DModern/Accept/S3.lean']),
    'P1A': dict(what='Disc embedding, pillar A: `hP1A_v3` (immersed discs to a height-two piece with caps)',
                pats=['Poincare4DModern/Core/BKKPR15_16*.lean', 'Poincare4DModern/Accept/P1A.lean']),
    'P1B': dict(what='Disc embedding, pillar B: `hP1B_v3` (piece to an OpenAI four-level tower to a flat disc); '
                     'owns the pillar interface V3 and `Accept/DET.lean`',
                pats=['Poincare4DModern/Core/OAI*.lean', 'Poincare4DModern/Core/TwoScaleProp16InterfaceV3*.lean',
                      'Poincare4DModern/Accept/P1B.lean', 'Poincare4DModern/Accept/DET.lean',
                      'vendor/oai_smooth_sphere/OAIBridge/*.lean'], excl=re.compile(r'OAI_P1C_')),
    'P1C': dict(what='Pillar B item 4: the second layer of discs of the tower (level 4)',
                pats=['Poincare4DModern/Core/OAI_P1C_*.lean', 'Poincare4DModern/Accept/P1C.lean']),
    'FR': dict(what='One-shot task: keep the machine-checked frontier theorem current',
               pats=['Poincare4DModern/Final/Frontier_FR.lean']),
}

# what the lead has gated (own run: recompiled environment, closure walk, three standard axioms, no sorryAx)
GATED = {
    'S1B': ['13:45Z zero/five discharge (two old plan hypotheses left) — closure 102,409',
            '14:21Z repaired consumer `step1B_closed : W2WallTrappedOneFourTrade5D → W2WallTrappedSameLevel5D_A1 → '
            'BKKPR20Step1BObligation5D_v2` and `w2_wallTrappedOneFourTrade_of_moves` — 102,450',
            '14:39Z `Accept/S1B.lean step1B_closed : W2PreparedLeveledTrade5D → BKKPR20Step1BObligation5D_v2` — 102,578'],
    'S2': ['13:57Z `Accept/S2.lean step2_closed : BKKPR20Step2Obligation5D_v2` (no hypotheses) — 102,718; '
           'independent second proof `Accept/A5c.lean` — 102,660'],
    'S3': ['in the joint environment of 13:57Z (S2 + A5c + S1B + S3, 349 modules, 110,981): '
           '`Accept/S3.lean step3_closed : Step3SelectedA7RawNeckProducerResidual5D → '
           'BKKPR20Step3Obligation5D_preparedSmoothNecks`'],
    'P1A': ['only through the frontier theorem of 14:04Z (`Accept/P1A.lean` as it stood then: Casson hypothesis '
            '`P1ACassonPreparedActualCancellationHyp`); the current hypothesis list is gated by the FR frontier, see '
            'FRONTIER.md'],
    'P1B': ['only through the frontier theorem of 14:04Z (`Accept/P1B.lean` as it stood then: ONE hypothesis '
            '`P1BPreparedGeometricTowerAssemblyV3`); the current two-hypothesis list is gated by the FR frontier, see '
            'FRONTIER.md'],
    'P1C': ['14:39Z `Accept/P1C.lean p1c_closed : P1CPreparedSecondLayerSeparated` (selected consumer; '
            '`p1c_preparedRootTorusGeometry_nonvacuous` in the same environment) — 80,492'],
    'FR': ['see coord_lead/W2/FRONTIER.md and the checkpoint'],
}
NEXT = {
    'S1B': 'Prove `W2PreparedLeveledTrade5D` (Outer/BKKPR20_Step1_W2TradeLeveledStatement5D.lean): the 1-/4-handle '
           'trade on a same-leveled cap-free source, output need not keep the fixed walls. Before credit: a compiled '
           'non-vacuity witness of its INPUT (decision 17 item 5). The fixed-wall trade is withdrawn (false by the '
           'counter-model in REPORT.md; the unconditional compiled negation is not finished — optional).',
    'S2': 'Nothing. Files frozen.',
    'S3': 'Prove `Step3SelectedA7RawNeckProducerResidual5D`; A7 (finger-move producer) and A6 (neck model, '
          'non-vacuity witness `Accept/A6b.lean`) feed it; FAB3 claimed the aligned-partner pushoff cancellation.',
    'P1A': 'Three residuals: `P1ACassonSequentialPendingHyp` (FAB1 claimed the stationary F branch push), '
           '`P1AWhitneyCompletionHyp_piece` (A4), `P1AStage4TorusAttachments_piece` (A3; P1A\'s transition-band repair '
           'of 14:34Z). Decision 17 item 2: additive certificate retaining the pre-contraction torus.',
    'P1B': 'Two residuals: `P1BHeight2CoreCapSeparationV3` (own), `P1BSeparatedGeometricTowerAssemblyV3` (consumes '
           'A9 body stages, A8 three-level family, P1C second layer, FAB2 assembly).',
    'P1C': 'The producer: an inhabitant of `P1CPreparedRootTorusGeometry G` for the actual three-level family '
           '(current name of the gap: `P1CSelectedCrossingMeridianFills`). The unlaunched brief `CONTINUE1.md` is the '
           'lead\'s answer to its question (decision 17) and is the text to resume with.',
    'FR': 'Relaunch by hand (`launch.sh codex FR PROMPT.md <thread>`) whenever acceptance hypothesis lists change.',
}


def utc(ts):
    return time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime(ts))


def compiled(path):
    if '/vendor/oai_smooth_sphere/' in path:
        rel = os.path.relpath(path, P + '/vendor/oai_smooth_sphere')
    else:
        rel = os.path.relpath(path, P)
    rel = rel[:-5] + '.olean'
    best = None
    for lib in LIBS:
        o = os.path.join(lib, rel)
        if os.path.exists(o):
            if os.path.getmtime(o) >= os.path.getmtime(path):
                return 'object fresh'
            best = 'object OLDER than source'
    return best or 'NO object'


def runs(d):
    out, running = [], False
    for s in sorted(glob.glob(d + '/started-*.txt'), key=os.path.getmtime):
        stem = os.path.basename(s)[len('started-'):-4]
        exact = f'{d}/run-{stem}.txt'
        newer = [x for x in glob.glob(f'{d}/run-{stem}.*.txt') if os.path.getmtime(x) >= os.path.getmtime(s)]
        if os.path.exists(exact):
            end = 'ended, ' + open(exact).read().strip()
        elif newer:
            end = '; '.join(f'ended ({os.path.basename(x)[len("run-" + stem) + 1:-4]}), {open(x).read().strip()}'
                            for x in newer)
        else:
            end = 'STILL RUNNING at the time above'
        out.append((stem, open(s).read().strip(), end))
    if out:
        running = out[-1][2].startswith('STILL')
    return out, running


def ident(d, key):
    try:
        head = open(f'{d}/events-PROMPT.jsonl', errors='replace').read(6000)
        m = re.search(r'"%s":"([^"]+)"' % key, head)
        return m.group(1) if m else ''
    except OSError:
        return ''


def first_line(d):
    try:
        return open(d + '/REPORT.md', errors='replace').readline().strip()
    except OSError:
        return '(no REPORT.md)'


table = []
for n, L in LANES.items():
    d = f'{W}/{n}'
    thread = ident(d, 'thread_id')
    rs, running = runs(d)
    files = sorted({f for pat in L['pats'] for f in glob.glob(f'{P}/{pat}')
                    if not HELPER.search(f) and not (L.get('excl') and L['excl'].search(f))})
    rows = [(os.path.relpath(f, P), sum(1 for _ in open(f, errors='replace')), os.path.getmtime(f), compiled(f))
            for f in files]
    wave = [r for r in rows if r[2] >= WAVE_START]
    notfresh = [r for r in wave if r[3] != 'object fresh']
    with open(d + '/FILES.tsv', 'w') as fh:
        fh.write('file\tlines\tmodified\tobject\twritten_in_wave2\n')
        for r in rows:
            fh.write(f'{r[0]}\t{r[1]}\t{utc(r[2])}\t{r[3]}\t{"yes" if r[2] >= WAVE_START else "no"}\n')
    briefs = sorted(os.path.basename(x) for x in glob.glob(d + '/PROMPT.md') + glob.glob(d + '/CONTINUE*.md'))
    launched = {s for s, _, _ in rs}
    unlaunched = [b for b in briefs if b[:-3] not in launched]
    out = [f'# W2-{n} — handover (written by the lead\'s tool at {utc(time.time())})', '',
           f'Lane: Codex CLI (`codex exec --yolo -m gpt-6.2-sol`, reasoning effort "ultra"). {L["what"]}.',
           'The project is paused when the running sessions end (LEAD decision 18). Nothing is deleted; the lane can',
           'be resumed in the same thread.', '',
           f'- Thread id (resume the SAME thread): `{thread}`',
           f'- Resume command: `coord_lead/tools/launch.sh codex {n} <CONTINUE file> {thread}` '
           '(the prompt file is piped at launch; write it before launching)',
           f'- Brief and continuations: {", ".join(briefs)}',
           f'- Written by the lead but NOT launched: {", ".join(unlaunched) if unlaunched else "none"}', '',
           '## Runs']
    for stem, st, end in rs:
        out.append(f'- {stem}: started {st} — {end}')
    out += ['', '## Last reported status (the lane\'s own words, not gated)', '`' + first_line(d)[:400] + '`', '',
            '## Gated by the lead']
    out += [f'- {g}' for g in GATED.get(n, ['nothing yet'])]
    out += ['', f'## Files of the lane ({len(rows)} matching files, {len(wave)} written or changed in wave 2; '
                f'full list with line counts and object state: `FILES.tsv` here)',
            f'Files of wave 2 WITHOUT a fresh compiled object ({len(notfresh)}) — work in progress or never built; '
            'do not import them before building:']
    out += [f'- `{r[0]}` — {r[1]} lines, modified {utc(r[2])}, {r[3]}' for r in notfresh] or ['- none']
    out += ['', '## Next step when resumed (or for the lane that takes the piece over)', NEXT[n], '',
            'Detailed state: `REPORT.md` in this directory (written by the lane), its entries in',
            '`coord_lead/W2/INTERFACE_NOTES.md`, build logs here. Statements are compared by the lead\'s gate, not by',
            'the lane\'s report.']
    open(d + '/HANDOVER.md', 'w').write('\n'.join(out) + '\n')
    print(n, 'files', len(rows), 'wave2', len(wave), 'not fresh', len(notfresh), 'running' if running else 'ended')
    table.append((n, 'Codex CLI gpt-6.2-sol ultra', thread, 'RUNNING' if running else 'ended', first_line(d)[:110],
                  len(notfresh)))

if '--table' in sys.argv:
    for i in range(1, 11):
        n = f'A{i}'
        d = f'{W}/{n}'
        rs, running = runs(d)
        nf = 0
        try:
            nf = sum(1 for l in open(d + '/HANDOVER.md') if l.startswith('- `') and 'object fresh' not in l)
        except OSError:
            pass
        table.append((n, 'agy gemini-4-neon-xhigh', ident(d, 'conversation_id'), 'RUNNING' if running else 'ended',
                      first_line(d)[:110], nf))
    print()
    print('| lane | tool / model | thread or conversation id | run | last status line (lane\'s words) | files without fresh object |')
    print('| --- | --- | --- | --- | --- | --- |')
    for r in table:
        print(f'| {r[0]} | {r[1]} | `{r[2]}` | {r[3]} | {r[4].replace("|", "/")} | {r[5]} |')
