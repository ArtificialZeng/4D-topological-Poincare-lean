#!/usr/bin/env python3
"""Lead tool: (re)write coord_lead/W2/A<n>/HANDOVER.md for the ten Antigravity helper lanes.

Run from anywhere; read-only except for the HANDOVER.md files. Run again whenever a lane's run ends:
the file always describes the state on disk at the time printed in its first line.
"""
import glob
import json
import os
import re
import time

P = '/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern'
W = P + '/coord_lead/W2'
LIBS = [P + '/.lake/build/lib/lean', P + '/Poincare4DModern/Accept/.direct',
        P + '/vendor/oai_smooth_sphere/.lake/build/lib/lean']

# what the lead has gated (recompiled environment, closure walk, three standard axioms) and what is next
GATED = {
    'A4': ['Accept/A4.lean: a4_refuted_prepared, a4_refuted_fineTorus (+2 support theorems) (15:10Z, closure 99,600); P1AWhitneyCompletionHyp_piece stays open'],
    'A2': ['Accept/A2.lean a2_refuted : not W2OneFourPlanHyp5D (14:54Z, closure 101,746)'],
    'A1': ['Accept/A1.lean: a1_fixedWallTrade_refuted, a1_leveledTrade_input_nonvacuous, a1_sameLevel_closed, a1_zigZag_obstruction (14:55Z, closure 103,032)'],
    'A5': ['Step 2 reduction bkkpr20Step2Obligation5D_v2_of_singleSlide_A5 (12:44Z)',
           'Accept/A5c.lean a5c_closed : BKKPR20Step2Obligation5D_v2 (13:57Z)',
           'Accept/A5d.lean a5d_closed : W2SingleCritToExactLevel5D_A5 + multi-core swap (14:15Z)'],
    'A6': ['Accept/A6.lean a6_closed = exists_euclidean_neck_blend_4d_A6 (13:10Z)'],
    'A8': ['Accept/A8.lean a8_closed, a8_closed_balanced, a8_nonvacuous (14:09Z)',
           'Accept/A8b.lean a8b_closed : A8ThreeLevelTowerFamilyProducer (+2 compositions, a8b_nonvacuous) (15:17Z, closure 106,680) — a CONDITIONAL producer: assumes A9 body stages and the chart extension A8SecondLayerFillChartExtension'],
    'A9': ['Final/MasterReductionV2.lean + vendor/layer_a2 (13:04Z)',
           'Final/Frontier_A9_V2.lean, 9 residuals (13:24Z) and 7 residuals (14:04Z)'],
}
NEXT = {
    'A1': 'Step 1B. Decision 14a: model of S1B\'s chamber obstruction (or proof it cannot occur on the prepared '
          'source), non-vacuity witness of the same-level input. NOT blocking a top-level item.',
    'A2': 'Step 1B. The reflected local FOUR move `exists d, W2WallTrappedTradeMove5D 4 d` '
          '(Outer/BKKPR20_Step1_W2TradeStatement5D.lean), SIGN/OBJECT to S1B\'s trade statement, old trade '
          'obstruction. BLOCKS Step 1B (trade half) unless S1B changes the trade statement.',
    'A3': 'Pillar A. `P1AStage4TorusAttachments_piece` (Core/BKKPR15_16Stage4PieceV3Handoff4D.lean:29) over '
          'P1A\'s strengthened certificate; Euclidean height-2 model + non-vacuity. BLOCKS the DET pillar A.',
    'A4': 'Pillar A. `P1AWhitneyCompletionHyp_piece` (Core/BKKPR15_16Stage4PieceV3Handoff4D.lean:126): proof '
          'and non-vacuity; A10\'s note on P1ARelativeCollarExcision (no retraction onto the boundary) must be '
          'answered first. BLOCKS the DET pillar A.',
    'A5': 'Step 1B. `Accept/A5e.lean a5e_closed : W2WallTrappedSameLevel5D_A1` — locally finite iteration of '
          'its own move (2); non-vacuity. BLOCKS Step 1B (same-level half).',
    'A6': 'Step 3. Non-vacuity witness `step3PreparedSmoothNeckWitness_nonvacuous` on a model with a '
          'hyperbolic pair (Accept/A6b.lean). Needed before Step 3 is credited CLOSED; does not block proving.',
    'A7': 'Step 3. `Step3FingerMoveProducer_A7` / the A7 part of `Step3SelectedA7RawNeckProducerResidual5D` '
          '(Outer/BKKPR20_Step3_A7_*). BLOCKS Step 3.',
    'A8': 'Pillar B. Decision 15 route (a): the SELECTED three-level family (G, V) with the pre-contraction '
          'transverse capped tori inside V = input of P1C; GO/NO-GO on chartability first (Accept/A8b.lean). '
          'BLOCKS the DET pillar B.',
    'A9': 'Pillar B item 5: the two body stages as `.uncapped` OAI stages (Accept/A9b.lean, '
          'OAIBodyStagesRealization_A9); and the frontier rebuilds (coord_lead/W2/A9/build_frontier.sh). '
          'BLOCKS the DET pillar B.',
    'A10': 'Attack round 2 on the open residuals (groups 1, 2, 4, 5, 6 not reported yet). Not blocking.',
}


def patterns(n):
    pats = [f'{P}/Poincare4DModern/**/*_{n}_*.lean', f'{P}/Poincare4DModern/Accept/{n}*.lean',
            f'{P}/vendor/oai_smooth_sphere/OAIBridge/{n}_*.lean']
    if n == 'A10':
        pats.append(f'{P}/Poincare4DModern/Final/Attack_A10_*.lean')
    if n == 'A9':
        pats.append(f'{P}/Poincare4DModern/Final/Frontier_A9_V2.lean')
        pats.append(f'{P}/Poincare4DModern/Final/MasterReductionV2.lean')
    return pats


def compiled(path):
    if '/vendor/oai_smooth_sphere/' in path:
        rel = os.path.relpath(path, P + '/vendor/oai_smooth_sphere')
    else:
        rel = os.path.relpath(path, P)
    rel = rel[:-5] + '.olean'
    best = None
    for lib in LIBS + [W + '/A9/.direct', P + '/vendor/layer_a2/.accept']:
        o = os.path.join(lib, rel)
        if os.path.exists(o):
            fresh = os.path.getmtime(o) >= os.path.getmtime(path)
            if fresh:
                return 'object fresh'
            best = 'object OLDER than source'
    return best or 'NO object'


def utc(ts):
    return time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime(ts))


for i in range(1, 11):
    n = f'A{i}'
    d = f'{W}/{n}'
    conv = ''
    try:
        head = open(f'{d}/events-PROMPT.jsonl', errors='replace').read(3000)
        m = re.search(r'"conversation_id":"([^"]+)"', head)
        conv = m.group(1) if m else ''
    except OSError:
        pass
    out = [f'# W2-{n} — handover (written by the lead\'s tool at {utc(time.time())})', '',
           'The Antigravity helper lanes are paused when their current run ends (LEAD decision 16): the service',
           'credits are used up until about 2026-12-07. The whole project is paused when the running sessions end',
           '(LEAD decision 18). Nothing here is deleted; everything can be resumed.', '',
           f'- Conversation id (resume the SAME conversation): `{conv}`',
           f'- Resume command: `coord_lead/tools/launch_agy.sh {n} <CONTINUE file> {conv}` (one lane at a time, 30 s apart)',
           f'- Brief and continuations: {", ".join(sorted(os.path.basename(x) for x in glob.glob(d + "/PROMPT.md") + glob.glob(d + "/CONTINUE*.md")))}',
           '']
    out.append('## Runs')
    for s in sorted(glob.glob(d + '/started-*.txt'), key=os.path.getmtime):
        stem = os.path.basename(s)[len('started-'):-4]
        exact = f'{d}/run-{stem}.txt'
        others = [x for x in glob.glob(f'{d}/run-{stem}.*.txt')]
        newer = [x for x in others if os.path.getmtime(x) >= os.path.getmtime(s)]
        if os.path.exists(exact):
            end = 'ended, ' + open(exact).read().strip()
        elif newer:
            end = '; '.join(f'ended ({os.path.basename(x)[len("run-" + stem) + 1:-4]}), {open(x).read().strip()}' for x in newer)
        else:
            end = 'STILL RUNNING at the time above'
        out.append(f'- {stem}: started {open(s).read().strip()} — {end}')
    out.append('')
    out.append('## Last reported status (the lane\'s own words, not gated)')
    try:
        out.append('`' + open(d + '/REPORT.md', errors='replace').readline().strip()[:400] + '`')
    except OSError:
        out.append('(no REPORT.md)')
    out.append('')
    out.append('## Gated by the lead')
    for g in GATED.get(n, ['nothing yet']):
        out.append(f'- {g}')
    out.append('')
    out.append('## Files of the lane (source kept as it stands; "NO object" = never compiled or work in progress)')
    files = sorted({f for pat in patterns(n) for f in glob.glob(pat, recursive=True)})
    for f in files:
        lines = sum(1 for _ in open(f, errors='replace'))
        out.append(f'- `{os.path.relpath(f, P)}` — {lines} lines, modified {utc(os.path.getmtime(f))}, {compiled(f)}')
    if not files:
        out.append('- none')
    out.append('')
    out.append('## Next step when resumed (or for the lane that takes the piece over)')
    out.append(NEXT[n])
    out.append('')
    out.append('Detailed state: `REPORT.md` in this directory, the lane\'s entries in `coord_lead/W2/INTERFACE_NOTES.md`,')
    out.append('build logs here. A lane that takes a piece over writes its own files (its own suffix) and imports these.')
    open(d + '/HANDOVER.md', 'w').write('\n'.join(out) + '\n')
    print(n, 'files', len(files), 'conv', conv[:8])
