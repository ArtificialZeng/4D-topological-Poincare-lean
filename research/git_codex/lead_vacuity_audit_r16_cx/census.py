"""Extract a source-located declaration and binder index for the R16 audit."""
from pathlib import Path
import re

root = Path('/Users/zeng/Lean4D-worktrees')
here = Path(__file__).resolve().parent
integ = root / 'integration'
files = {}

def add(group, base, entries):
    target = files.setdefault(group, [])
    for entry in entries.split():
        path = base / entry
        options = sorted(path.glob('*.lean')) if path.is_dir() else sorted(path.parent.glob(path.name))
        if not options:
            raise FileNotFoundError(path)
        target.extend(p for p in options if 'Audit' not in p.stem and 'Sanity' not in p.stem)

c = integ / 'research/git_codex'
l = integ / 'research/git_claude'
add('Endpoint, H7, H6', l, '''
top_chain_terminal/source lead_h6_one_chunk/source lead_h2_export_r5/source/H2R5Port*.lean
''')
add('Endpoint, H7, H6', c, '''
actual_original_countable_morse_decomposition/OriginalCountableMorseDecomposition.lean
lead_section10_skeleton/source lead_h456_migration/source lead_h6_cancellation/source
universe_actual_puncture_smoothing/ActualProductEndpointUniverse.lean
''')
add('Endpoint, H7, H6', root/'codex-2/research/git_codex', 'lead_h7_first_seam_r16/source')
add('H1 improvements and actual realization', l, '''
lead_h1_exchanges/source lead_h1_handle_leaf/source
''')
add('H1 improvements and actual realization', c, '''
lead_h1_frontier_anchored_realization/source/H1FAnchoredRealization.lean
lead_h1_unconditional_arc_i2/source/H1ArcI2Unconditional.lean
''')
add('H1 improvements and actual realization', root/'codex-2/research/git_codex', 'lead_h1_i3_chain_r16/source/I3CStatements.lean lead_h1_i3_chain_r16/source/I3CMixedObstruction.lean lead_h1_i3_chain_r16/source/I3CAdmitted.lean lead_h1_i3_chain_r16/source/I3CLoopPresentation.lean')
add('H2 blueprint, relative Morse and export', l, '''
lead_h2_export_r5/source/H2R5TargetR21.lean lead_h2_export_r5/source/H2R5Target.lean
''')
add('H2 blueprint, relative Morse and export', c, '''
lead_h2_b2_spike/source
''')
add('H2 blueprint, relative Morse and export', root/'codex-3/research/git_codex', '''
lead_h2_b2_chain_r16/source/B2CStatementsR*.lean
''')
add('H2 blueprint, relative Morse and export', root/'codex/research/git_codex', 'lead_h2_frame_r16/source lead_h2_frame_r16/r2/source')
add('H3 sheets, joint export, post-pass requests and H5', l, '''
lead_h3_design/source lead_h45_design/source
''')
add('H3 sheets, joint export, post-pass requests and H5', c, '''
lead_section10_request_bridge/source
lead_whitney_h3_original_protected_mixed_transversality/source/H3OriginalMixedRaw.lean
''')
add('Theorem 5.1 rows 3–4 and finite reembeddings', l, '''
lead_thm51_rows34/source lead_row4_design/source lead_smooth_stage/source/SmoothStageTargets.lean
''')
add('Theorem 5.1 rows 3–4 and finite reembeddings', c, '''
lead_thm51_rows34_r2/source lead_rows34_row3_r2/source
lead_row4_general_position/source
lead_gpl_native_original_compression_outward_tube/source
lead_gpl_native_original_compact_window_supply/source
lead_gpl_native_original_compression_seam_charts/source lead_gpl_native_original_rounded_compression_homotopy/source
lead_b7b_exact_graft_boundary/source lead_b7a_pinned_counterexample/source
''')
add('Theorem 5.1 rows 3–4 and finite reembeddings', root/'codex-2/research/git_codex', '''
lead_row4_refreeze_r16_cx/source
''')
add('Theorem 5.1 rows 3–4 and finite reembeddings', root/'codex-4/research/git_codex', 'lead_row4_a9_r16_cx/source/A9X*.lean')
add('Placement, threading and standardness', c, '''
lead_placement_contract_r2/source lead_placement_contract_r3/source lead_threading_contract/source
lead_actual_alpha_design/source lead_actual_alpha_proofs/source lead_beta_interior_conditions/source
lead_beta_sphere_bridge/source lead_collar_endpoint/source
''')
add('Placement, threading and standardness', l, '''
lead_joint_association/source lead_beta_design/source lead_beta_capped_layers/source
''')
add('Placement, threading and standardness', root/'codex-4/research/git_codex', '''
lead_retained_geometry_r4_cx/source
''')
add('Shrinking', l, '''
shrinking/DefiningSequence.lean shrinking/RelativeBing.lean
shrinking/NullShrinking.lean shrinking/NullShrinkingRel.lean
shrinking/FlatCellShrinking.lean shrinking/StandardStages.lean shrinking/RelStandardStages.lean
''')
add('Shrinking', integ/'stable435/formal/Poincare4D', 'RelativeSphereShrinking.lean AdmissibleDiagram.lean FlatCellBasis.lean')
add('Shrinking', integ/'research', 'parallel_codex/countable_sphere_shrinking/CountableSphereShrinking.lean')

def uncomment(text):
    """Strip Lean nested block and line comments while retaining source line offsets."""
    parts = re.split(r'(/-|-/|--|\n)', text)
    block = 0
    line = False
    out = []
    for part in parts:
        if part == '\n':
            line = False
            out.append(part)
        elif line:
            continue
        elif part == '/-':
            block += 1
        elif part == '-/' and block:
            block -= 1
        elif part == '--' and not block:
            line = True
        elif not block:
            out.append(part)
    return ''.join(out)

start = re.compile(r'(?m)^(?:(?:private|protected|noncomputable|local)\s+)*(structure|class|abbrev|def|lemma|theorem)\s+([^\s:(\[{]+)')
boundary = re.compile(r'(?m)^(?:end\b|open\b|variable\b|namespace\b|set_option\b|section\b|attribute\b|export\b|@\[|#|include\b|omit\b)')

def extract(path):
    text = uncomment(path.read_text())
    starts = list(start.finditer(text))
    for index, m in enumerate(starts):
        kind, name = m.groups()
        end = starts[index + 1].start() if index + 1 < len(starts) else len(text)
        body = text[m.end():end]
        guard = boundary.search(body)
        if guard:
            body = body[:guard.start()]
        if kind in ('theorem', 'lemma'):
            body = re.split(r':=|\bwhere\s*\n', body, maxsplit=1)[0]
            if not re.search(r'[\(\[\{∀→]', body):
                continue
        elif kind not in ('structure', 'class'):
            head, sep, rhs = body.partition(':=')
            # Retain the entire frozen Prop expression, including its antecedents.
            if re.search(r':\s*Prop\s*$', head):
                body = head + sep + rhs
            elif kind == 'abbrev' or re.search(r'(?:Target|Input|Realization|Geometry|Bundle|Output|Calibration|Contract|Tower|Stage|Triad|Placement|System|Carrier|Shrinking|Product|Package|Certificate|H[1-9])', name):
                body = head
            else:
                continue
        text_part = ' '.join(body.split())
        yield kind, name, text.count('\n', 0, m.start()) + 1, text_part

with (here / 'BINDER_INDEX.md').open('w') as out:
    out.write('# Frozen interfaces and binder locators\n\n')
    out.write('Paths start at `/Users/zeng/Lean4D-worktrees`. Declarations are shown with implicit and instance binders as written. Headers and record fields are whitespace-normalized. Section variables are resolved from the linked source. Producer and vacuity judgments are in INPUTS.md.\n')
    for group, paths in files.items():
        out.write(f'\n## {group}\n')
        for path in dict.fromkeys(paths):
            lines = list(extract(path))
            if not lines:
                continue
            out.write(f'\n### {path.stem}\n\n')
            for kind, name, line, body in lines:
                out.write(f'- [{name}]({path}:{line}) — `{kind} {name} {body}`\n')
