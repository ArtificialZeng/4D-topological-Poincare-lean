#!/usr/bin/env python3
"""Find and inspect the missing import closure without running Lean."""
import hashlib
import json
import re
from datetime import datetime, timezone
from pathlib import Path

SCOPE = Path(__file__).resolve().parents[2]
LIBRARY = (Path('/Users/zeng/.codex/.chatgpt-projects')
           / 'g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry')
BASE = SCOPE / 'environment/environment.json'
ROOT = 'DifferentialGeometry.Topology.LocalDegree.ChartParity'
WORDS = re.compile(r'\b(?:sorryAx|sorry|admit|axiom|unsafe|partial|implemented_by|native_decide|termination_by)\b')
IMPORT = re.compile(r'^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+(.+)', re.M)
DECL = re.compile(r'^\s*(?:(?:private|protected|noncomputable|public|local|scoped)\s+)*'
                  r'(theorem|lemma|def|abbrev|instance|example|axiom|opaque|unsafe|partial)\b')


def mask_comments_strings(source):
    """Preserve positions, including lines in nested Lean block comments."""
    output = list(source)
    at, depth, mode = 0, 0, None
    while at < len(source):
        char = source[at]
        pair = source[at:at + 2]
        if depth:
            if pair in ('/-', '-/'):
                depth += 1 if pair == '/-' else -1
                output[at:at + 2] = '  '
                at += 2
                continue
        elif mode == 'line':
            if char == '\n':
                mode = None
        elif mode == 'string':
            if char == '\\' and at + 1 < len(source):
                output[at] = ' '
                if source[at + 1] != '\n':
                    output[at + 1] = ' '
                at += 2
                continue
            if char == '"':
                output[at] = ' '
                mode = None
                at += 1
                continue
        elif pair in ('/-', '--'):
            if pair == '/-':
                depth = 1
            else:
                mode = 'line'
            output[at:at + 2] = '  '
            at += 2
            continue
        elif char == '"':
            mode = 'string'
        if (depth or mode) and char != '\n':
            output[at] = ' '
        at += 1
    if depth or mode == 'string':
        raise ValueError('unterminated block comment or string')
    return ''.join(output)


def imports(source_code):
    result = []
    for match in IMPORT.finditer(source_code):
        names = match[1].strip().split()
        for name in names:
            if name == 'all':
                continue
            if not re.fullmatch(r'[\w.]+', name):
                raise ValueError(f'unrecognized import syntax: {match[0]}')
            result.append(name)
    return result


def main():
    environment = json.loads(BASE.read_text())
    objects = [Path(path) for path in environment['LEAN_PATH'].split(':')]
    source_roots = [LIBRARY, *sorted((LIBRARY / '.lake/packages').iterdir())]
    modules, existing = {}, {}
    unresolved, active = set(), set()
    sequence = []

    def visit(module):
        if module in active:
            raise ValueError(f'cyclic import at {module}')
        if module in modules or module in existing or module in unresolved:
            return
        relative = Path(*module.split('.'))
        for directory in objects:
            obj = directory / relative.with_suffix('.olean')
            if obj.is_file():
                existing[module] = str(obj)
                return
        source_path = next(
            (s / relative.with_suffix('.lean') for s in source_roots
             if (s / relative.with_suffix('.lean')).is_file()), None)
        if source_path is None:
            unresolved.add(module)
            return

        source = source_path.read_text()
        code = mask_comments_strings(source)
        needs = imports(code)
        active.add(module)
        for dep in needs:
            visit(dep)
        active.remove(module)

        raw_lines, code_lines = source.splitlines(), code.splitlines()
        in_code, prose, declaration = [], [], None
        assert len(raw_lines) == len(code_lines)
        for number, (raw, clean) in enumerate(zip(raw_lines, code_lines), 1):
            if DECL.match(clean):
                declaration = f'{number}: {raw.strip()}'
            for match in WORDS.finditer(raw):
                entry = {'line': number, 'word': match[0], 'text': raw.strip(),
                         'declaration': declaration}
                if match[0] == clean[match.start():match.end()]:
                    in_code.append(entry)
                else:
                    prose.append(entry)
        modules[module] = {
            'path': str(source_path), 'lines': len(raw_lines), 'imports': needs,
            'sha256': hashlib.sha256(source_path.read_bytes()).hexdigest(),
            'matches_in_code': in_code, 'matches_in_prose': prose,
        }
        sequence.append(module)

    visit(ROOT)
    manifest = {
        'root': ROOT, 'library': str(LIBRARY), 'base_path': environment['LEAN_PATH'],
        'lean': environment['lean'], 'modules': modules, 'order': sequence,
        'already_present': existing, 'unresolved': sorted(unresolved),
        'utc': datetime.now(timezone.utc).isoformat(),
    }
    result = SCOPE / 'dev/staging/manifest.json'
    result.write_text(json.dumps(manifest, indent=2, ensure_ascii=False) + '\n')
    matches = sum(len(v['matches_in_code']) for v in modules.values())
    prose = sum(len(v['matches_in_prose']) for v in modules.values())
    print(f'{len(modules)} modules, {sum(x["lines"] for x in modules.values())} lines, '
          f'{len(unresolved)} unresolved modules, {matches} code matches, {prose} prose matches')
    for module in sorted(unresolved):
        print('UNRESOLVED', module)
    for name, data in modules.items():
        for match in data['matches_in_code']:
            print(f'{name}:{match["line"]}: {match["text"]}')
    return int(bool(matches or unresolved))


if __name__ == '__main__':
    raise SystemExit(main())
