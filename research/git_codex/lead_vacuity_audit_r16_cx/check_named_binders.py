"""Cross-check type names in frozen source telescopes against INPUTS.md."""
from pathlib import Path
import re

here = Path(__file__).resolve().parent
line_pattern = re.compile(r'- \[([^]]+)\]\((.+):(\d+)\) — `(\w+) (.*)`$')
heads = re.compile(r'[:→]\s*(?:¬\s*)?([A-Za-z][\w.]*)')
indexed = {}
declarations = []
for line in (here/'BINDER_INDEX.md').read_text().splitlines():
    match = line_pattern.match(line)
    if match:
        name, path, number, kind, body = match.groups()
        declarations.append((name,path,number,kind,body))
        if kind in ('structure','class','def','abbrev'):
            indexed.setdefault(name, []).append((path,number))
recorded = {
    name for line in (here/'input_status.tsv').read_text().splitlines()
    if not line.startswith('# ') for token in line.split('|')[0].split()
    for name in (token, token.split('.')[-1])
}
used = {}
scope_markers = (
    'Target', 'Statements', 'H456H', 'H456Gate', 'OriginalCountableMorse',
    'OneChunk', 'PlacementGeometry', 'JointAssociation', 'JointMeeting',
    'ActualBeta', 'RelativeSphereShrinking', 'DefiningSequence', 'NullShrinking',
)
for name,path,number,kind,body in declarations:
    if not any(marker in Path(path).stem for marker in scope_markers):
        continue
    text = body if kind != 'structure' else body.split('where')[0]
    for head in heads.findall(text):
        short = head.split('.')[-1]
        if short in indexed and short != name and short not in recorded:
            used.setdefault(short, (path,number,name))
for name,(path,number,consumer) in sorted(used.items()):
    defin,lineno = indexed[name][0]
    print(f'{name}|{Path(defin).stem}:{lineno}|{Path(path).stem}:{number} {consumer}')
