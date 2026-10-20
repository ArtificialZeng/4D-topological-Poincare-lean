"""Recreate a local symlink union of already validated reference objects.
No source edits, compilation, network calls or replacement of existing entries.
"""
from pathlib import Path
import json, os
p = Path(__file__).resolve().parent
roots = [Path(x) for x in json.loads((p / 'REFERENCE_UNION.json').read_text())['priority']]
if not all(x.is_dir() for x in roots):
    raise SystemExit('A frozen dependency object directory is unavailable')
union = p / 'dependency_objects' / 'DifferentialGeometry'
union.mkdir(parents=True, exist_ok=True)
def merge(dst, srcs):
    names = {n for s in srcs for n in os.listdir(s)}
    for n in sorted(names):
        choices = [s / n for s in srcs if (s / n).exists()]
        out = dst / n
        if all(x.is_dir() for x in choices) and len(choices) > 1:
            if out.is_symlink():
                raise SystemExit('Refusing to replace existing directory symlink: ' + str(out))
            out.mkdir(exist_ok=True)
            merge(out, choices)
        elif out.exists() or out.is_symlink():
            if not out.is_symlink() or os.readlink(out) != str(choices[0]):
                raise SystemExit('Refusing to replace existing dependency entry: ' + str(out))
        else:
            out.symlink_to(choices[0], target_is_directory=choices[0].is_dir())
merge(union, roots)
for rel in ['Topology/VanKampen/CellAttachmentFundamentalGroup.olean',
            'Topology/Morse/Rearrangement/MonotoneShift.olean']:
    if not (union / rel).is_file():
        raise SystemExit('Required previously compiled object absent: ' + rel)
print('Existing-object reference union ready; no reference compiled or source changed.')
