#!/usr/bin/env python3
"""Read-only inspection using Lean 4.35's package-prefix search semantics."""
import hashlib
import json
import os
from pathlib import Path

ROOT = Path(__file__).resolve().parent
WORKTREES = Path('/Users/zeng/Lean4D-worktrees')
FAMILIES = {
    'ideal': 'codex-2/research/git_codex/lead_theorem81_final/environment/environment.json',
    'adapter': 'codex/research/git_codex/lead_ideal_adapter/environment/environment.json',
    'actual': 'codex-3/research/git_codex/lead_collar_endpoint/environment/environment.json',
    'terminal': 'claude/research/git_claude/top_chain_terminal/environment/environment.json',
}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def effective(config):
    builtin = Path(config['lean']).parent.parent / 'lib/lean'
    roots = list(dict.fromkeys(config['LEAN_PATH'].split(':') + [str(builtin)]))
    packages = {}
    for root in roots:
        p = Path(root)
        if not p.is_dir():
            continue
        for child in p.iterdir():
            if child.is_dir():
                packages.setdefault(child.name, str(p))
            elif child.suffix == '.olean':
                packages.setdefault(child.stem, str(p))
    modules = {}
    for pkg, root in packages.items():
        p = Path(root)
        if (p / (pkg + '.olean')).is_file():
            modules[pkg] = str(p / (pkg + '.olean'))
        if (p / pkg).is_dir():
            for directory, _, files in os.walk(p / pkg, followlinks=True):
                for name in files:
                    if name.endswith('.olean'):
                        file = Path(directory) / name
                        if file.is_file():
                            modules['.'.join(file.relative_to(p).with_suffix('').parts)] = str(file)
    return {'packages': packages, 'modules': modules}


def main():
    families = {}
    for name, relative in FAMILIES.items():
        file = WORKTREES / relative
        config = json.loads(file.read_text())
        inventory = effective(config)
        inventory.update(environment=str(file), environment_sha256=sha(file), config=config)
        families[name] = inventory
        print(name, 'modules', len(inventory['modules']), flush=True)
    cache = {}

    def digest(p):
        p = str(Path(p).resolve())
        if p not in cache:
            cache[p] = sha(p)
        return cache[p]

    comparisons = []
    a, b = families['ideal']['modules'], families['actual']['modules']
    for name in sorted(set(a) | set(b)):
        if not name.startswith(('Mathlib.', 'DifferentialGeometry.')):
            continue
        x, y = a.get(name), b.get(name)
        hx, hy = digest(x) if x else None, digest(y) if y else None
        comparisons.append({'module': name, 'ideal': x, 'actual': y,
                            'ideal_realpath': str(Path(x).resolve()) if x else None,
                            'actual_realpath': str(Path(y).resolve()) if y else None,
                            'ideal_sha256': hx, 'actual_sha256': hy,
                            'status': 'same_bytes' if hx == hy else
                            'missing_ideal' if not x else 'missing_actual' if not y else 'different_bytes'})
    (ROOT / 'environment/family_inventory.json').write_text(json.dumps(families, indent=2) + '\n')
    (ROOT / 'environment/package_comparison.json').write_text(json.dumps(comparisons, indent=2) + '\n')
    from collections import Counter
    print(Counter(r['status'] for r in comparisons))
    for r in comparisons:
        if r['status'] == 'different_bytes':
            print(r['status'], r['module'])


if __name__ == '__main__':
    main()
