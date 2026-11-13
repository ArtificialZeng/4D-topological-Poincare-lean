#!/usr/bin/env python3
"""Materialize a per-module union, keeping every symlink inside this task scope."""
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def main():
    families = json.loads((ROOT / 'environment/family_inventory.json').read_text())
    chosen = {}
    collisions = {}
    for family in ['ideal', 'adapter', 'actual', 'terminal']:
        for module, path in families[family]['modules'].items():
            if module not in chosen:
                chosen[module] = {'family': family, 'path': path}
            elif Path(path).resolve() != Path(chosen[module]['path']).resolve():
                collisions.setdefault(module, {})[family] = path
    cache = {}

    def sha(file):
        file = str(Path(file).resolve())
        if file not in cache:
            cache[file] = hashlib.sha256(Path(file).read_bytes()).hexdigest()
        return cache[file]

    conflicts = []
    for module, others in sorted(collisions.items()):
        initial = chosen[module]
        variants = {initial['family']: initial['path'], **others}
        hashes = {family: sha(path) for family, path in variants.items()}
        if len(set(hashes.values())) > 1:
            conflicts.append({'module': module, 'paths': variants, 'sha256': hashes,
                              'selected': initial})
    overrides_path = ROOT / 'environment/selection_overrides.json'
    overrides = json.loads(overrides_path.read_text()) if overrides_path.exists() else {}
    for module, family in overrides.items():
        chosen[module] = {'family': family, 'path': families[family]['modules'][module]}
    for conflict in conflicts:
        conflict['selected'] = chosen[conflict['module']]
    print('all differing common modules:', len(conflicts), flush=True)
    for row in conflicts:
        print(row['module'], flush=True)
    union = ROOT / 'union'
    links = []
    for module, selected in sorted(chosen.items()):
        original = Path(selected['path'])
        relative = Path(*module.split('.')).with_suffix('.olean')
        dest = union / relative
        dest.parent.mkdir(parents=True, exist_ok=True)
        for suffix in ['', '.server', '.private', ':ir', ':ir.sig', ':ilean']:
            if suffix.startswith(':'):
                src = original.with_suffix('.' + suffix[1:])
                dst = dest.with_suffix('.' + suffix[1:])
            else:
                src = Path(str(original) + suffix)
                dst = Path(str(dest) + suffix)
            if src.is_file():
                target = str(src.resolve())
                if not dst.is_symlink():
                    if dst.exists():
                        raise RuntimeError('Refuse to overwrite ' + str(dst))
                    dst.symlink_to(target)
                elif str(dst.resolve()) != target:
                    dst.relative_to(ROOT / 'union')
                    dst.unlink()
                    dst.symlink_to(target)
                links.append({'path': str(dst.relative_to(ROOT)), 'target': target})
    (ROOT / 'environment/selection_conflicts.json').write_text(json.dumps(conflicts, indent=2) + '\n')
    (ROOT / 'environment/union_modules.json').write_text(json.dumps(chosen, indent=2) + '\n')
    (ROOT / 'environment/symlinks.json').write_text(json.dumps(links, indent=2) + '\n')
    lean = families['ideal']['config']['lean']
    assert all(f['config']['lean'] == lean for f in families.values())
    config = {'lean': lean, 'scope': str(ROOT), 'objects': str(ROOT / 'objects'),
              'source_dir': str(ROOT / 'source'), 'max_seconds': 240, 'max_rss_gb': 8,
              'LEAN_PATH': str(ROOT / 'objects') + ':' + str(union),
              'purpose': 'LEAD-CX-UNIFY-ENV: complete per-file union of accepted family environments',
              'selection_order': ['ideal', 'adapter', 'actual', 'terminal'],
              'selection_overrides': overrides,
              'family_environments': {k: v['environment'] for k, v in families.items()},
              'no_dependency_rebuild': True}
    (ROOT / 'environment/unified.json').write_text(json.dumps(config, indent=2) + '\n')
    print('modules', len(chosen), 'symlinks', len(links), flush=True)


if __name__ == '__main__':
    main()
