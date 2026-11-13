#!/usr/bin/env python3
"""Print the complete Joint object closure and flag changes from each originating family.

Runs only the pinned Lean, via the 240 s / 8 GiB watchdog, without producing objects.
All .olean module-system parts are inspected by ObjectGraph.lean. Symlink aliases
to the same physical file count as the same file; different physical files are
flagged even when their bytes are identical. Every invocation re-reads every graph.
"""
import hashlib
import json
from pathlib import Path
import re

from capped_lean import run
from inspect_environments import FAMILIES, WORKTREES

ROOT = Path(__file__).resolve().parent
FAMILY_ROOTS = {
    'ideal': ['IdealTheorem81'],
    'adapter': ['ActualIdealRootComparison'],
    'actual': ['CollarEndpoint', 'CommonQuotientTarget'],
    'terminal': ['OriginalRealizationTerminal'],
}


def graph(config, tag, roots):
    receipt = run(config, tag, ['--run', str(ROOT / 'dev/probe/ObjectGraph.lean'), *roots])
    if receipt['exit_code'] != 0:
        raise RuntimeError('Object graph failed; see ' + receipt['log'])
    records = [json.loads(line) for line in Path(receipt['log']).read_text().splitlines()
               if line.startswith('{')]
    if any('error' in row for row in records):
        raise RuntimeError('Graph contains resolution errors: ' + receipt['log'])
    return {row['module']: row for row in records}, receipt


class Resolver:
    def __init__(self, config):
        self.paths = [Path(p) for p in config['LEAN_PATH'].split(':')]
        self.paths.append(Path(config['lean']).parent.parent / 'lib/lean')
        self.packages = {}

    def resolve(self, module):
        pkg = module.split('.')[0]
        if pkg not in self.packages:
            self.packages[pkg] = next((p for p in self.paths if (p / pkg).is_dir()
                                       or (p / (pkg + '.olean')).exists()), None)
        root = self.packages[pkg]
        return root / Path(*module.split('.')).with_suffix('.olean') if root else None


def main():
    unified_file = ROOT / 'environment/unified.json'
    config = json.loads(unified_file.read_text())
    source = ROOT / 'dev/probe/Joint.lean'
    roots = re.findall(r'^import\s+(\S+)\s*$', source.read_text(), re.MULTILINE)
    if sorted(roots) != sorted(root for values in FAMILY_ROOTS.values() for root in values):
        raise RuntimeError('Joint imports changed; update the explicit family attribution')
    unified, receipt = graph(unified_file, 'check-graph-unified', roots)
    family_graphs = {}
    family_receipts = {}
    resolvers = {}
    for family, relative in FAMILIES.items():
        file = WORKTREES / relative
        own_config = json.loads(file.read_text())
        family_graphs[family], family_receipts[family] = graph(
            file, 'check-graph-' + family, FAMILY_ROOTS[family])
        resolvers[family] = Resolver(own_config)
    known_conflicts = {row['module'] for row in json.loads(
        (ROOT / 'environment/selection_conflicts.json').read_text())}
    digest_cache = {}

    def sha(file):
        file = str(Path(file).resolve())
        if file not in digest_cache:
            digest_cache[file] = hashlib.sha256(Path(file).read_bytes()).hexdigest()
        return digest_cache[file]

    report = []
    unexpected = []
    changed_modules = set()
    byte_changes = set()
    provenance = json.loads((ROOT / 'environment/union_modules.json').read_text())
    for module, obj in sorted(unified.items()):
        chosen = Path(obj['olean'])
        if not chosen.is_file():
            raise RuntimeError('Missing chosen object ' + str(chosen))
        physical = chosen.resolve()
        row = {'module': module, 'olean': str(chosen), 'realpath': str(physical),
               'sha256': sha(chosen), 'imports': obj['imports'], 'families': {}}
        flags = []
        own_families = {f for f, g in family_graphs.items() if module in g}
        if not own_families:
            own_families.add(provenance[module]['family'])
            row['added_dependency_of_selected_variant'] = True
        for family, own_graph in family_graphs.items():
            # Only attribute a module to a family if reachable in that family's original graph.
            if family not in own_families:
                continue
            previous = resolvers[family].resolve(module)
            if previous is None or not previous.is_file():
                raise RuntimeError('Original family graph no longer resolves ' + family + ':' + module)
            prior = {'olean': str(previous), 'realpath': str(previous.resolve()),
                     'sha256': sha(previous)}
            if physical == previous.resolve():
                prior['status'] = 'SAME_FILE'
            elif sha(previous) == sha(chosen):
                prior['status'] = 'DIFFERENT_FILE_IDENTICAL_BYTES'
                flags.append(f'{family}:DIFFERENT_FILE_IDENTICAL_BYTES')
                changed_modules.add(module)
            else:
                prior['status'] = 'DIFFERENT_BYTES'
                flags.append(f'{family}:DIFFERENT_BYTES')
                changed_modules.add(module)
                byte_changes.add(module)
                if module not in known_conflicts:
                    unexpected.append({'module': module, 'family': family})
            row['families'][family] = prior
        print(f'{module}\t{chosen}\treal={physical}' +
              ('\tFLAG ' + ','.join(flags) if flags else '\tSAME_FILE'))
        report.append(row)
    summary = {'reachable_modules': len(report), 'flagged_modules': len(changed_modules),
               'changed_bytes_modules': len(byte_changes), 'unexpected_byte_changes': unexpected,
               'unified_graph_receipt': receipt, 'family_graph_receipts': family_receipts,
               'joint_source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
               'unified_environment_sha256': hashlib.sha256(unified_file.read_bytes()).hexdigest(),
               'rebuilt_modules': [], 'copied_accepted_sources': []}
    (ROOT / 'environment/reachable_resolution.json').write_text(json.dumps(report, indent=2) + '\n')
    (ROOT / 'environment/check_summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    print('SUMMARY ' + json.dumps({k: summary[k] for k in [
        'reachable_modules', 'flagged_modules', 'changed_bytes_modules', 'unexpected_byte_changes']}))
    return 1 if unexpected else 0


if __name__ == '__main__':
    raise SystemExit(main())
