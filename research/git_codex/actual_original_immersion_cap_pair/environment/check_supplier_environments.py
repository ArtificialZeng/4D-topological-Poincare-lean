"""Compare transitive types/values in the new environment to supplier environments.
Restores only the location of vanished legacy /tmp caches for side imports.
No source or environment of another author is changed.
"""
from pathlib import Path
import json, shutil, subprocess, sys

S = Path(__file__).resolve().parent.parent
D = S / 'diagnostics/environment-check'
D.mkdir(exist_ok=True)
CD = Path('/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex')
C3 = Path('/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex')
C4 = Path('/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex')
CQ = Path('/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude')
sides = [
 ('angle', C3/'actual_immersed_opposing_cap_preparation', 'ImmersedOpposingCapAngles',
  'Poincare4D.ActualImmersedOpposingCapPreparation.betaPt_eq_neg_crossing'),
 ('original', CD/'actual_original_controlled_immersion', 'OriginalNativeImmersionMain',
  'Poincare4D.ActualOriginalControlledImmersion.originalNativeControlledImmersionTarget_holds'),
 ('cap', C3/'actual_immersed_opposing_cap_preparation', 'ImmersedOpposingCapAvoidance',
  'Poincare4D.ActualImmersedOpposingCapPreparation.immersedGenericCapAvoidanceTarget_holds'),
 ('boundary', CQ/'actual_opposing_boundary_avoiding_cap', 'BoundaryAvoidCap',
  'Poincare4D.ActualOpposingBoundaryAvoidingCap.opposingBoundaryAvoidingCapTarget_holds'),
 ('finiteopen', C4/'actual_cross_finite_open_controls', 'CollaredFiniteOpenMain',
  'Poincare4D.ActualCrossFiniteOpenControls.collaredFiniteHitsFiniteOpenControlsTarget_holds'),
 ('pairs', CD/'actual_immersed_cross_pair_finiteness', 'ImmersedPairsMain',
  'Poincare4D.ActualImmersedCrossPairFiniteness.compactImmersedCrossPairsTarget_holds')]
if '--final' in sys.argv:
    sides = [('final', S, 'OriginalImmersionCapPairMain',
      'Poincare4D.ActualOriginalImmersionCapPair.originalImmersionCapPairTarget_holds')]
helper = (CQ/'actual_opposing_boundary_avoiding_cap/build/diagnostics/dumplib.lean').read_text()
helper = helper.replace('dumpClosure', 'oicpDumpClosure')
for key, scope, module, root in sides:
    p = D/key
    if (p/'build/Check-001.json').exists():
        receipt = json.loads((p/'build/Check-001.json').read_text())
        if receipt['exit_code'] == 0 and key != 'final':
            print('REUSE', key, flush=True)
            continue
    for folder in ['source', 'objects', 'build', 'environment']:
        (p/folder).mkdir(parents=True, exist_ok=True)
    cfg = json.loads((scope/'environment/environment.json').read_text())
    paths = cfg['LEAN_PATH'].split(':')
    paths = [str(S/'environment/legacy-ds27') if a == '/tmp/ds27' else
             str(S/'environment/legacy-ds26') if a == '/tmp/ds26fix' else a for a in paths]
    cfg['LEAN_PATH'] = str(p/'objects')+':'+':'.join(paths)
    cfg['watchdog']['rss_limit_bytes'] = 8*1024**3
    cfg['watchdog']['timeout_seconds'] = 240
    (p/'environment/environment.json').write_text(json.dumps(cfg,indent=2)+'\n')
    shutil.copyfile(S/'environment/build.py',p/'environment/build.py')
    source = f'import {module}\nimport Lean\n\n{helper}\nopen Lean Elab Command in\nrun_cmd do\n  liftCoreM <| oicpDumpClosure #[`{root}] "{p}/closure.tsv" "{p}/modules.txt"\n'
    (p/'source/Check.lean').write_text(source)
    with (p/'build/progress.log').open('w') as log:
        r = subprocess.run([sys.executable,str(p/'environment/build.py'),'Check'],stdout=log,stderr=subprocess.STDOUT)
    print(key,'exit',r.returncode,flush=True)
    if r.returncode:
        print((p/'build/progress.log').read_text()[-3500:],flush=True)
        sys.exit(r.returncode)

if '--final' in sys.argv:
    def load(path):
        return {xs[0]:xs[1:] for line in path.read_text().splitlines() if (xs:=line.split('\t'))}
    final=load(D/'final/closure.tsv')
    failures=[]; compared={}; covered=set()
    for key in ['original','cap','boundary','finiteopen','pairs','angle']:
        side=load(D/key/'closure.tsv'); common=set(final)&set(side)
        compared[key]=len(common);covered|=common
        for n in common:
            if final[n][1:]!=side[n][1:]:failures.append({'constant':n,'side':key,'new':final[n],'old':side[n]})
    extra=set(final)-covered
    unverified=[n for n in extra if final[n][0] not in
       ['OriginalImmersionCapPairTarget','OriginalImmersionCapPairCore','OriginalImmersionCapPairMain']]
    report={'final_closure':len(final),'compared':compared,'type_value_mismatches':failures,
       'extra_owned':len(extra)-len(unverified),'unverified':unverified,
       'method':'Lean Expr.hash of full constant types and values; module relocation permitted, no hidden type/value substitution.'}
    (D/'RESULT.json').write_text(json.dumps(report,indent=2)+'\n')
    print({k:(len(v) if isinstance(v,list) else v) for k,v in report.items()},flush=True)
    if failures or unverified:sys.exit(1)
