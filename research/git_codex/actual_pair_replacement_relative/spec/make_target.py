from pathlib import Path
import subprocess,json,hashlib,difflib
root=Path(__file__).resolve().parent.parent
repo='/Users/zeng/Lean4D-worktrees/codex-desk'
file='research/git_codex/actual_pair_exterior_replacement/source/PairReplacementTarget.lean'
base=subprocess.check_output(['git','-C',repo,'show','ae2b2e28e:'+file]).decode()
old='ActualPairExteriorReplacement.exteriorReplacementConclusion\n                                            {x : CappedCylinder (U:Set P) | g x ≤ c₃ + C₃.scales.b/4}'
new='ActualPairReplacementRelative.relativeReplacementConclusion\n                                            {x : CappedCylinder (U:Set P) | g x ≤ c₃ + C₃.scales.b/4} g (range (bottom (U:Set P)) ∪ range (top (U:Set P)))'
assert base.count(old)==1
text=base.replace(old,new).replace('import PairReplacementDef','import PairRelativeDef').replace('ActualPairExteriorReplacementNext','ActualPairReplacementRelativeNext').replace('pairReplacementTarget','pairRelativeTarget')
(root/'source/PairRelativeTarget.lean').write_text(text)
(root/'source/PairRelativeRawType.lean').write_text(text.replace('def pairRelativeTarget','def pairRelativeRawTarget'))
(root/'spec/TARGET_DELTA.diff').write_text(''.join(difflib.unified_diff(base.splitlines(True),text.splitlines(True),fromfile='original_X2',tofile='relative_X4')))
(root/'spec/ORIGINAL_TYPE_RETENTION.json').write_text(json.dumps({'base_commit':'ae2b2e28efdf23ecba1d6e3b20aecac5cdf756fd','base_target_sha256':hashlib.sha256(base.encode()).hexdigest(),'single_strengthened_output':new,'new_hypotheses':[],'all_other_original_telescope_and_witnesses_retained':True},indent=2)+'\n')
