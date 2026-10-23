from pathlib import Path
import hashlib,subprocess,json,difflib
root=Path(__file__).resolve().parent.parent
repo='/Users/zeng/Lean4D-worktrees/claude-q'
name='research/git_claude/actual_pair_exterior_open/source/PairExteriorOpenTarget.lean'
base=subprocess.check_output(['git','-C',repo,'show','e83b3de77:'+name]).decode()
assert base.count('def pairExteriorOpenTarget : Prop :=')==1
body=base.split('def pairExteriorOpenTarget : Prop :=',1)[1].split('end Poincare4D.ActualPairExteriorOpenNext',1)[0]
old='‖(ΨZ ⟨x.val, hz⟩).val.1.2‖ < 2})))) ∧'
assert body.count(old)==1
jl='(fun x : Zlow => (Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching)) (C₂.scales.cut.lowerCopy ⟨x.val, hZlow x.property⟩))).val)'
extra=' ∧\n                                          ActualPairExteriorReplacement.exteriorReplacementConclusion\n                                            {x : CappedCylinder (U:Set P) | g x ≤ c₃ + C₃.scales.b/4} ΨZ Ψlow '+jl
new=old.replace('})))) ∧','}'+extra+')))) ∧')
body2=body.replace(old,new)
assert body2.replace(extra,'')==body
prefix=base.split('def pairExteriorOpenTarget : Prop :=',1)[0]
# keep namespace opens but replace old task doc, not another target statement
prefix=prefix[:prefix.rfind('/--')]
prefix='import PairReplacementDef\n'+prefix
prefix=prefix.replace('namespace Poincare4D.ActualPairExteriorOpenNext','namespace Poincare4D.ActualPairExteriorReplacementNext')
text=prefix+'/-- Original SAME-witness X1 contract plus actual X2, with no new premise. -/\ndef pairReplacementTarget : Prop :='+body2+'end Poincare4D.ActualPairExteriorReplacementNext\n'
(root/'source/PairReplacementTarget.lean').write_text(text)
raw=text.replace('def pairReplacementTarget : Prop :=','def pairReplacementRawTarget : Prop :=')
(root/'source/PairReplacementRawType.lean').write_text(raw)
(root/'spec/ORIGINAL_TYPE_RETENTION.json').write_text(json.dumps({'base_commit':'e83b3de77b4f9548eb2a5d66b02d3f1d0b6b1d38','base_target_sha256':hashlib.sha256(base.encode()).hexdigest(),'full_original_body_retained_after_removing_only_new_conjunct':True,'new_conjunct':extra,'new_hypotheses':[]},indent=2)+'\n')
(root/'spec/TARGET_DELTA.diff').write_text(''.join(difflib.unified_diff(body.splitlines(True),body2.splitlines(True),fromfile='X1_original_body',tofile='X1_plus_actual_X2')))
print('target/raw generated; entire original body literally retained')
