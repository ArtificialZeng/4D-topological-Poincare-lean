from pathlib import Path
import sys
root=Path(__file__).resolve().parent.parent
name=sys.argv[1]
new=sys.argv[2:]
mods=['PCA2Profile','PCA2Formula','PCA2Width','PCA2Junction','PCA2Transition','PCA2JunctionUniform']+new
s=(root/'source/PCA2TransitionAudit.lean').read_text()
a=s.index('import PCA2Profile');b=s.index('import Lean')
s=''.join('import '+m+'\n' for m in mods)+s[b:]
a=s.index('  let modules : Array Name :=');b=s.index('\n',a)
s=s[:a]+'  let modules : Array Name := #['+', '.join('`'+m for m in mods)+']'+s[b:]
s=s.replace('root ++ "CONTINUATION_INPUTS.sha256"]','root ++ "CONTINUATION_INPUTS.sha256", root ++ "STATEMENT_FREEZE_A2.sha256"]')
s=s.replace('PCA2_CONTINUATION_PARTIAL_AUDIT_PASS',name+'_PASS')
s=s.replace('Throwing audit of four accepted support modules and PCA2Transition. PCA2Coords is excluded after three failed builds.','Throwing cumulative proof audit. Excluded original Candidate and Coords are not imported.')
(root/'source'/(name+'.lean')).write_text(s)
(root/'dev/probe'/(name+'.lean')).write_text(s)
