"""Generate GateSameFlowFiveDPullback.lean from gate_body.txt by splicing the FROZEN original target's own lines."""
import os
S='/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_same_flow_fived_pullback'
here=os.path.dirname(os.path.abspath(__file__))
t=open(S+'/source/OriginalFiveDPullbackTarget.lean').read().split('\n')
i0=t.index('noncomputable section')
i1=next(i for i,l in enumerate(t) if l.strip().startswith('TopologicalSpace.Opens.instChartedSpace'))
pre='\n'.join(t[i0:i1+1])
d=t.index('def originalFiveDPullbackTarget : Prop :=')
e=t.index('end Poincare4D.ActualOriginalFiveDPullback')
body=t[d+1:e]
while body[-1].strip()=='': body.pop()
assert body[0].strip().startswith('∀ {P : Type}') and body[-1].strip()=='StandardPair.Pt)))'
k=[i for i,l in enumerate(body) if l.strip()=='Nonempty (SameFlowFootprintPullback B₃']
assert len(k)==1; k=k[0]
assert body[k+1].strip()=='(c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) Nb))) ∧'
ind=' '*18
S_='(c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2)'
# the ONLY change: bare Nonempty of the pull-back -> a concrete one with its expanded original content
repl=[ind+'∃ pb : SameFlowFootprintPullback B₃',
      ind+'  '+S_+' Nb,',
      ind+'  (Set.range a₂ ∪ Set.range a₃) ⊆ (pb.actualOpen : Set (CappedCylinder (U:Set P))) ∧',
      ind+'  (∀ p : ReferenceOutgoingFace, ∃ h : a₂ p ∈ (pb.actualOpen : Set (CappedCylinder (U:Set P))),',
      ind+'    (pb.equiv ⟨a₂ p, h⟩).val =',
      ind+'      (ReferencePair.φ2 (Ec₂ (p.1, cellBoundaryInclusion 3 p.2)) : StandardPair.Pt)) ∧',
      ind+'  (∀ p : ReferenceIncomingFace, ∃ h : a₃ p ∈ (pb.actualOpen : Set (CappedCylinder (U:Set P))),',
      ind+'    (pb.equiv ⟨a₃ p, h⟩).val =',
      ind+'      (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 p.1, signedClosedParameter negative p.2)) :',
      ind+'        StandardPair.Pt)) ∧',
      ind+'  (∀ y : pb.actualOpen, g y.val ∈ Ioo lo₃ hi₃ ∧',
      ind+'    (g y.val ≤ '+S_+' ↔',
      ind+'      (pb.equiv y).val ∈ Poincare4D.ActualModelFiveDCollar.modelLowerRegion)))) ∧']
body=body[:k]+repl+body[k+2:]
g=open(os.path.join(here,'gate_body.txt')).read().replace('@@PRE@@',pre).replace('@@BODY@@','\n'.join(body))
open(os.path.join(here,'GateSameFlowFiveDPullback.lean'),'w').write(g)
print('ok')
