"""Generate GateTwoHandleOverlap.lean from gate_body.txt by splicing the FROZEN full target's own lines."""
import os
S='/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_original_two_handle_incidence'
here=os.path.dirname(os.path.abspath(__file__))
t=open(S+'/source/OriginalTwoHandleOverlapTarget.lean').read().split('\n')
i0=t.index('noncomputable section')
i1=next(i for i,l in enumerate(t) if l.strip().startswith('TopologicalSpace.Opens.instChartedSpace'))
pre='\n'.join(t[i0:i1+1])
d=t.index('def originalTwoHandleOverlapTarget : Prop :=')
e=t.index('end Poincare4D.ActualOriginalTwoHandleOverlapNext')
body=t[d+1:e]
while body[-1].strip()=='': body.pop()
assert body[0].strip().startswith('∀ {P : Type}') and body[-1].strip()=='StandardPair.Pt)))'
k=[i for i,l in enumerate(body) if l.strip()=='signedClosedParameter negative w)) : StandardPair.Pt))))))) ∧']
assert len(k)==1; k=k[0]
ind=' '*24
# the ONLY change: after the two frozen Dtwo outputs, two DERIVED closed-overlap conjuncts
new=[body[k].replace('StandardPair.Pt))))))) ∧','StandardPair.Pt)) ∧'),
 ind+'-- DERIVED: only outgoing-face points of the whole cell meet the incoming three-face',
 ind+'(∀ (q : cellSpace F c₂ (.inl p₂)) (m : CellBoundary 3) (w : ClosedCell 2),',
 ind+'  (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val = a₃ (m,w) → q ∈ cutFreeFace F c₂ p₂) ∧',
 ind+'-- DERIVED: the SAME whole-cell chart and the SAME `Q` agree EXACTLY on the CLOSED actual overlap',
 ind+'(∀ (q : cellSpace F c₂ (.inl p₂)) (m : CellBoundary 3) (w : ClosedCell 2),',
 ind+'  (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val = a₃ (m,w) ↔',
 ind+'    (Dtwo.actualCellEquiv ⟨(H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val, ⟨q, rfl⟩⟩).val =',
 ind+'      (Q ⟨a₃ (m,w), Or.inr ⟨(m,w), rfl⟩⟩).val)))))) ∧']
body=body[:k]+new+body[k+1:]
g=open(os.path.join(here,'gate_body.txt')).read().replace('@@PRE@@',pre).replace('@@BODY@@','\n'.join(body))
open(os.path.join(here,'GateTwoHandleOverlap.lean'),'w').write(g)
print('ok')
