"""Generate GateTwoHandleClosedGluing.lean from gate_body.txt by splicing the FROZEN full target's own lines."""
import os
S='/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_original_two_handle_closed_gluing'
here=os.path.dirname(os.path.abspath(__file__))
t=open(S+'/source/OriginalTwoHandleClosedGluingTarget.lean').read().split('\n')
i0=t.index('noncomputable section')
i1=next(i for i,l in enumerate(t) if l.strip().startswith('TopologicalSpace.Opens.instChartedSpace'))
pre='\n'.join(t[i0:i1+1])
d=t.index('def originalTwoHandleClosedGluingTarget : Prop :=')
e=t.index('end Poincare4D.ActualTwoHandleClosedGluingNext')
body=t[d+1:e]
while body[-1].strip()=='': body.pop()
assert body[0].strip().startswith('∀ {P : Type}') and body[-1].strip()=='StandardPair.Pt)))'
k=[i for i,l in enumerate(body) if l.strip()=='closedWholeCellFaceConclusion']
assert len(k)==1; k=k[0]
assert [l.strip() for l in body[k+1:k+4]]==['(fun q : cellSpace F c₂ (.inl p₂) =>','(H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val)','Dtwo.actualCellEquiv a₂ a₃ Q))))) ∧']
AC='(fun q : cellSpace F c₂ (.inl p₂) => (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val)'
V='(H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val'
X='(CappedCylinder (U:Set P))'
ind=' '*24
ex=[
'IsCompact (range '+AC+' ∪ range a₃) ∧',
'∃ Gl : (range '+AC+' ∪ range a₃ : Set '+X+') ≃ₜ',
'    (StandardPair.H2 ∪ referenceMarkedFaces : Set StandardPair.Pt),',
'  (∀ q : cellSpace F c₂ (.inl p₂), (Gl ⟨'+V+', Or.inl ⟨q, rfl⟩⟩).val =',
'    (Dtwo.actualCellEquiv ⟨'+V+', ⟨q, rfl⟩⟩).val) ∧',
'  (∀ w : ReferenceIncomingFace,',
'    (Gl ⟨a₃ w, Or.inr ⟨w, rfl⟩⟩).val = (Q ⟨a₃ w, Or.inr ⟨w, rfl⟩⟩).val) ∧',
'  (∀ x : (range a₂ ∪ range a₃ : Set '+X+'),',
'    ∃ hx : x.val ∈ range '+AC+' ∪ range a₃, (Gl ⟨x.val, hx⟩).val = (Q x).val) ∧',
'  -- DERIVED: the WHOLE original cell fills the WHOLE fixed reference `H2`',
'  (∀ y : StandardPair.H2, ∃ q : cellSpace F c₂ (.inl p₂), (Gl ⟨'+V+', Or.inl ⟨q, rfl⟩⟩).val = y.val) ∧',
'  -- DERIVED: every original incoming point goes to its fixed `φ3` mark',
'  (∀ w : ReferenceIncomingFace, (Gl ⟨a₃ w, Or.inr ⟨w, rfl⟩⟩).val =',
'    (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 w.1, signedClosedParameter negative w.2)) :',
'      StandardPair.Pt))))))) ∧']
# the ONLY change: the bare `closedWholeCellFaceConclusion …` becomes its literal content plus two DERIVED conjuncts
body=body[:k]+[ind+l for l in ex]+body[k+4:]
g=open(os.path.join(here,'gate_body.txt')).read().replace('@@PRE@@',pre).replace('@@BODY@@','\n'.join(body))
open(os.path.join(here,'GateTwoHandleClosedGluing.lean'),'w').write(g)
print('ok')
