"""Generate GateSameLowerAdjunction.lean from gate_body.txt by splicing the FROZEN original target's own lines."""
import os
S='/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_same_lower_adjunction_footprint'
here=os.path.dirname(os.path.abspath(__file__))
t=open(S+'/source/OriginalLowerAdjunctionTarget.lean').read().split('\n')
i0=t.index('noncomputable section')
i1=next(i for i,l in enumerate(t) if l.strip().startswith('TopologicalSpace.Opens.instChartedSpace'))
pre='\n'.join(t[i0:i1+1])
d=t.index('def originalLowerAdjunctionTarget : Prop :=')
e=t.index('end Poincare4D.ActualOriginalLowerAdjunction')
body=t[d+1:e]
while body[-1].strip()=='': body.pop()
assert body[0].strip().startswith('∀ {P : Type}') and body[-1].strip()=='StandardPair.Pt)))'
k=[i for i,l in enumerate(body) if l.strip()=='Nonempty (SameLowerAdjunctionFootprint C₂ C₃ H₂ L p₃ Θ₃ Fh']
assert len(k)==1; k=k[0]
assert body[k+1].strip()=='(Hc 1).toHomeomorph Ec₃ negative pb)))) ∧'
assert body[k-2].strip()=='(∃ pb : SameFlowFootprintPullback B₃'
K='(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)'
ATT='(fun a => B (L.symm (C₃.scales.cut.attaching a)))'
def expanded(HC):
  return [
'∃ (B : C₂.scales.cut.adjunction ≃ₜ C₂.scales.cut.adjunction)',
'    (Φ : AdjunctionSpace C₃.scales.cut.inclusion '+ATT+' ≃ₜ',
'      ({x | g x ≤ C₃.upperCut} : Set (CappedCylinder (U:Set P))))',
'    (fc : incomingFace F c₃ p₃ ≃ₜ ReferenceIncomingFace),',
'  (∀ z, (H₂ (B z)).val = '+HC+' (H₂ z).val) ∧',
'  (∀ z, '+HC+' (H₂ z).val = (H₂ z).val → B z = z) ∧',
'  (∀ b : C₃.scales.cut.cells,',
'    Φ (adjunctionCell C₃.scales.cut.inclusion '+ATT+' b) =',
'      C₃.homeo (C₃.scales.cut.cellCopy b)) ∧',
'  (∀ z : C₂.scales.cut.adjunction,',
'    Φ (adjunctionLower (i := C₃.scales.cut.inclusion) '+ATT+' z) =',
'      C₃.homeo (C₃.scales.cut.lowerCopy (L (B.symm z)))) ∧',
'  (∀ y : pb.modelOpen, y.val ∈ Poincare4D.ActualModelFiveDCollar.modelLowerRegion ↔',
'    ∃ (z : C₂.scales.cut.adjunction) (hz : (H₂ z).val ∈ pb.actualOpen), pb.equiv ⟨(H₂ z).val, hz⟩ = y) ∧',
'  (∀ q : incomingFace F c₃ p₃,',
'    (Θ₃ q).1 = (Fh ((fc q).1, '+K+' • ((fc q).2 : E2))).1 ∧',
'      ((Θ₃ q).2 : E2) = '+K+' • ((fc q).2 : E2)) ∧',
'  (∀ q : incomingFace F c₃ p₃,',
'    ∃ (z : C₂.scales.cut.adjunction) (hz : (H₂ z).val ∈ pb.actualOpen),',
'      z = B (L.symm (C₃.scales.cut.attaching ⟨⟨.inl p₃, q.val⟩, q.property⟩)) ∧',
'      Φ (adjunctionCell C₃.scales.cut.inclusion '+ATT+' ⟨.inl p₃, q.val⟩) =',
'        Φ (adjunctionLower (i := C₃.scales.cut.inclusion) '+ATT+' z) ∧',
'      (H₂ z).val = a₃ (fc q) ∧',
'      (pb.equiv ⟨(H₂ z).val, hz⟩).val =',
'        (ReferencePair.φ3 (Ec₃ (cellBoundaryInclusion 3 (fc q).1, signedClosedParameter negative (fc q).2)) :',
'          StandardPair.Pt))']
ind=' '*20
ex1=expanded('Hc 1'); ex1[-1]=ex1[-1]+'))) ∧'
# the ONLY change: the bare Nonempty of the lower-adjunction package -> its expanded literal content
body=body[:k]+[ind+l for l in ex1]+body[k+2:]
gen='\n'.join('    '+l for l in expanded('Hc'))
g=(open(os.path.join(here,'gate_body.txt')).read().replace('@@PRE@@',pre)
   .replace('@@BODY@@','\n'.join(body)).replace('@@EXPANDED@@',gen))
open(os.path.join(here,'GateSameLowerAdjunction.lean'),'w').write(g)
print('ok')
