"""Generate GateTwoHandleLower.lean from gate_body.txt by splicing the FROZEN full target's own lines."""
import os
S='/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_original_two_handle_lower'
here=os.path.dirname(os.path.abspath(__file__))
t=open(S+'/source/OriginalTwoHandleLowerFullTarget.lean').read().split('\n')
i0=t.index('noncomputable section')
i1=next(i for i,l in enumerate(t) if l.strip().startswith('TopologicalSpace.Opens.instChartedSpace'))
pre='\n'.join(t[i0:i1+1])
d=t.index('def originalTwoHandleLowerTarget : Prop :=')
e=t.index('end Poincare4D.ActualOriginalTwoHandleLowerNext')
body=t[d+1:e]
while body[-1].strip()=='': body.pop()
assert body[0].strip().startswith('∀ {P : Type}') and body[-1].strip()=='StandardPair.Pt)))'
k=[i for i,l in enumerate(body) if l.strip()=='Nonempty (OriginalTwoHandleLowerData C₂ H₂ p₂ hk2 Θ₂ Kb Eb Ec₂))))) ∧']
assert len(k)==1; k=k[0]
assert body[k-1].strip()=='ActualTwoFaceParameter F c₂ p₂ hk2 (Real.sqrt (3*C₂.scales.b/4)) Θ₂ ∧'
K='Real.sqrt (3*C₂.scales.b/4)'
RNG='range (fun q : cellSpace F c₂ (.inl p₂) => (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val)'
def expanded():
  return [
'∃ (e : cellSpace F c₂ (.inl p₂) ≃ₜ StandardHandle 2 3)',
'    (A : ('+RNG+' : Set (CappedCylinder (U:Set P))) ≃ₜ StandardPair.H2),',
'  (∀ q, ∃ q₀ : StandardHandle 2 3,',
'    (q₀.1 : E2) = negTransport hk2 (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p₂.val))) ∧',
'    (q₀.2 : E3) = posTransport hk2 (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p₂.val))) ∧ e q = Eb q₀) ∧',
'  (∀ q, (A ⟨(H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val, ⟨q, rfl⟩⟩).val =',
'    (ReferencePair.φ2 (Ec₂ (e q)) : StandardPair.Pt)) ∧',
'  (fun q : cellSpace F c₂ (.inl p₂) => (ReferencePair.φ2 (Ec₂ (e q)) : StandardPair.Pt)) \'\'',
'    {q | onFace F c₂ (.inl p₂) q} = StandardPair.H2 ∩ slab StandardPair.Base ∧',
'  (∀ q, q ∈ cutFreeFace F c₂ p₂ ↔ ‖((e q).2 : E3)‖ = 1) ∧',
'  (∀ (q : cellSpace F c₂ (.inl p₂)) (hq : onFace F c₂ (.inl p₂) q),',
'    (H₂ (C₂.scales.cut.lowerCopy (C₂.scales.cut.attaching ⟨⟨.inl p₂,q⟩,hq⟩))).val =',
'      (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,q⟩)).val ∧',
'    (ReferencePair.φ2 (Ec₂ (e q)) : StandardPair.Pt).2 = 0) ∧',
'  (∀ (Nn : ClosedCell 2) (y : CellBoundary 3)',
'      (hκ : '+K+' • (Nn : E2) ∈ Metric.closedBall (0:E2) ('+K+')),',
'    ∃ hx : (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂,',
'        (Θ₂.symm (⟨'+K+' • (Nn : E2), hκ⟩, Kb.symm y)).val⟩)).val ∈ '+RNG+',',
'      (A ⟨_, hx⟩).val = (ReferencePair.φ2 (Ec₂ (Nn, cellBoundaryInclusion 3 y)) : StandardPair.Pt))']
ind=' '*22
ex=expanded()
ex[-1]=ex[-1]+' ∧'
ex+=['  (∀ p : ReferenceOutgoingFace, ∃ hx : a₂ p ∈ '+RNG+',',
     '    (A ⟨a₂ p, hx⟩).val = (Q ⟨a₂ p, Or.inl ⟨p, rfl⟩⟩).val))))) ∧']
# the ONLY change: the bare Nonempty of the two-handle package -> its expanded literal content,
# plus the derived agreement of the whole-cell marking with the SAME Q on the WHOLE outgoing face
body=body[:k]+[ind+l for l in ex]+body[k+1:]
gen='\n'.join('    '+l for l in expanded())
g=(open(os.path.join(here,'gate_body.txt')).read().replace('@@PRE@@',pre)
   .replace('@@BODY@@','\n'.join(body)).replace('@@EXPANDED@@',gen))
open(os.path.join(here,'GateTwoHandleLower.lean'),'w').write(g)
print('ok')
