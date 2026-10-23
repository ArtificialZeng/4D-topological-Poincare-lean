"""Generate GateHandleSquare.lean from gate_body.txt by splicing the FROZEN target's own lines (no retyping)."""
import os
S='/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_original_radius_handle_square'
here=os.path.dirname(os.path.abspath(__file__))
t=open(S+'/source/OriginalCollaredHandleSquareTarget.lean').read().split('\n')
i0=t.index('noncomputable section')
i1=next(i for i,l in enumerate(t) if l.strip().startswith('TopologicalSpace.Opens.instChartedSpace'))
pre='\n'.join(t[i0:i1+1])
d=t.index('def originalCollaredHandleSquareTarget : Prop :=')
e=t.index('end Poincare4D.ActualReferenceRelativeAdjunction')
body=t[d+1:e]
while body[-1].strip()=='': body.pop()
assert body[0].strip().startswith('∀ {P : Type}') and body[-1].strip()=='StandardPair.Pt)))'
k=[i for i,l in enumerate(body) if l.strip()=='Nonempty (Poincare4D.ActualRelativeFaceFootprint.LevelFaceNeighborhood g']
assert len(k)==1; k=k[0]
assert body[k+1].strip()=='(c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) a₂ a₃ Q)) ∧'
K3='(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)'
ind=' '*16
# the ONLY change: inside the SAME a₂/a₃/Q group, the quotient-consumer content is appended after the neighborhood
repl=[body[k], ind+'  (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) a₂ a₃ Q) ∧',
 ind+'(∃ B : C₂.scales.cut.adjunction ≃ₜ C₂.scales.cut.adjunction,',
 ind+'  (∀ z, (H₂ (B z)).val = Hc 1 (H₂ z).val) ∧',
 ind+'  (∀ z, (H₂ (B.symm z)).val = (Hc 1).symm (H₂ z).val) ∧',
 ind+'  (∃ Φ : AdjunctionSpace C₃.scales.cut.inclusion (fun a => B (L.symm (C₃.scales.cut.attaching a))) ≃ₜ',
 ind+'      ({x | g x ≤ C₃.upperCut} : Set (CappedCylinder (U:Set P))),',
 ind+'    ∀ b : C₃.scales.cut.cells,',
 ind+'      Φ (adjunctionCell C₃.scales.cut.inclusion (fun a => B (L.symm (C₃.scales.cut.attaching a))) b) =',
 ind+'        C₃.homeo (C₃.scales.cut.cellCopy b)) ∧',
 ind+'  ∀ (m : CellBoundary 3) (w : ClosedCell 2),',
 ind+'    ∃ mE : CellBoundary 3,',
 ind+'      Ehκ (cellBoundaryInclusion 3 m, w) = (cellBoundaryInclusion 3 mE, w) ∧',
 ind+'      Ehκ.symm (cellBoundaryInclusion 3 mE, w) = (cellBoundaryInclusion 3 m, w) ∧',
 ind+f'      ∃ (hw : {K3} • (w : E2) ∈ Metric.closedBall (0 : E2) {K3})',
 ind+'        (h : C₃.scales.cut.allCellMap ⟨.inl p₃,',
 ind+f'          (Θ₃.symm (mE, ⟨{K3} • (w : E2), hw⟩)).val⟩ ∈ C₃.scales.cut.lowerSet),',
 ind+'        a₃ (m,w) = (H₂ (B (L.symm ⟨_,h⟩))).val)) ∧']
body=body[:k]+repl+body[k+2:]
g=open(os.path.join(here,'gate_body.txt')).read().replace('@@PRE@@',pre).replace('@@BODY@@','\n'.join(body))
open(os.path.join(here,'GateHandleSquare.lean'),'w').write(g)
print('ok')
