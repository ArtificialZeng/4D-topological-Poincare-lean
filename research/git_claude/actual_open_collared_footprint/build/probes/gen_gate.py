"""Generate Gate.lean from gate_body.txt by splicing the FROZEN target's own lines (no retyping)."""
import os
S='/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_open_collared_footprint'
here=os.path.dirname(os.path.abspath(__file__))
t=open(S+'/source/OriginalCollaredFootprintTarget.lean').read().split('\n')
# the frozen preamble: options, opens, local instances (lines 3..28, 1-based)
assert t[2].startswith('noncomputable section') and t[27].strip().startswith('TopologicalSpace.Opens.instChartedSpace')
pre='\n'.join(t[2:28])
# the frozen target body (lines 67..162, 1-based)
assert t[65].startswith('def originalReferenceCollaredFootprintTarget : Prop :=')
assert t[66].strip().startswith('∀ {P : Type}') and t[161].strip() == 'StandardPair.Pt)))'
body=t[66:162]
# the ONLY change: bare Nonempty of the neighborhood -> a concrete one with its expanded content
assert body[146-66].strip() == 'Nonempty (Poincare4D.ActualRelativeFaceFootprint.LevelFaceNeighborhood g'
assert body[147-66].strip() == '(c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) a₂ a₃ Q)) ∧'
ind=' '*16
repl=[ind+'∃ Nb : Poincare4D.ActualRelativeFaceFootprint.LevelFaceNeighborhood g',
      ind+'  (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) a₂ a₃ Q,',
      ind+'  IsCompact (Set.range a₂ ∪ Set.range a₃) ∧',
      ind+'  (∀ (Nn : ClosedCell 2) (y : CellBoundary 3),',
      ind+'    ((Nb.equiv.symm (faceIn Nb ⟨(ReferencePair.φ2 (Nn, cellBoundaryInclusion 3 y) : StandardPair.Pt),',
      ind+'      Or.inl ⟨(Nn, y), rfl⟩⟩)).val).val = a₂ (Nn, Kc₂.symm y)) ∧',
      ind+'  (∀ (m : CellBoundary 3) (w : ClosedCell 2),',
      ind+'    ((Nb.equiv.symm (faceIn Nb ⟨(ReferencePair.φ3 (cellBoundaryInclusion 3 m, w) : StandardPair.Pt),',
      ind+'      Or.inr ⟨(m, w), rfl⟩⟩)).val).val = a₃ (Kc₃.symm m, signedClosedParameter negative w)) ∧',
      ind+'  (∃ x : Nb.actualOpen, x.val.val ∉ Set.range a₂ ∪ Set.range a₃) ∧',
      ind+'  (∃ z : Nb.modelOpen, z.val.val ∉ referenceMarkedFaces)) ∧']
body=body[:146-66]+repl+body[148-66:]
g=open(os.path.join(here,'gate_body.txt')).read().replace('@@PRE@@',pre).replace('@@BODY@@','\n'.join(body))
open(os.path.join(here,'GateCollaredFootprint.lean'),'w').write(g)
print('ok')
