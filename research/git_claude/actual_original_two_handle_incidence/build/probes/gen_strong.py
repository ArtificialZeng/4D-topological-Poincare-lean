"""Generate SC1.lean: ONE replay of the accepted Composition (twoCriticalMarkedCompositionTarget_holds), whose statement
is the accepted CompositionTarget text plus ONE appended conjunct. Every change is an asserted single-occurrence edit."""
import os
D = '/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_two_critical_marked_composition/source/'
here = os.path.dirname(os.path.abspath(__file__))
tgt = open(D + 'CompositionTarget.lean').read().split('\n')
prf = open(D + 'Composition.lean').read().split('\n')
def idx(lines, s):
    k = [i for i, l in enumerate(lines) if l == s]; assert len(k) == 1, s; return k[0]
# preamble: the proof file's own preamble (a superset of the target's opens), in a NEW namespace
p0 = idx(prf, 'noncomputable section'); p1 = idx(prf, 'namespace Poincare4D.ActualTwoCriticalComposition')
p2 = idx(prf, '/-- **N3 PROVED.** The actual two-critical-level iterated adjunction with BOTH pointwise markings. -/')
pre = prf[p0:p1] + ['namespace Poincare4D.ActualStrongComposition',
    'open Poincare4D.ActualTwoCriticalComposition',
    'open Poincare4D.ActualTwoHandleIncidenceProof (cell_top_level_iff)'] + prf[p1+1:p2]
# the statement: the accepted target text, renamed, plus ONE conjunct
t0 = idx(tgt, '/-- **N3.** The actual two-critical-level iterated adjunction on the SAME `W`, with BOTH pointwise markings. -/')
t1 = idx(tgt, 'end Poincare4D.ActualTwoCriticalComposition')
body = tgt[t0:t1]
while body[-1].strip() == '': body.pop()
assert body[1] == 'def twoCriticalMarkedCompositionTarget : Prop :='
body[0] = '/-- The accepted N3 statement, VERBATIM, plus the whole-cell top-level preimage of the SAME `H₂`. -/'
body[1] = 'def strongCompositionTarget : Prop :='
assert body[-1] == '        ⟨.inl p₃, q.val⟩)).val = C₃.upperCut)'
body[-1] += ' ∧'
body += ['    -- (NEW) the WHOLE selected ORIGINAL cell: its top-level preimage under the SAME `H₂` is the cut free face',
         '    (∀ q : cellSpace F c₂ (.inl p₂),',
         '      g (H₂ (C₂.scales.cut.cellCopy ⟨.inl p₂, q⟩)).val = c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2 ↔',
         '        q ∈ cutFreeFace F c₂ p₂)']
# the proof: the accepted proof text, renamed, with ONE more refine hole and its bullet
q1 = idx(prf, 'end Poincare4D.ActualTwoCriticalComposition')
proof = '\n'.join(prf[p2:q1]).rstrip('\n')
def rep(s, a, b):
    assert s.count(a) == 1, a; return s.replace(a, b)
proof = rep(proof, '/-- **N3 PROVED.** The actual two-critical-level iterated adjunction with BOTH pointwise markings. -/',
    '/-- **The strengthened N3, PROVED** by ONE replay of the accepted N3 proof. -/')
proof = rep(proof, 'theorem twoCriticalMarkedCompositionTarget_holds :\n    twoCriticalMarkedCompositionTarget (U := U)',
    'theorem strongCompositionTarget_holds :\n    strongCompositionTarget (U := U)')
proof = rep(proof, 'hΘ2f, hΘ2i, ?_, hΘ3f, hΘ3i, ?_, ?_⟩', 'hΘ2f, hΘ2i, ?_, hΘ3f, hΘ3i, ?_, ?_, ?_⟩')
proof = rep(proof, '    exact hcorner₃ q.val q.property hy',
    '    exact hcorner₃ q.val q.property hy\n'
    '  · -- NEW: the whole-cell top level, through the SAME `S₂`, `B₂` band placement and `H₂`\n'
    '    intro q\n'
    '    exact cell_top_level_iff A₀ C₂ S₂ hcomp₂ B₂ hε₂ hlo₂ hℓs hshi₂ H₂ hH₂ p₂ q')
out = ['import TwoHandleIncidence', ''] + pre + body + [''] + proof.split('\n') + ['', 'end Poincare4D.ActualStrongComposition', '',
       '#print axioms Poincare4D.ActualStrongComposition.strongCompositionTarget_holds', '']
open(os.path.join(here, 'SC1.lean'), 'w').write('\n'.join(out))
print('ok')
