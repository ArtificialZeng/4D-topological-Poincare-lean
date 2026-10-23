"""Generate the psi = refl instance of the FROZEN T1 target (spec 64d7909b5): delete the psi binder and its three
support hypotheses, and substitute psi := Homeomorph.refl. Asserted single-occurrence edits only."""
import os, re
SRC = '/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_topological_pair_rebase_spec/source/TopologicalPairRebaseTarget.lean'
s = open(SRC).read()
LEVEL = 'c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2'
FL = 'FullLevel U g (' + LEVEL + ')'
d = s.index('def topologicalPairRebaseTarget : Prop :=')
e = s.index('end Poincare4D.ActualTopologicalPairRebaseNext')
body = s[d + len('def topologicalPairRebaseTarget : Prop :='):e].rstrip() + '\n'
def rep(old, new, n=1):
    global body
    assert body.count(old) == n, (old, body.count(old))
    body = body.replace(old, new)
a = body.index('          -- the end map of a TOPOLOGICAL Whitney move')
b = body.index('            -- the geometric singleton for the MOVED sphere')
body = body[:a] + body[b:]
rep('ψ (Ts (⟨0, h0⟩, m)).val', 'Homeomorph.refl (' + FL + ') (Ts (⟨0, h0⟩, m)).val')
rep('(ψ ⟨(H₂ (L.symm ⟨_,h⟩)).val, hlev⟩).val', '(Homeomorph.refl (' + FL + ') ⟨(H₂ (L.symm ⟨_,h⟩)).val, hlev⟩).val', 2)
rep('(ψ ⟨(H₂ (L.symm ⟨_, h⟩)).val, hlev⟩).val', '(Homeomorph.refl (' + FL + ') ⟨(H₂ (L.symm ⟨_, h⟩)).val, hlev⟩).val')
assert all('ψ' not in l for l in body.split('\n') if not l.strip().startswith('--'))
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'refl_body.txt'), 'w').write(body)
print('ok', body.count('Homeomorph.refl'))
