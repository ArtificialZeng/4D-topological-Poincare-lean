"""Generate OTH1.lean by ONE mechanical replay of the accepted OriginalFiveDPullback.lean (4fba70f19).
Every change is an exact, asserted, single-occurrence string replacement."""
import os, re
SRC = '/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_same_flow_fived_pullback/source/OriginalFiveDPullback.lean'
here = os.path.dirname(os.path.abspath(__file__))
s = open(SRC).read()
def rep(old, new):
    global s
    assert s.count(old) == 1, old
    s = s.replace(old, new)
# the module docstring is dropped (a fresh one is added to the source copy)
m = re.search(r'\n/-!\n.*?\n-/\n', s, flags=re.S); s = s[:m.start()] + '\n' + s[m.end():]
rep('import OriginalFiveDPullbackTarget\nimport SameFlowPullback\n',
    'import OriginalTwoHandleLowerFullTarget\nimport TwoHandleLower\n')
rep('namespace Poincare4D.ActualOriginalFiveDPullbackProof\n',
    'namespace Poincare4D.ActualOriginalTwoHandleLowerProof\n'
    'open Poincare4D.ActualSameLowerAdjunctionProof (sameLowerAdjunctionTarget_holds)\n'
    'open Poincare4D.ActualTwoHandleLowerProof (sameOriginalTwoHandleLowerTarget_holds)\n')
rep('end Poincare4D.ActualOriginalFiveDPullbackProof', 'end Poincare4D.ActualOriginalTwoHandleLowerProof')
rep('/-- **`originalFiveDPullbackTarget`, PROVED.** -/\ntheorem originalFiveDPullbackTarget_holds :\n'
    '    Poincare4D.ActualOriginalFiveDPullback.originalFiveDPullbackTarget := by',
    '/-- **`originalTwoHandleLowerTarget`, PROVED.** -/\ntheorem originalTwoHandleLowerTarget_holds :\n'
    '    Poincare4D.ActualOriginalTwoHandleLowerNext.originalTwoHandleLowerTarget := by')
# (1) RETAIN the forward Θ₂ coordinate field of the SAME composition producer (formerly discarded)
rep('_, hε₃, hlo₃, hshi₃, _, _, _, _, _, _, _, _, _, _, _, hmark1,',
    '_, hε₃, hlo₃, hshi₃, _, _, _, _, _, _, _, _, _, hΘ2f, _, hmark1,')
# (2) at the terminal branch: the SAME pb, the SAME old lower footprint, and the new whole two-handle package
rep('''    (by linarith) (by linarith) a₂ a₃ Q Nb
''', '''    (by linarith) (by linarith) a₂ a₃ Q Nb
  obtain ⟨pb⟩ := hpb
  -- the SAME old lower footprint on the SAME `pb`
  obtain ⟨Slow⟩ := sameLowerAdjunctionTarget_holds C₂ C₃ H₂ L p₃ Θ₃ Fh (Hc 1).toHomeomorph Ec₃ negative pb
    (fun x => hgW 1 x) hF2 (fun q => rfl) hQ₃
  -- the WHOLE original two-handle, from the SAME retained `Θ₂` law and the SAME `Eb`/`Ec₂` laws
  obtain ⟨_, _, _, _, _, _, hEb, _, hEbn, hEbK, _⟩ := id hsb
  obtain ⟨hEc, _⟩ := id hwh
  obtain ⟨Dtwo⟩ := sameOriginalTwoHandleLowerTarget_holds C₂ H₂ p₂ hk2 Θ₂ Kb Eb Ec₂ hΘ2f
    (fun p => (hEb p).1) hEbn (fun n y => (hEbK n y).1) (fun p => (hEc p).1)
''')
# (3) export them in the final conjunct
rep('Q, hQ₂, hQ₃, ⟨Nb, hpb⟩⟩,', 'Q, hQ₂, hQ₃, ⟨Nb, pb, Slow, hΘ2f, ⟨Dtwo⟩⟩⟩,')
open(os.path.join(here, 'OTH1.lean'), 'w').write(s)
print('ok')
