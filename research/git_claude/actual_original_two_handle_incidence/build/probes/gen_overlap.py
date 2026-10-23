"""Generate OOV1.lean by ONE mechanical replay of the accepted OriginalTwoHandleLower.lean (d461ec76e).
Every change is an exact, asserted, single-occurrence string replacement."""
import os, re
SRC = '/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_original_two_handle_lower/source/OriginalTwoHandleLower.lean'
here = os.path.dirname(os.path.abspath(__file__))
s = open(SRC).read()
def rep(old, new):
    global s
    assert s.count(old) == 1, old
    s = s.replace(old, new)
m = re.search(r'\n/-!\n.*?\n-/\n', s, flags=re.S); s = s[:m.start()] + '\n' + s[m.end():]
rep('import OriginalTwoHandleLowerFullTarget\nimport TwoHandleLower\n',
    'import OriginalTwoHandleOverlapTarget\nimport StrongComposition\n')
rep('namespace Poincare4D.ActualOriginalTwoHandleLowerProof\n',
    'namespace Poincare4D.ActualOriginalTwoHandleOverlapProof\n'
    'open Poincare4D.ActualStrongComposition (strongCompositionTarget_holds)\n'
    'open Poincare4D.ActualTwoHandleIncidenceProof (whole_cell_incidence)\n')
rep('end Poincare4D.ActualOriginalTwoHandleLowerProof', 'end Poincare4D.ActualOriginalTwoHandleOverlapProof')
rep('/-- **`originalTwoHandleLowerTarget`, PROVED.** -/\ntheorem originalTwoHandleLowerTarget_holds :\n'
    '    Poincare4D.ActualOriginalTwoHandleLowerNext.originalTwoHandleLowerTarget := by',
    '/-- **`originalTwoHandleOverlapTarget`, PROVED.** -/\ntheorem originalTwoHandleOverlapTarget_holds :\n'
    '    Poincare4D.ActualOriginalTwoHandleOverlapNext.originalTwoHandleOverlapTarget := by')
# (1) the SAME composition call, now the strengthened replay, retaining its ONE extra field
rep('hΘ2f, _, hmark1, hΘ3f, hΘ3i, hmark2, _⟩ :=\n'
    '    twoCriticalMarkedCompositionTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃',
    'hΘ2f, _, hmark1, hΘ3f, hΘ3i, hmark2, _, hTop⟩ :=\n'
    '    strongCompositionTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃')
# (2) at the terminal branch: the whole-cell / incoming three-face incidence on the SAME data
rep('    (fun p => (hEb p).1) hEbn (fun n y => (hEbK n y).1) (fun p => (hEc p).1)\n',
    '    (fun p => (hEb p).1) hEbn (fun n y => (hEbK n y).1) (fun p => (hEc p).1)\n'
    '  -- the WHOLE-cell versus incoming three-face incidence: SAME top level, `Dtwo`, `a₂`/`a₃`/`Q`, `Nb` and `Ec₂`\n'
    '  obtain ⟨_, _, hE2sph, _⟩ := id hwh\n'
    '  have hInc := whole_cell_incidence Dtwo hTop (fun n y => (hE2sph n y).2) a₂ a₃ Q\n'
    '    (fun n y => ⟨smul_mem_closedBall hκ₂0 n, rfl⟩) hQ₂ hQ₃ (fun p => Nb.actual_level ⟨a₃ p, Or.inr ⟨p, rfl⟩⟩)\n')
# (3) export them in the final conjunct
rep('⟨Nb, pb, Slow, hΘ2f, ⟨Dtwo⟩⟩⟩,', '⟨Nb, pb, Slow, hΘ2f, Dtwo, hTop, hInc⟩⟩,')
open(os.path.join(here, 'OOV1.lean'), 'w').write(s)
print('ok')
