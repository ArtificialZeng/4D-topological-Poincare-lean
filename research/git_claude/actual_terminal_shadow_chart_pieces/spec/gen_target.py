"""Generate the FROZEN Target/Raw of CL-ACTUAL-TERMINAL-SHADOW-CHART-PIECES (integration 322cda278).

These are original finite smooth canonical-chart pieces of the ORIGINAL native terminal annular band
`ActualTerminalCompactChartCover.nativeBand` (root b8153fb6f). For each `0 < r < s < 1` there are:
- finitely many canonical chart indices, compact parameter sets, GLOBALLY smooth chart-coordinate maps `b`, and
  parameter maps `θ`;
- the full pointwise marking `chartMap ⟨b p,_⟩ = nativeBand (θ p)`;
- a cover of the WHOLE `loopCircle × I`, so every endpoint and both seam halves are retained.

`θ` is pinned to the literal original half-circle angle `u/2` or `(1+u)/2` with the clamped interval parameter, and
every `D j` lies in the unit square, so `θ` cannot be an arbitrary reparametrization.

Clause (2) transports the same marking through the original terminal `stageBlock` to
`shadow T N (originalCircle T N i) r s`. There is no chart, differentiability, cover or success input."""
import os
here = os.path.dirname(os.path.abspath(__file__))
out = os.path.join(here, '..', 'source')
HDR = '''noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTerminalShadowChartPiecesNext
open Set Topology unitInterval GlobalSelfPlumbing
open scoped ContDiff
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder ActualFiniteStageRays
open ActualTerminalAnnularShadows ActualStageBoundaryLayers
open ActualTerminalCompactChartCover (nativeBand)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
'''
SHAPE = '''      (∀ j, IsCompact (D j)) ∧ (∀ j, ContDiff ℝ ∞ (b j)) ∧ (∀ j, ContinuousOn (θ j) (D j)) ∧
      (⋃ j, θ j '' D j) = univ ∧
      (∀ j, D j ⊆ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ∧
        ((∀ p : ℝ × ℝ, θ j p = (((p.1/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)) ∨
         (∀ p : ℝ × ℝ, θ j p = ((((1+p.1)/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)))) ∧'''
BODY = '''  -- (1) the ORIGINAL finite block: smooth canonical-chart pieces of the native annular band, whole parameter space
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (r s : I),
    0 < (r : ℝ) → r < s → (s : ℝ) < 1 →
    ∃ (m : ℕ) (c : Fin m → ChartIndex n) (D : Fin m → Set (ℝ × ℝ))
      (b : Fin m → ℝ × ℝ → Ambient) (θ : Fin m → ℝ × ℝ → loopCircle × I)
      (hb : ∀ j p, p ∈ D j → b j p ∈ sourceSet (c j)),
''' + SHAPE + '''
      ∀ j p (hp : p ∈ D j), chartMap sign (c j) ⟨b j p, hb j p hp⟩ = nativeBand sign k r s (θ j p)) ∧
  -- (2) the SAME original Stage: the same pieces through the original terminal block mark the actual shadow
  (∀ (T : LevelTree) (N : ℕ) (i : TerminalPort T N) (r s : I),
    0 < (r : ℝ) → r < s → (s : ℝ) < 1 →
    ∃ (m : ℕ) (c : Fin m → ChartIndex (T.kinkCount N i.1)) (D : Fin m → Set (ℝ × ℝ))
      (b : Fin m → ℝ × ℝ → Ambient) (θ : Fin m → ℝ × ℝ → loopCircle × I)
      (hb : ∀ j p, p ∈ D j → b j p ∈ sourceSet (c j)),
''' + SHAPE + '''
      ∀ j p (hp : p ∈ D j), stageBlock T N N le_rfl i.1 (chartMap (T.sign N i.1) (c j) ⟨b j p, hb j p hp⟩) =
        shadow T N (originalCircle T N i) r s (θ j p))'''
target = ('import TerminalCompactChartMain\n\n' + HDR + '''
/-- **UNPROVED specification (CL-ACTUAL-TERMINAL-SHADOW-CHART-PIECES).** These are finite compact pieces with GLOBALLY
smooth canonical-chart coordinates of the ORIGINAL native terminal annular band.
- Every endpoint is retained, and the cover is the whole parameter space.
- The literal half-circle parameter forms are pinned.
- The marking is pointwise, and it is transported to the SAME-Stage shadow.

NOT claimed: changed `C_j` arcs, localization, framing, Whitney, DET, 4.3. -/
def terminalShadowChartPiecesTarget : Prop :=
''' + BODY + '''

end Poincare4D.ActualTerminalShadowChartPiecesNext

#print axioms Poincare4D.ActualTerminalShadowChartPiecesNext.terminalShadowChartPiecesTarget
''')
raw = ('import TerminalShadowChartPiecesTarget\n\n' + HDR + '''
/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (hT : terminalShadowChartPiecesTarget) :
''' + BODY + ''' := hT

end Poincare4D.ActualTerminalShadowChartPiecesNext

#print axioms Poincare4D.ActualTerminalShadowChartPiecesNext.exactRaw
''')
if __name__ == '__main__':
    open(os.path.join(out, 'TerminalShadowChartPiecesTarget.lean'), 'w').write(target)
    open(os.path.join(out, 'TerminalShadowChartPiecesRaw.lean'), 'w').write(raw)
    print('ok')
