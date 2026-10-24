"""Generate source/GateTerminalShadowChartPieces.lean from my accepted block-interior gate (af868319e, Gate-001).

Under the contract's efficiency clause, this ordinary successor KEEPS:
- the all-owned Kernel/std3/safety audit, private and generated counts included;
- the transitive closure (no unsafe constant) with the REQUIRED direct-supplier names;
- `@exactRaw`;
- the nodeBlock-only collaring clause.

It DROPS the 141-module import whitelist and the transitive census. The environment is root b8153fb6f's LEAN_PATH
verbatim (own objects prepended). Only the direct suppliers are pinned (`spec/pins.py`)."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', 'af868319e:research/git_claude/actual_terminal_ray_block_interior/'
                             'source/GateTerminalRayBlockInterior.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`TerminalRayBlockInteriorTarget, `TerminalRayBlockInteriorRaw,
    `TerminalRayBlockInterior, `GateTerminalRayBlockInterior]''', '''#[`TerminalShadowChartPiecesTarget, `TerminalShadowChartPiecesRaw,
    `TerminalShadowChartPieces, `GateTerminalShadowChartPieces]''')
audit = audit.replace('`GateTerminalRayBlockInterior\n', '`GateTerminalShadowChartPieces\n')
assert 'GateTerminalRayBlockInterior' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualTerminalRayBlockInteriorProof.terminalRayBlockInteriorTarget_holds\n',
            '  let root := `Poincare4D.ActualTerminalShadowChartPiecesProof.terminalShadowChartPiecesTarget_holds\n')
audit = one(audit, '`Poincare4D.ActualTerminalRayBlockInteriorNext.terminalRayBlockInteriorTarget',
            '`Poincare4D.ActualTerminalShadowChartPiecesNext.terminalShadowChartPiecesTarget')
i = audit.index('  -- ONLY canonical imports (Poincare4D stable435, DG, Mathlib/core), the owned modules, and the EXACT sealed whitelist')
j = audit.index('  -- collaring-type names: allowed ONLY')
REQUIRED = [
    'Poincare4D.ActualTerminalCompactChartCover.terminalCompactChartTarget_holds',
    'Poincare4D.ActualTerminalCompactChartCover.nativeBand',
    'Poincare4D.ActualTerminalCompactChartCover.finite_chartIndex',
    'Poincare4D.ActualInteriorPhysicalReadouts.compact_readout_pieces',
    'Poincare4D.ActualInteriorPhysicalReadouts.interiorPhysicalReadoutTarget_holds',
    'Poincare4D.ActualTerminalShadowSmoothPieces.localPieces',
    'Poincare4D.ActualTerminalShadowSmoothPieces.outsideExtension_contDiff',
    'Poincare4D.ActualTerminalShadowSmoothPieces.outsideExtension_agrees',
    'Poincare4D.ActualTerminalShadowSmoothPieces.original_halves',
    'Poincare4D.ActualTerminalShadowSmoothPieces.original_stage_ray',
    'Poincare4D.ActualTerminalRayBlockInteriorProof.loop_halves',
    'Poincare4D.FiniteOrientationTransitions.chartMap',
    'Poincare4D.ActualStageBoundaryLayers.shadow',
]
audit = audit[:i] + '''  -- efficiency clause: no import whitelist or supplier census; only the DIRECT suppliers must be used
  let required : Array Name := #[''' + ',\n    '.join('`' + r for r in REQUIRED) + ''']
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import TerminalShadowChartPieces
import TerminalShadowChartPiecesRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-TERMINAL-SHADOW-CHART-PIECES.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`TerminalShadowChartPiecesTarget` and `TerminalShadowChartPiecesRaw`, the proof `TerminalShadowChartPieces`, and this
gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES the direct suppliers:
  - root b8153fb6f's native cover and `compact_readout_pieces`;
  - root 7f21f0039's smooth pieces, `original_halves` and `original_stage_ray`;
  - my af868319e `loop_halves`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

Per the contract's efficiency clause there is NO import whitelist and no transitive supplier census (see
af868319e for that). NOT claimed: changed `C_j` arcs, localization, framing, Whitney, DET, 4.3. -/

#print axioms Poincare4D.ActualTerminalShadowChartPiecesProof.terminalShadowChartPiecesTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualTerminalShadowChartPiecesGate
open Poincare4D.ActualTerminalShadowChartPiecesNext
open Poincare4D.ActualTerminalShadowChartPiecesProof (terminalShadowChartPiecesTarget_holds)

example : terminalShadowChartPiecesTarget := terminalShadowChartPiecesTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_terminalShadowChartPieces : terminalShadowChartPiecesTarget := terminalShadowChartPiecesTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw terminalShadowChartPiecesTarget_holds

end Poincare4D.ActualTerminalShadowChartPiecesGate

''' + audit
if __name__ == '__main__':
    open(os.path.join(src, 'GateTerminalShadowChartPieces.lean'), 'w').write(gate)
    print('ok', len(gate.splitlines()))
