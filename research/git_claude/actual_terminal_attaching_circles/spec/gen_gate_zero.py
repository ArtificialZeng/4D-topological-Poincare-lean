"""Generate source/GateTerminalZeroTime.lean (second step) from this scope's first-package gate (b543a9ca8), with the
second-step owned modules, producer and USES list. The same boundary-layer NOT-IMPORTED clause and nodeBlock-only
frozen-target collaring clause are kept."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', 'b543a9ca8:research/git_claude/actual_terminal_attaching_circles/'
                             'source/GateTerminalAttachingCircles.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`TerminalAttachingCirclesTarget, `TerminalAttachingCirclesRaw,
    `TerminalAttachingCircles, `GateTerminalAttachingCircles]''', '''#[`TerminalZeroTimeTarget, `TerminalZeroTimeRaw,
    `TerminalZeroTime, `GateTerminalZeroTime]''')
audit = audit.replace('`GateTerminalAttachingCircles\n', '`GateTerminalZeroTime\n')
assert 'GateTerminalAttachingCircles' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualTerminalAttachingCirclesProof.terminalAttachingCirclesTarget_holds\n',
            '  let root := `Poincare4D.ActualTerminalZeroTimeProof.terminalZeroTimeCollisionTarget_holds\n')
audit = one(audit, '`Poincare4D.ActualTerminalAttachingCirclesNext.terminalAttachingCirclesTarget',
            '`Poincare4D.ActualTerminalZeroTimeNext.terminalZeroTimeCollisionTarget')
i = audit.index('  let required : Array Name := #[')
j = audit.index('  for r in required do')
audit = audit[:i] + '''  let required : Array Name := #[`Poincare4D.ActualFiniteStageRays.actualProjection,
    `Poincare4D.ActualFiniteStageRays.actualRay_zero,
    `Poincare4D.ActualFiniteStageRays.actualRay_local,
    `Poincare4D.ActualFiniteStageRays.localRay,
    `Poincare4D.ActualTerminalAttachingCirclesProof.localCircle,
    `Poincare4D.ExplicitFiniteGeneratorTubes.coreCircle,
    `Poincare4D.ExplicitFiniteGeneratorTubes.coreCircle_eq_original,
    `Poincare4D.FiniteKinkGeneratorTubes.coreProjection_first_half,
    `Poincare4D.FiniteKinkRetraction.homotopyFun,
    `Poincare4D.GlobalPlumbingRetraction.localHomotopy,
    `Poincare4D.TwoKinkGeneratorTubes.oldLocalCore,
    `Poincare4D.TwoKinkTubeGenerators.localHomotopy_one_realization,
    `Poincare4D.TwoKinkTubeGenerators.localCoordinates_zero_true,
    `Poincare4D.BoundaryLocalFlowbox.shear_zero_middle,
    `Poincare4D.TwoKinkTubeGenerators.polar_equal_retraction_zero,
    `Poincare4D.KinkyPlumbing.closedPlumbingHomeomorph,
    `Poincare4D.BoundaryPeriodicLocal.longitudinal,
    `AddCircle.coe_eq_coe_iff_of_mem_Ico]
''' + audit[j:]
gate = '''import TerminalZeroTime
import TerminalZeroTimeRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-TERMINAL-ATTACHING-CIRCLES, second step (the exact zero-time collision).

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`TerminalZeroTimeTarget` and `TerminalZeroTimeRaw`, the proof `TerminalZeroTime`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, an unsafe constant in the producer closure, or any imported boundary-layer
module.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - root's sealed `actualProjection`, `actualRay_zero`, `actualRay_local` and `localRay`, and my `localCircle`;
  - the original `coreCircle`/`coreCircle_eq_original`, `coreProjection_first_half`, `homotopyFun`,
    `localHomotopy` and `oldLocalCore`;
  - `localHomotopy_one_realization`, `localCoordinates_zero_true`, `shear_zero_middle`,
    `polar_equal_retraction_zero`, `closedPlumbingHomeomorph` and `longitudinal`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

NOT claimed: positive-sign ports, any replacement circle or ray, boundary layers/annuli, smooth/Kirby, 4.3, CH, DET. -/

#print axioms Poincare4D.ActualTerminalZeroTimeProof.terminalZeroTimeCollisionTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualTerminalZeroTimeGate
open Poincare4D.ActualTerminalZeroTimeNext
open Poincare4D.ActualTerminalZeroTimeProof (terminalZeroTimeCollisionTarget_holds)

example : terminalZeroTimeCollisionTarget := terminalZeroTimeCollisionTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_terminalZeroTime : terminalZeroTimeCollisionTarget := terminalZeroTimeCollisionTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw terminalZeroTimeCollisionTarget_holds

end Poincare4D.ActualTerminalZeroTimeGate

''' + audit
open(os.path.join(src, 'GateTerminalZeroTime.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
