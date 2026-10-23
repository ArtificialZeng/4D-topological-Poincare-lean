"""Generate source/GatePortPositiveRetiming.lean from my accepted negative-corner gate (1c05fca8c): strict frozen-target
collaring clause, exact upstream producer clause, with the private/generated counts and this scope's names."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', '1c05fca8c:research/git_claude/actual_stage_negative_corner/'
                             'source/GateStageNegativeCorner.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`StageNegativeCornerTarget, `StageNegativeCornerRaw, `StageNegativeCorner,
    `GateStageNegativeCorner]''', '''#[`PortPositiveRetimingTarget, `PortPositiveRetimingRaw,
    `PortPositiveRetiming, `GatePortPositiveRetiming]''')
audit = audit.replace('`GateStageNegativeCorner\n', '`GatePortPositiveRetiming\n')
assert 'GateStageNegativeCorner' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualStageNegativeCornerProof.stageNegativeCornerTarget_holds\n',
            '  let root := `Poincare4D.PortPositiveRetimingProof.portPositiveRetimingTarget_holds\n')
audit = one(audit, '  for t in [`Poincare4D.ActualStageNegativeCornerNext.stageNegativeCornerTarget] do',
            '  for t in [`Poincare4D.PortPositiveRetimingNext.portPositiveRetimingTarget] do')
audit = one(audit, '''      count := count + 1
''', '''      count := count + 1
      if isPrivateName n then privCount := privCount + 1
      if n.isInternalDetail then genCount := genCount + 1
''')
audit = one(audit, '''  let mut count : Nat := 0
''', '''  let mut count : Nat := 0
  let mut privCount : Nat := 0
  let mut genCount : Nat := 0
''')
audit = one(audit, '''  liftIO <| IO.println s!"COUNT\\t{count}"''', '''  liftIO <| IO.println s!"COUNT\\t{count}\\tprivate\\t{privCount}\\tgenerated\\t{genCount}"''')
i = audit.index("  -- root's live, unfrozen MC geometry module is NOT imported")
j = audit.index('  -- collaring-type names: allowed ONLY')
audit = audit[:i] + '''  -- root's live original-port ray module is NOT imported
  for m in [`OriginalPortRay] do
    if moduleNames.contains m then throwError "Unexpectedly imported live module: {m}"
    liftIO <| IO.println s!"NOT-IMPORTED\\t{m}"
  let required : Array Name := #[`Poincare4D.ActualPortRaySquare.homeomorph,
    `Poincare4D.ActualPortRaySquare.toSquare,
    `Poincare4D.ActualPortRaySquare.continuous_toSquare,
    `Poincare4D.ActualPortRaySquare.positive_coordinates,
    `Poincare4D.ActualPortRaySquare.time_zero,
    `Poincare4D.PortPositiveRetimingProof.symm_time_pos,
    `Poincare4D.PortPositiveRetimingProof.positiveSquare,
    `Poincare4D.PortPositiveRetimingProof.polar]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import PortPositiveRetiming
import PortPositiveRetimingRaw
import Lean

/-! Strict all-owned FINAL gate for CL-PORT-POSITIVE-RETIMING.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`PortPositiveRetimingTarget` and `PortPositiveRetimingRaw`, the proof `PortPositiveRetiming`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES root's proved square homeomorphism and `toSquare`, `positive_coordinates` and `time_zero`, together
  with my proved reverse positivity and the explicit polar map.
- Root's live `OriginalPortRay` is not imported.
- Collaring-type names: the frozen target contains none, and producer-closure names (if any) occur only via canonical
  `nodeBlock`.

NOT claimed: original block rays, full Stage MC, DET, Casson standardness. -/

#print axioms Poincare4D.PortPositiveRetimingProof.portPositiveRetimingTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.PortPositiveRetimingGate
open Poincare4D.PortPositiveRetimingNext
open Poincare4D.PortPositiveRetimingProof (portPositiveRetimingTarget_holds)

example : portPositiveRetimingTarget := portPositiveRetimingTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_portPositiveRetiming : portPositiveRetimingTarget := portPositiveRetimingTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw portPositiveRetimingTarget_holds

end Poincare4D.PortPositiveRetimingGate

''' + audit
open(os.path.join(src, 'GatePortPositiveRetiming.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
