"""Generate source/GateGlobalPortNegative.lean from my accepted exterior gate (260f2fa89): strict frozen-target
collaring clause, exact upstream producer clause, private/generated counts, this scope's names."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', '260f2fa89:research/git_claude/actual_exterior_port_rays/'
                             'source/GateExteriorPortRays.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`ExteriorPortRaysTarget, `ExteriorPortRaysRaw,
    `ExteriorPortRays, `GateExteriorPortRays]''', '''#[`GlobalPortNegativeTarget, `GlobalPortNegativeRaw,
    `GlobalPortNegative, `GateGlobalPortNegative]''')
audit = audit.replace('`GateExteriorPortRays\n', '`GateGlobalPortNegative\n')
assert 'GateExteriorPortRays' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualExteriorPortRaysProof.exteriorPortRaysTarget_holds\n',
            '  let root := `Poincare4D.ActualGlobalPortNegativeProof.globalPortNegativeTarget_holds\n')
audit = one(audit, '  for t in [`Poincare4D.ActualExteriorPortRaysNext.exteriorPortRaysTarget] do',
            '  for t in [`Poincare4D.ActualGlobalPortNegativeNext.globalPortNegativeTarget] do')
i = audit.index("  -- root's live glued-ray module is NOT imported")
j = audit.index('  -- collaring-type names: allowed ONLY')
audit = audit[:i] + '''  -- root's in-development positive-injection module is NOT imported
  for m in [`GlobalPortRayPositive] do
    if moduleNames.contains m then throwError "Unexpectedly imported live module: {m}"
    liftIO <| IO.println s!"NOT-IMPORTED\\t{m}"
  let required : Array Name := #[`Poincare4D.ActualGlobalPortRay.globalRay,
    `Poincare4D.ActualGlobalPortRay.globalRay_exterior,
    `Poincare4D.ActualGlobalPortRay.globalProjection,
    `Poincare4D.ActualGlobalPortRay.globalRealization,
    `Poincare4D.ActualKinkyBlockMappingCylinder.blockRealization_negative_surjective,
    `Poincare4D.ActualKinkyBlockMappingCylinder.blockProjection_edge,
    `Poincare4D.ActualKinkyBlockMappingCylinder.blockRay_edge,
    `Poincare4D.ActualExteriorPortRaysProof.negative_mem_exterior,
    `Poincare4D.ActualMultiportAnnularProof.cut_eq]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import GlobalPortNegative
import GlobalPortNegativeRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-GLOBAL-PORT-NEGATIVE.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`GlobalPortNegativeTarget` and `GlobalPortNegativeRaw`, the proof `GlobalPortNegative`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - root's actual `globalRay`/`globalProjection`/`globalRealization` and `globalRay_exterior`;
  - the old block `blockRealization_negative_surjective`, `blockProjection_edge` and `blockRay_edge`;
  - my `negative_mem_exterior` and `cut_eq`.
- Root's in-development `GlobalPortRayPositive` is not imported.
- Collaring-type names: the frozen target contains none, and producer-closure names (if any) occur only via canonical
  `nodeBlock`.

NOT claimed: positive injection or the global homeomorphism (root), the all-height Stage MC, smooth/Kirby, infinite
Casson/DET/product. -/

#print axioms Poincare4D.ActualGlobalPortNegativeProof.globalPortNegativeTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualGlobalPortNegativeGate
open Poincare4D.ActualGlobalPortNegativeNext
open Poincare4D.ActualGlobalPortNegativeProof (globalPortNegativeTarget_holds)

example : globalPortNegativeTarget := globalPortNegativeTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_globalPortNegative : globalPortNegativeTarget := globalPortNegativeTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw globalPortNegativeTarget_holds

end Poincare4D.ActualGlobalPortNegativeGate

''' + audit
open(os.path.join(src, 'GateGlobalPortNegative.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
