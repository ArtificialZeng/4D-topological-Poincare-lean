"""Generate source/GateExteriorPortRays.lean from my accepted annular gate (f8e988d4f): strict frozen-target collaring
clause, exact upstream producer clause, private/generated counts, this scope's names."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', 'f8e988d4f:research/git_claude/actual_multiport_annular_cover/'
                             'source/GateMultiportAnnular.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`MultiportAnnularTarget, `MultiportAnnularRaw,
    `MultiportAnnular, `GateMultiportAnnular]''', '''#[`ExteriorPortRaysTarget, `ExteriorPortRaysRaw,
    `ExteriorPortRays, `GateExteriorPortRays]''')
audit = audit.replace('`GateMultiportAnnular\n', '`GateExteriorPortRays\n')
assert 'GateMultiportAnnular' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualMultiportAnnularProof.annularCoverTarget_holds\n',
            '  let root := `Poincare4D.ActualExteriorPortRaysProof.exteriorPortRaysTarget_holds\n')
audit = one(audit, '  for t in [`Poincare4D.ActualMultiportAnnularNext.annularCoverTarget] do',
            '  for t in [`Poincare4D.ActualExteriorPortRaysNext.exteriorPortRaysTarget] do')
i = audit.index("  -- root's live original-port ray modules are NOT imported")
j = audit.index('  -- collaring-type names: allowed ONLY')
audit = audit[:i] + '''  -- root's live glued-ray module is NOT imported; no glued map is used or built
  for m in [`GlobalPortRayTarget] do
    if moduleNames.contains m then throwError "Unexpectedly imported live module: {m}"
    liftIO <| IO.println s!"NOT-IMPORTED\\t{m}"
  let required : Array Name := #[`Poincare4D.ActualKinkyBlockMappingCylinder.positiveRay_injective,
    `Poincare4D.ActualKinkyBlockMappingCylinder.positiveRay_cover,
    `Poincare4D.ActualKinkyBlockMappingCylinder.positiveRay_away,
    `Poincare4D.ActualOriginalPortRay.positivePortRay_cover,
    `Poincare4D.ActualOriginalPortRay.blockRay_positive_base_eq,
    `Poincare4D.ActualOriginalPortRay.widePositiveChart_not_negative,
    `Poincare4D.ActualPortRaySquare.outer_edge,
    `Poincare4D.ActualPortRaySquare.bijective_toSquare,
    `Poincare4D.ActualPortRaySquare.positive_coordinates,
    `Poincare4D.ActualMultiportAnnularProof.originalTube_eq_chart]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import ExteriorPortRays
import ExteriorPortRaysRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-EXTERIOR-PORT-RAYS.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`ExteriorPortRaysTarget` and `ExteriorPortRaysRaw`, the proof `ExteriorPortRays`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - the block mapping cylinder's `positiveRay` injectivity, cover and core-avoidance;
  - root's local `positivePortRay_cover`, `blockRay_positive_base_eq` and `widePositiveChart_not_negative`;
  - the square laws `outer_edge`, `bijective_toSquare` and `positive_coordinates`;
  - my annular `originalTube_eq_chart`.
- Root's live `GlobalPortRayTarget` (the glued map) is not imported.
- Collaring-type names: the frozen target contains none, and producer-closure names (if any) occur only via canonical
  `nodeBlock`.

NOT claimed: the glued global map, the full Stage MC, 4.3, infinite Casson, DET, the product. -/

#print axioms Poincare4D.ActualExteriorPortRaysProof.exteriorPortRaysTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualExteriorPortRaysGate
open Poincare4D.ActualExteriorPortRaysNext
open Poincare4D.ActualExteriorPortRaysProof (exteriorPortRaysTarget_holds)

example : exteriorPortRaysTarget := exteriorPortRaysTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_exteriorPortRays : exteriorPortRaysTarget := exteriorPortRaysTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw exteriorPortRaysTarget_holds

end Poincare4D.ActualExteriorPortRaysGate

''' + audit
open(os.path.join(src, 'GateExteriorPortRays.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
