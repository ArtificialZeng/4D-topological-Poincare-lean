"""Generate source/GateMultiportAnnular.lean from my accepted retiming gate (35ac5dce3): strict frozen-target
collaring clause, exact upstream producer clause, private/generated counts, this scope's names."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', '35ac5dce3:research/git_claude/port_positive_retiming/'
                             'source/GatePortPositiveRetiming.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`PortPositiveRetimingTarget, `PortPositiveRetimingRaw,
    `PortPositiveRetiming, `GatePortPositiveRetiming]''', '''#[`MultiportAnnularTarget, `MultiportAnnularRaw,
    `MultiportAnnular, `GateMultiportAnnular]''')
audit = audit.replace('`GatePortPositiveRetiming\n', '`GateMultiportAnnular\n')
assert 'GatePortPositiveRetiming' not in audit
audit = one(audit, '  let root := `Poincare4D.PortPositiveRetimingProof.portPositiveRetimingTarget_holds\n',
            '  let root := `Poincare4D.ActualMultiportAnnularProof.annularCoverTarget_holds\n')
audit = one(audit, '  for t in [`Poincare4D.PortPositiveRetimingNext.portPositiveRetimingTarget] do',
            '  for t in [`Poincare4D.ActualMultiportAnnularNext.annularCoverTarget] do')
i = audit.index("  -- root's live original-port ray module is NOT imported")
j = audit.index('  -- collaring-type names: allowed ONLY')
audit = audit[:i] + '''  -- root's live original-port ray modules are NOT imported; no rays are used
  for m in [`OriginalPortRay, `OriginalPortRayEnds] do
    if moduleNames.contains m then throwError "Unexpectedly imported live module: {m}"
    liftIO <| IO.println s!"NOT-IMPORTED\\t{m}"
  let required : Array Name := #[`Poincare4D.ActualMultiportCoreNDR.wideCharts_disjoint,
    `Poincare4D.ActualStageSpineRelativeCollapse.widePositiveChart,
    `Poincare4D.ActualStageSpineRelativeCollapse.isOpenEmbedding_widePositiveChart,
    `Poincare4D.ActualStageSpineRelativeCollapse.widePositiveChart_restrict,
    `Poincare4D.ActualStageSpineRelativeCollapse.exists_original_larger_radius,
    `Poincare4D.ActualAttachingCoreNDR.originalPositiveTube,
    `Poincare4D.ActualMultiportAnnularProof.annulusHomeomorph,
    `Poincare4D.ActualMultiportAnnularProof.annParam,
    `Poincare4D.ActualMultiportAnnularProof.inner_eq]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import MultiportAnnular
import MultiportAnnularRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-MULTIPORT-ANNULAR-COVER.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`MultiportAnnularTarget` and `MultiportAnnularRaw`, the proof `MultiportAnnular`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES root's existing `wideCharts_disjoint`, the actual `widePositiveChart` with its open-embedding and
  restriction laws, `exists_original_larger_radius` and `originalPositiveTube`, together with my explicit annulus
  homeomorphism.
- Root's live `OriginalPortRay`/`OriginalPortRayEnds` are not imported.
- Collaring-type names: the frozen target contains none, and producer-closure names (if any) occur only via canonical
  `nodeBlock`.

NOT claimed: rays, full Stage MC, smooth/Kirby structure, 4.3–5.1, infinite Casson, DET, the product. -/

#print axioms Poincare4D.ActualMultiportAnnularProof.annularCoverTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualMultiportAnnularGate
open Poincare4D.ActualMultiportAnnularNext
open Poincare4D.ActualMultiportAnnularProof (annularCoverTarget_holds)

example : annularCoverTarget := annularCoverTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_annularCover : annularCoverTarget := annularCoverTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw annularCoverTarget_holds

end Poincare4D.ActualMultiportAnnularGate

''' + audit
open(os.path.join(src, 'GateMultiportAnnular.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
