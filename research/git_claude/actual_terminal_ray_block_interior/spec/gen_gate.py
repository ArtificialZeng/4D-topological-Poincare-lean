"""Generate source/GateTerminalRayBlockInterior.lean from my accepted chart-isotopy gate (ba6b9c38b, Gate-001).

The kept parts are its:
- all-owned std3/safety audit;
- transitive closure;
- private/generated counts;
- nodeBlock-only collaring clause.

Its import policy is replaced by an EXACT whitelist of the 141 sealed non-canonical modules. These are root
7f21f0039's transitive chain, including my own sealed scopes. The list is in `spec/noncanonical_imports.txt`,
produced by the diagnostic probe `ImportsProbe` (owned modules removed).

The gate THROWS if:
- a whitelisted module is missing, or anything else is non-canonical;
- the producer closure misses a REQUIRED reused name;
- the closure contains the Stage retained-boundary LAW of root 9d285a504 (`ray_retained_iff`,
  `originalProduct_retained_iff`). This shows the block law is proved directly, not inferred from the Stage law."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
OWNED = ['TerminalRayBlockInteriorTarget', 'TerminalRayBlockInteriorRaw', 'TerminalRayBlockInterior',
         'GateTerminalRayBlockInterior']
WHITE = [l.strip() for l in open(os.path.join(here, 'noncanonical_imports.txt')) if l.strip() and l.strip() not in OWNED]
assert len(WHITE) == 141, len(WHITE)
g = subprocess.check_output(['git', '-C', REPO, 'show', 'ba6b9c38b:research/git_claude/actual_finite_chart_isotopy/'
                             'source/GateChartIsotopy.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`ChartIsotopyTarget, `ChartIsotopyRaw,
    `ChartIsotopy, `GateChartIsotopy]''', '''#[`TerminalRayBlockInteriorTarget, `TerminalRayBlockInteriorRaw,
    `TerminalRayBlockInterior, `GateTerminalRayBlockInterior]''')
audit = audit.replace('`GateChartIsotopy\n', '`GateTerminalRayBlockInterior\n')
assert 'GateChartIsotopy' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualFiniteChartIsotopyProof.finiteChartIsotopyTarget_holds\n',
            '  let root := `Poincare4D.ActualTerminalRayBlockInteriorProof.terminalRayBlockInteriorTarget_holds\n')
audit = one(audit, '`Poincare4D.ActualFiniteChartIsotopyNext.finiteChartIsotopyTarget',
            '`Poincare4D.ActualTerminalRayBlockInteriorNext.terminalRayBlockInteriorTarget')
i = audit.index('  -- ONLY canonical imports (Poincare4D stable435, DG, Mathlib/core)')
j = audit.index('  -- collaring-type names: allowed ONLY')
REQUIRED = [
    'Poincare4D.ActualTerminalShadowSmoothPieces.original_halves',
    'Poincare4D.ActualTerminalShadowSmoothPieces.localPhysicalRay_formula',
    'Poincare4D.ActualTerminalShadowSmoothPieces.outsideExtension_agrees',
    'Poincare4D.ActualTerminalShadowSmoothPieces.original_stage_ray',
    'Poincare4D.FiniteKinkBoundary.localInclusion_mem_iff',
    'Poincare4D.FiniteKinkBoundary.localBoundary_iff',
    'Poincare4D.FiniteKinkBoundary.outsideInclusion_mem_iff',
    'Poincare4D.FiniteKinkBoundary.outsideBoundary_iff',
    'Poincare4D.FiniteKinkBoundary.boundarySet',
    'Poincare4D.FiniteKinkGeneratorTubes.translation_norm_lt_outer',
    'Poincare4D.FiniteOrientationTransitions.exists_chartMap',
    'Poincare4D.FiniteOrientationTransitions.chartMap',
    'Poincare4D.FiniteKinkRetraction.homotopyFun',
    'Poincare4D.ExplicitFiniteGeneratorTubes.coreCircle',
    'Poincare4D.ActualFiniteStageRays.actualRay',
    'Poincare4D.ActualStageBoundaryLayers.shadow',
    'Set.Icc.coe_convexComb',
]
FORBIDDEN = [
    'Poincare4D.ActualNormalProductBoundary.ray_retained_iff',
    'Poincare4D.ActualNormalProductBoundary.originalProduct_retained_iff',
]
NOT_IMPORTED = ['NormalProductBoundaryMain', 'AuditTerminalShadowSmooth', 'SupportedTranslationMain',
                'CutoffIsotopyMain', 'FiniteChartAvoidanceMain', 'GateTerminalAttachingCircles']
wl = ''.join(('\n    ' if k % 4 == 0 else ' ') + '`' + m + ',' for k, m in enumerate(WHITE)).rstrip(',')
audit = audit[:i] + '''  -- ONLY canonical imports (Poincare4D stable435, DG, Mathlib/core), the owned modules, and the EXACT sealed whitelist
  let canonRoots : Array Name := #[`Poincare4D, `DifferentialGeometry, `Mathlib, `Lean, `Init, `Std, `Batteries,
    `Aesop, `Qq, `ProofWidgets, `ImportGraph, `LeanSearchClient, `Plausible, `Lake]
  -- the 141 sealed non-canonical modules of root 7f21f0039's transitive chain (incl. my own sealed scopes)
  let whitelist : Array Name := #[''' + wl + ''']
  for m in whitelist do
    unless moduleNames.contains m do throwError "Sealed supplier module not imported: {m}"
  liftIO <| IO.println s!"IMPORTED-SEALED\\t{whitelist.size}"
  let mut noncanon : Nat := 0
  for m in moduleNames do
    unless canonRoots.contains m.getRoot do
      noncanon := noncanon + 1
      unless owned.contains m || whitelist.contains m do
        throwError "Non-canonical import outside the exact whitelist: {m}"
  liftIO <| IO.println s!"IMPORTS\\tcanonical + owned + exact sealed whitelist; noncanonical={noncanon}"
  for m in [''' + ', '.join('`' + m for m in NOT_IMPORTED) + '''] do
    if moduleNames.contains m then throwError "Unexpectedly imported module: {m}"
    liftIO <| IO.println s!"NOT-IMPORTED\\t{m}"
  let required : Array Name := #[''' + ',\n    '.join('`' + r for r in REQUIRED) + ''']
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
  -- the block law is NOT inferred from root 9d285a504's Stage retained-boundary law
  for r in [''' + ',\n      '.join('`' + r for r in FORBIDDEN) + '''] do
    if seen.contains r then throwError "The producer uses the Stage retained-boundary law: {r}"
    liftIO <| IO.println s!"NOT-USED\\t{r}"
''' + audit[j:]
gate = '''import TerminalRayBlockInterior
import TerminalRayBlockInteriorRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-TERMINAL-RAY-BLOCK-INTERIOR.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`TerminalRayBlockInteriorTarget` and `TerminalRayBlockInteriorRaw`, the proof `TerminalRayBlockInterior`, and this
gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- an import that is not canonical, owned, or on the EXACT whitelist of 141 sealed modules (root 7f21f0039's
  transitive chain);
- use of the Stage retained-boundary law of root 9d285a504.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - root's `original_halves`, `localPhysicalRay_formula`, `outsideExtension_agrees` and `original_stage_ray`;
  - the canonical `FiniteKinkBoundary` membership/boundary iff lemmas;
  - `translation_norm_lt_outer` and `exists_chartMap`;
  - the original `homotopyFun`, `coreCircle`, `actualRay` and `shadow`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

NOT claimed: compact parameter / chart refinement (root), changed `C_j` arcs, localization, framing, Whitney, DET. -/

#print axioms Poincare4D.ActualTerminalRayBlockInteriorProof.terminalRayBlockInteriorTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualTerminalRayBlockInteriorGate
open Poincare4D.ActualTerminalRayBlockInteriorNext
open Poincare4D.ActualTerminalRayBlockInteriorProof (terminalRayBlockInteriorTarget_holds)

example : terminalRayBlockInteriorTarget := terminalRayBlockInteriorTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_terminalRayBlockInterior : terminalRayBlockInteriorTarget := terminalRayBlockInteriorTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw terminalRayBlockInteriorTarget_holds

end Poincare4D.ActualTerminalRayBlockInteriorGate

''' + audit
if __name__ == '__main__':
    open(os.path.join(src, 'GateTerminalRayBlockInterior.lean'), 'w').write(gate)
    print('ok', len(gate.splitlines()))
