"""Generate source/GateChartIsotopy.lean from my accepted chart-extension gate (cd351e59a, Gate-001), which derives
from my GP-a gate (110cc9b61, Gate-001): exact upstream
producer clause, private/generated counts, nodeBlock-only frozen-target collaring clause, this scope's names.

This scope imports ONLY canonical code (`Poincare4D` stable435, DG, Mathlib/core). The gate throws on any other
import, which in particular excludes:
- root's GP-b scope `actual_supported_translation` (`SupportedTranslation*`, `AuditSupportedTranslation`);
- root's interior smooth atlas (`FiniteInteriorSmooth*`).

It requires DG's `exists_homeomorph_extension_of_isOpenEmbedding` in the producer closure; it is reused, not
rewritten."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', 'cd351e59a:research/git_claude/actual_finite_chart_supported_extension/'
                             'source/GateChartSupportedExtension.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`ChartSupportedExtensionTarget, `ChartSupportedExtensionRaw,
    `ChartSupportedExtension, `GateChartSupportedExtension]''', '''#[`ChartIsotopyTarget, `ChartIsotopyRaw,
    `ChartIsotopy, `GateChartIsotopy]''')
audit = audit.replace('`GateChartSupportedExtension\n', '`GateChartIsotopy\n')
assert 'GateChartSupportedExtension' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualFiniteChartSupportedExtensionProof.finiteChartSupportedExtensionTarget_holds\n',
            '  let root := `Poincare4D.ActualFiniteChartIsotopyProof.finiteChartIsotopyTarget_holds\n')
audit = one(audit, '`Poincare4D.ActualFiniteChartSupportedExtensionNext.finiteChartSupportedExtensionTarget',
            '`Poincare4D.ActualFiniteChartIsotopyNext.finiteChartIsotopyTarget')
i = audit.index('  -- ONLY canonical imports (Poincare4D stable435, DG, Mathlib/core)')
j = audit.index('  -- collaring-type names: allowed ONLY')
REQUIRED = [
    'DifferentialGeometry.Topology.exists_homeomorph_extension_family_of_isOpenEmbedding',
    'Poincare4D.ActualFiniteChartSupportedExtensionProof.restrict',
    'Poincare4D.ActualFiniteChartSupportedExtensionProof.preserve_iff',
    'Poincare4D.ActualFiniteChartSupportedExtensionProof.isCompact_preimage',
    'Poincare4D.FiniteOrientationTransitions.chartMap',
    'Poincare4D.FiniteOrientationTransitions.isOpenEmbedding_chartMap',
    'Poincare4D.FiniteOrientationTransitions.chartMap_not_mem_boundary',
    'Poincare4D.FiniteKinkBoundary.boundarySet',
    'Topology.IsInducing.subtypeVal',
    'closure_minimal',
]
audit = audit[:i] + '''  -- ONLY canonical imports (Poincare4D stable435, DG, Mathlib/core) besides the owned modules
  let canonRoots : Array Name := #[`Poincare4D, `DifferentialGeometry, `Mathlib, `Lean, `Init, `Std, `Batteries,
    `Aesop, `Qq, `ProofWidgets, `ImportGraph, `LeanSearchClient, `Plausible, `Lake]
  -- the ONLY non-canonical modules allowed: my sealed chart extension (cd351e59a)
  let whitelist : Array Name := #[`ChartSupportedExtension, `ChartSupportedExtensionTarget]
  for m in whitelist do
    unless moduleNames.contains m do throwError "Sealed supplier module not imported: {m}"
    liftIO <| IO.println s!"IMPORTED-SEALED\\t{m}"
  for m in moduleNames do
    unless canonRoots.contains m.getRoot || owned.contains m || whitelist.contains m do
      throwError "Non-canonical import: {m}"
  liftIO <| IO.println "IMPORTS\\tcanonical + my sealed ChartSupportedExtension only"
  for m in [`SupportedTranslationMain, `SupportedTranslationCore, `SupportedTranslationTarget,
      `FiniteInteriorSmoothMain, `GateChartSupportedExtension] do
    if moduleNames.contains m then throwError "Unexpectedly imported module: {m}"
    liftIO <| IO.println s!"NOT-IMPORTED\\t{m}"
  let required : Array Name := #[''' + ',\n    '.join('`' + r for r in REQUIRED) + ''']
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import ChartIsotopy
import ChartIsotopyRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-FINITE-CHART-ISOTOPY.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen `ChartIsotopyTarget`
and `ChartIsotopyRaw`, the proof `ChartIsotopy`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- any import other than canonical code and my sealed `ChartSupportedExtension*`; root's GP-b/cutoff and the interior
  atlas are excluded.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - DG `exists_homeomorph_extension_family_of_isOpenEmbedding`, reused;
  - my sealed `restrict`/`preserve_iff`/`isCompact_preimage`;
  - the canonical `chartMap`, `isOpenEmbedding_chartMap` and `chartMap_not_mem_boundary`;
  - `FiniteKinkBoundary.boundarySet`, `IsInducing.subtypeVal` and `closure_minimal`.

NOT claimed: the local isotopy (root's cutoff), glued Stage, corrected `C_j`, Whitney, DET. -/

#print axioms Poincare4D.ActualFiniteChartIsotopyProof.finiteChartIsotopyTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteChartIsotopyGate
open Poincare4D.ActualFiniteChartIsotopyNext
open Poincare4D.ActualFiniteChartIsotopyProof (finiteChartIsotopyTarget_holds)

example : finiteChartIsotopyTarget := finiteChartIsotopyTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_finiteChartIsotopy : finiteChartIsotopyTarget := finiteChartIsotopyTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw finiteChartIsotopyTarget_holds

end Poincare4D.ActualFiniteChartIsotopyGate

''' + audit
open(os.path.join(src, 'GateChartIsotopy.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
