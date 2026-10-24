"""Generate source/GateChartSupportedExtension.lean from my accepted GP-a gate (110cc9b61, Gate-001): exact upstream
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
g = subprocess.check_output(['git', '-C', REPO, 'show', '110cc9b61:research/git_claude/actual_arc_annulus_bad_difference/'
                             'source/GateArcAnnulusBadDifference.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`ArcAnnulusBadDifferenceTarget, `ArcAnnulusBadDifferenceRaw,
    `ArcAnnulusBadDifference, `GateArcAnnulusBadDifference]''', '''#[`ChartSupportedExtensionTarget, `ChartSupportedExtensionRaw,
    `ChartSupportedExtension, `GateChartSupportedExtension]''')
audit = audit.replace('`GateArcAnnulusBadDifference\n', '`GateChartSupportedExtension\n')
assert 'GateArcAnnulusBadDifference' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualArcAnnulusBadDifferenceProof.arcAnnulusBadDifferenceTarget_holds\n',
            '  let root := `Poincare4D.ActualFiniteChartSupportedExtensionProof.finiteChartSupportedExtensionTarget_holds\n')
audit = one(audit, '`Poincare4D.ActualArcAnnulusBadDifferenceNext.arcAnnulusBadDifferenceTarget',
            '`Poincare4D.ActualFiniteChartSupportedExtensionNext.finiteChartSupportedExtensionTarget')
i = audit.index('  -- ONLY canonical (Mathlib/core) imports')
j = audit.index('  -- collaring-type names: allowed ONLY')
REQUIRED = [
    'DifferentialGeometry.Topology.exists_homeomorph_extension_of_isOpenEmbedding',
    'Poincare4D.FiniteOrientationTransitions.chartMap',
    'Poincare4D.FiniteOrientationTransitions.sourceSet',
    'Poincare4D.FiniteOrientationTransitions.isOpenEmbedding_chartMap',
    'Poincare4D.FiniteOrientationTransitions.isOpen_sourceSet',
    'Poincare4D.FiniteOrientationTransitions.chartMap_not_mem_boundary',
    'Poincare4D.FiniteOrientationTransitions.exists_chartMap',
    'Poincare4D.FiniteKinkBoundary.boundarySet',
    'Homeomorph.subtype',
    'Subtype.isCompact_iff',
    'closure_minimal',
]
audit = audit[:i] + '''  -- ONLY canonical imports (Poincare4D stable435, DG, Mathlib/core) besides the owned modules
  let canonRoots : Array Name := #[`Poincare4D, `DifferentialGeometry, `Mathlib, `Lean, `Init, `Std, `Batteries,
    `Aesop, `Qq, `ProofWidgets, `ImportGraph, `LeanSearchClient, `Plausible, `Lake]
  for m in moduleNames do
    unless canonRoots.contains m.getRoot || owned.contains m do
      throwError "Non-canonical import: {m}"
  liftIO <| IO.println "IMPORTS\\tcanonical only (Poincare4D/DG/Mathlib/core)"
  for m in [`SupportedTranslationMain, `SupportedTranslationCore, `SupportedTranslationTarget,
      `FiniteInteriorSmoothMain] do
    if moduleNames.contains m then throwError "Unexpectedly imported module: {m}"
    liftIO <| IO.println s!"NOT-IMPORTED\\t{m}"
  let required : Array Name := #[''' + ',\n    '.join('`' + r for r in REQUIRED) + ''']
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import ChartSupportedExtension
import ChartSupportedExtensionRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-FINITE-CHART-SUPPORTED-EXTENSION.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`ChartSupportedExtensionTarget` and `ChartSupportedExtensionRaw`, the proof `ChartSupportedExtension`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- a non-canonical import (including root's GP-b and interior-atlas scopes).

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES:
  - DG's `exists_homeomorph_extension_of_isOpenEmbedding`, reused;
  - the canonical `chartMap`, `sourceSet`, `isOpenEmbedding_chartMap`, `isOpen_sourceSet`,
    `chartMap_not_mem_boundary` and `exists_chartMap`;
  - `FiniteKinkBoundary.boundarySet`, `Homeomorph.subtype`, `Subtype.isCompact_iff` and `closure_minimal`.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

NOT claimed: an unconditional ambient move, Stage PS, framing, changed `C_j` arcs, 4.3, DET. -/

#print axioms Poincare4D.ActualFiniteChartSupportedExtensionProof.finiteChartSupportedExtensionTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteChartSupportedExtensionGate
open Poincare4D.ActualFiniteChartSupportedExtensionNext
open Poincare4D.ActualFiniteChartSupportedExtensionProof (finiteChartSupportedExtensionTarget_holds)

example : finiteChartSupportedExtensionTarget := finiteChartSupportedExtensionTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_finiteChartSupportedExtension : finiteChartSupportedExtensionTarget :=
  finiteChartSupportedExtensionTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw finiteChartSupportedExtensionTarget_holds

end Poincare4D.ActualFiniteChartSupportedExtensionGate

''' + audit
open(os.path.join(src, 'GateChartSupportedExtension.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
