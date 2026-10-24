"""Generate source/GateArcAnnulusBadDifference.lean from my accepted closed-readout gate (769544b3d, Gate-001):
exact upstream producer clause, private/generated counts, nodeBlock-only frozen-target collaring clause, this scope's
names.

This scope imports ONLY Mathlib. The gate therefore requires ZERO non-canonical imports besides the owned modules.

It requires the CURRENT arbitrary-set dimension API in the producer closure:
`DifferentiableOn.dimH_image_le`, `dense_compl_of_dimH_lt_finrank`, `dimH_iUnion`, `Real.dimH_univ_eq_finrank`.

It throws if a deprecated convex-only variant is in the closure: `ContDiffOn.dimH_image_le`,
`ContDiffOn.dense_compl_image_of_dimH_lt_finrank`, or `ContDiff.dense_compl_range_of_finrank_lt_finrank`."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', '769544b3d:research/git_claude/actual_closed_readout_transitions/'
                             'source/GateClosedReadoutTransitions.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''#[`ClosedReadoutTransitionsTarget, `ClosedReadoutTransitionsRaw,
    `ClosedReadoutTransitions, `GateClosedReadoutTransitions]''', '''#[`ArcAnnulusBadDifferenceTarget, `ArcAnnulusBadDifferenceRaw,
    `ArcAnnulusBadDifference, `GateArcAnnulusBadDifference]''')
audit = audit.replace('`GateClosedReadoutTransitions\n', '`GateArcAnnulusBadDifference\n')
assert 'GateClosedReadoutTransitions' not in audit
audit = one(audit, '  let root := `Poincare4D.ActualClosedReadoutTransitionsProof.closedReadoutTransitionsTarget_holds\n',
            '  let root := `Poincare4D.ActualArcAnnulusBadDifferenceProof.arcAnnulusBadDifferenceTarget_holds\n')
audit = one(audit, '`Poincare4D.ActualClosedReadoutTransitionsNext.closedReadoutTransitionsTarget',
            '`Poincare4D.ActualArcAnnulusBadDifferenceNext.arcAnnulusBadDifferenceTarget')
i = audit.index('  -- required sealed suppliers ARE imported')
j = audit.index('  -- collaring-type names: allowed ONLY')
REQUIRED = [
    'Poincare4D.ActualArcAnnulusBadDifferenceNext.badDifference',
    'Poincare4D.ActualArcAnnulusBadDifferenceNext.pointBad',
    'DifferentiableOn.dimH_image_le',
    'dense_compl_of_dimH_lt_finrank',
    'dimH_iUnion',
    'dimH_mono',
    'Real.dimH_univ_eq_finrank',
    'Dense.inter_open_nonempty',
    'finrank_euclideanSpace_fin',
    'Complex.finrank_real_complex',
]
FORBIDDEN = ['ContDiffOn.dimH_image_le', 'ContDiffOn.dense_compl_image_of_dimH_lt_finrank',
             'ContDiff.dense_compl_range_of_finrank_lt_finrank']
audit = audit[:i] + '''  -- ONLY canonical (Mathlib/core) imports besides the owned modules
  let canonRoots : Array Name := #[`Mathlib, `Lean, `Init, `Std, `Batteries, `Aesop, `Qq, `ProofWidgets,
    `ImportGraph, `LeanSearchClient, `Plausible, `Lake]
  for m in moduleNames do
    unless canonRoots.contains m.getRoot || owned.contains m do
      throwError "Non-canonical import: {m}"
  liftIO <| IO.println "IMPORTS\\tMathlib/core only"
  -- the deprecated convex-only dimension variants are NOT used
  let forbidden : Array Name := #[''' + ', '.join('`' + r for r in FORBIDDEN) + ''']
  for r in forbidden do
    if seen.contains r then throwError "The producer uses a deprecated convex-only variant {r}"
    liftIO <| IO.println s!"NOT-USED\\t{r}"
  let required : Array Name := #[''' + ',\n    '.join('`' + r for r in REQUIRED) + ''']
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import ArcAnnulusBadDifference
import ArcAnnulusBadDifferenceRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-ARC-ANNULUS-BAD-DIFFERENCE.

It audits ALL declarations of the owned modules, private and generated ones included: the frozen
`ArcAnnulusBadDifferenceTarget` and `ArcAnnulusBadDifferenceRaw`, the proof `ArcAnnulusBadDifference`, and this gate.

Axiom collection is TRANSITIVE. The audit THROWS on any of:
- a nonstandard axiom or an owned axiom;
- an owned unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure;
- any non-Mathlib/core import;
- a deprecated convex-only dimension variant in the producer closure.

- The REAL producer is compiled against the FROZEN `exactRaw`.
- The closure USES the frozen `badDifference`/`pointBad`, the current `DifferentiableOn.dimH_image_le`,
  `dense_compl_of_dimH_lt_finrank`, `dimH_iUnion`, `dimH_mono`, `Real.dimH_univ_eq_finrank`,
  `Dense.inter_open_nonempty` and the finrank computations.
- Collaring-type names (if any) occur only via canonical `nodeBlock`.

NOT claimed: the actual arcs or annular shadows, an ambient move, boundary preservation, Stage PS, 4.3, K4, DET. -/

#print axioms Poincare4D.ActualArcAnnulusBadDifferenceProof.arcAnnulusBadDifferenceTarget_holds

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualArcAnnulusBadDifferenceGate
open Poincare4D.ActualArcAnnulusBadDifferenceNext
open Poincare4D.ActualArcAnnulusBadDifferenceProof (arcAnnulusBadDifferenceTarget_holds)

example : arcAnnulusBadDifferenceTarget.{0, 0} := arcAnnulusBadDifferenceTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_arcAnnulusBadDifference : arcAnnulusBadDifferenceTarget.{0, 0} := arcAnnulusBadDifferenceTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw.{0, 0} arcAnnulusBadDifferenceTarget_holds

end Poincare4D.ActualArcAnnulusBadDifferenceGate

''' + audit
open(os.path.join(src, 'GateArcAnnulusBadDifference.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
