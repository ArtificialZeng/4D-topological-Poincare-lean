"""Generate source/GateCorrectedFiniteAtlas.lean from my accepted assembly gate (afb918990) audit skeleton, with
this scope's owned modules, producer, required/avoided names."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
g = subprocess.check_output(['git', '-C', REPO, 'show', 'afb918990:research/git_claude/actual_relative_cancellation_assembly/'
                             'source/GateRelativeCancellationAssembly.lean']).decode()
audit = g[g.index('/-! ## The audit, run LAST'):]
def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)
audit = one(audit, '''  let owned : Array Name := #[`RelativeCancellationAssemblyTarget, `RelativeCancellationAssemblyRaw,
    `RelativeCancellationAssembly, `RelativeCancellationAssemblyRetains, `GateRelativeCancellationAssembly]''',
'''  let owned : Array Name := #[`CorrectedFiniteAtlasTarget, `CorrectedFiniteAtlasRaw, `CorrectedAtlasParent,
    `CorrectedAtlasChild, `CorrectedAtlasCommon, `CorrectedFiniteAtlas, `GateCorrectedFiniteAtlas]''')
audit = one(audit, '      | none => `GateRelativeCancellationAssembly\n', '      | none => `GateCorrectedFiniteAtlas\n')
audit = one(audit, '  let root := `Poincare4D.ActualRelativeCancellationAssemblyProof.relativeCancellationAssemblyTarget_holds\n',
            '  let root := `Poincare4D.ActualCorrectedFiniteAtlasProof.correctedFiniteAtlasTarget_holds\n')
i = audit.index('  -- no N5-discharging original producer')
j = audit.index('  -- no regular-neighbourhood / collaring')
audit = audit[:i] + '''  -- NOT routed through the OLD finite attachment (old chosen finite tubes) or its finished atlas
  let forbidden : Array Name := #[`Poincare4D.FiniteKinkAttachmentAtlas.exists_compatible_chart,
    `Poincare4D.FiniteKinkAttachmentAtlas.commonNewMap,
    `Poincare4D.FiniteKinkAttachmentAtlas.physicalBoundary,
    `Poincare4D.FiniteKinkActualChildren.attachMap,
    `Poincare4D.CoreFramedTubeBridge.reparamHomeomorph]
  for f in forbidden do
    unless env.contains f do throwError "Forbidden name not in the environment (typo guard): {f}"
    if seen.contains f then throwError "A forbidden producer is used: {f}"
    liftIO <| IO.println s!"AVOIDS\\t{f}"
  let required : Array Name := #[`Poincare4D.CoreFramedTubeBridge.explicitAttachMap,
    `Poincare4D.CoreFramedTubeBridge.correctedChildMark,
    `Poincare4D.ActualCorrectedAttachmentBoundary.retainedBoundary,
    `Poincare4D.ActualCorrectedAttachmentBoundary.injective_parentMark,
    `Poincare4D.ActualCorrectedAttachmentBoundary.childMark_mem_kept_iff,
    `Poincare4D.ActualCorrectedAttachmentBoundary.parentMark_mem_kept_iff,
    `Poincare4D.ExplicitPeriodicTube.isOpenEmbedding_interiorTube,
    `Poincare4D.BoundaryPeriodicTube.isOpenEmbedding_interiorTube,
    `Poincare4D.GlobalPlumbingInwardCollar.isOpenEmbedding_collarToSpace,
    `Poincare4D.ActualAttachmentBoundary.inwardCollar_mem_boundary_iff,
    `Poincare4D.FiniteCorrectedOuterMark.markingTwist_normal,
    `Poincare4D.OpenAdjunctionCoordinates.isOpenEmbedding_map,
    `Poincare4D.FiniteKinkAttachmentAtlas.exists_model_chart,
    `Poincare4D.FiniteKinkAttachmentAtlas.oldModelHomeomorph_boundary_iff,
    `Poincare4D.ActualAttachmentBoundary.exists_compatible_chart,
    `Poincare4D.AttachmentEdgeAtlas.edgeModel,
    `Poincare4D.FiniteKinkBoundary.exists_chart,
    `Poincare4D.AdjunctionOffTrace.point_cases]
  for r in required do
    unless seen.contains r do throwError "The producer does not use {r}"
    liftIO <| IO.println s!"USES\\t{r}"
''' + audit[j:]
gate = '''import CorrectedFiniteAtlas
import CorrectedFiniteAtlasRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-CORRECTED-FINITE-ATLAS.

It audits ALL declarations of the owned modules:
- the frozen `CorrectedFiniteAtlasTarget` and `CorrectedFiniteAtlasRaw`;
- `CorrectedAtlasParent`, `CorrectedAtlasChild` and `CorrectedAtlasCommon` (checkpoint b);
- `CorrectedFiniteAtlas` (checkpoint c);
- this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN raw consumer (`@exactRaw`).
- The producer closure USES: the explicit tubes and both tube collars (explicit and old chosen); the corrected twist
  formula; root's retained boundary and its mark lemmas; the canonical single-generator atlas with `edgeModel`; the
  finite blocks' own atlases; the generic off-trace cases.
- It AVOIDS the old finite attachment's atlas, its old chosen finite tubes and the trace reparametrization
  `reparamHomeomorph`.
- No regular-neighbourhood, collaring or transversality theorem name occurs in the closure.

NOT claimed: piecewise-smooth mapping-cylinder structure, annular shadows, prescribed Kirby zero-framing, the full actual
Stage, Lemma 4.3/4.4, DET, the product. -/

#print axioms Poincare4D.ActualCorrectedFiniteAtlasProof.correctedFiniteAtlasTarget_holds
#print axioms Poincare4D.ActualCorrectedFiniteAtlasProof.consequences

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open scoped Manifold
namespace Poincare4D.ActualCorrectedFiniteAtlasGate
open Poincare4D.ActualCorrectedFiniteAtlasNext
open Poincare4D.ActualCorrectedFiniteAtlasProof (correctedFiniteAtlasTarget_holds)

example : correctedFiniteAtlasTarget := correctedFiniteAtlasTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_correctedFiniteAtlas : correctedFiniteAtlasTarget := correctedFiniteAtlasTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw correctedFiniteAtlasTarget_holds

/-- The consequences on the SAME literal space and SAME `retainedBoundary`, all `n`, signs and counts. -/
theorem gate_consequences {n : ℕ} (sign : Fin n → Bool) (count : Fin n → ℕ) (childSign : ∀ k, Fin (count k) → Bool) :
    letI := Poincare4D.ActualCorrectedFiniteAtlasProof.chartedSpace sign count childSign
    (𝓡∂ 4).boundary (Poincare4D.CoreFramedTubeBridge.CorrectedNext sign count childSign) =
        Poincare4D.ActualCorrectedAttachmentBoundary.retainedBoundary sign count childSign ∧
      (𝓡∂ 4).interior (Poincare4D.CoreFramedTubeBridge.CorrectedNext sign count childSign) =
        (Poincare4D.ActualCorrectedAttachmentBoundary.retainedBoundary sign count childSign)ᶜ ∧
      IsManifold (𝓡∂ 4) 0 (Poincare4D.CoreFramedTubeBridge.CorrectedNext sign count childSign) :=
  Poincare4D.ActualCorrectedFiniteAtlasProof.consequences sign count childSign

end Poincare4D.ActualCorrectedFiniteAtlasGate

''' + audit
open(os.path.join(src, 'GateCorrectedFiniteAtlas.lean'), 'w').write(gate)
print('ok', len(gate.splitlines()))
