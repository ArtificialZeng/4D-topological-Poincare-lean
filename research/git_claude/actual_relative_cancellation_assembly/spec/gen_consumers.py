"""Generate source/RelativeCancellationAssemblyRetains.lean (projection onto root's FROZEN X4a `pairRelativeTarget`,
dropping ONLY the new `C`) and source/GateRelativeCancellationAssembly.lean (from my accepted X3 gate 4bc896039 by
asserted single-occurrence edits)."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
tgt = open(os.path.join(src, 'RelativeCancellationAssemblyTarget.lean')).read()
hdr = tgt[tgt.index('noncomputable section'):tgt.index('namespace Poincare4D.ActualRelativeCancellationAssemblyNext')]

def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)

ret = ('import RelativeCancellationAssembly\n\n/-! The projection onto root\'s frozen X4a, in its own module. Audited as an OWNED module by\n'
       '`GateRelativeCancellationAssembly`. -/\n\n' + hdr + '''namespace Poincare4D.ActualRelativeCancellationAssemblyRetains
open Poincare4D.ActualRelativeCancellationAssemblyProof (relativeCancellationAssemblyTarget_holds)

/-- **Projection onto root's FROZEN X4a `pairRelativeTarget`**, dropping ONLY the new `C`. -/
theorem retains_pair_relative : Poincare4D.ActualPairReplacementRelativeNext.pairRelativeTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  obtain ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, ε₃, Φ, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, Os, Ts, h0,
    h02, hmeet⟩ := relativeCancellationAssemblyTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, ε₃, Φ, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, Os, Ts, h0,
    h02, ?_⟩
  intro y₀ m₀ h₀ ht ψ hK hE hO hU
  obtain ⟨ξ, Γ, R, e₂, e₃, Fh, Ehκ, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃, hsb, hF2, hE2, hEatt, hRt, hcap,
    hwh, hH0, hg, hends', ⟨a₂, a₃, law2, law3, hsq, Q, hQ2, hQ3, hΘ, Dtwo, hTop, hInc, hglue, Dthree, hsq3, hbase,
    hlb, hmoved⟩, hinc⟩ := hmeet y₀ m₀ h₀ ht ψ hK hE hO hU
  refine ⟨ξ, Γ, R, e₂, e₃, Fh, Ehκ, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃, hsb, hF2, hE2, hEatt, hRt, hcap,
    hwh, hH0, hg, hends', ⟨a₂, a₃, law2, law3, hsq, Q, hQ2, hQ3, hΘ, Dtwo, hTop, hInc, hglue, Dthree, hsq3, hbase,
    hlb, fun Ψ hΨ0 hΨ1 hΨc hΨc' hΨK => ?_⟩, hinc⟩
  obtain ⟨M, Mres, hM1, hM2, hM3, hM4, hM5, Φψ, hΦ1, hΦ2, hface, Gc, hG2, hG3, hnew⟩ := hmoved Ψ hΨ0 hΨ1 hΨc hΨc' hΨK
  refine ⟨M, Mres, hM1, hM2, hM3, hM4, hM5, Φψ, hΦ1, hΦ2, hface, Gc, hG2, hG3, fun hone hgap => ?_⟩
  obtain ⟨y₃, hlaw, Gl, hl2, hl3, Zlow, Ψlow, hZlow, hext, hcptZ, hendsZ, hlevZ, hfront, hI2, hI3, hI23, hcpt, ΨZ,
    hZl, hZ2, hZ3, hJ, hX⟩ := hnew hone hgap
  refine ⟨y₃, hlaw, Gl, hl2, hl3, Zlow, Ψlow, hZlow, hext, hcptZ, hendsZ, hlevZ, hfront, hI2, hI3, hI23, hcpt, ΨZ,
    hZl, hZ2, hZ3, hJ, fun hsingle3 => ?_⟩
  obtain ⟨hEZ, hcov, hopen, hrel, -⟩ := hX hsingle3
  exact ⟨hEZ, hcov, hopen, hrel⟩

end Poincare4D.ActualRelativeCancellationAssemblyRetains
''')
open(os.path.join(src, 'RelativeCancellationAssemblyRetains.lean'), 'w').write(ret)

g = subprocess.check_output(['git', '-C', REPO, 'show', '4bc896039:research/git_claude/actual_replacement_lower_identification/'
                             'source/GateReplacementLowerIdentification.lean']).decode()
ghdr = g[g.index('noncomputable section'):g.index('namespace Poincare4D.ActualReplacementLowerIdentificationGate')]
audit = g[g.index('/-! ## The audit, run LAST'):]
audit = one(audit, '''  let owned : Array Name := #[`ReplacementLowerIdentificationTarget, `ReplacementLowerIdentificationRaw,
    `ReplacementLowerTools, `ReplacementLowerIdentification, `ReplacementLowerIdentificationRetains,
    `GateReplacementLowerIdentification]''',
'''  let owned : Array Name := #[`RelativeCancellationAssemblyTarget, `RelativeCancellationAssemblyRaw,
    `RelativeCancellationAssembly, `RelativeCancellationAssemblyRetains, `GateRelativeCancellationAssembly]''')
audit = one(audit, '      | none => `GateReplacementLowerIdentification\n', '      | none => `GateRelativeCancellationAssembly\n')
audit = one(audit, '  let root := `Poincare4D.ActualReplacementLowerIdentificationProof.replacementLowerIdentificationTarget_holds\n',
            '  let root := `Poincare4D.ActualRelativeCancellationAssemblyProof.relativeCancellationAssemblyTarget_holds\n')
i = audit.index('  let required : Array Name := #[')
j = audit.index('  for r in required do')
audit = audit[:i] + '''  let required : Array Name := #[`Poincare4D.ActualPairReplacementRelativeProof.pairRelativeTarget_holds,
    `Poincare4D.ActualReplacementLowerTools.isClosedEmbedding_adjunctionLower_of_closed,
    `Poincare4D.RelativeMarkedTrace.collarDrop_of_le,
    `Poincare4D.AllStrataCommonCut.CutFamily.unionHomeomorph_trace,
    `Poincare4D.AllStrataCommonCut.CutFamily.unionHomeomorph_lower,
    `Poincare4D.FiniteCommonCriticalAttachments.CommonCrossing.ends,
    `Poincare4D.FiniteCommonCriticalAttachments.CommonCrossing.deep,
    `Topology.IsEmbedding.toHomeomorph]
''' + audit[j:]
gate = '''import RelativeCancellationAssemblyRetains
import RelativeCancellationAssemblyRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-RELATIVE-CANCELLATION-ASSEMBLY.

It audits ALL declarations of the owned modules:
- the frozen `RelativeCancellationAssemblyTarget` and `RelativeCancellationAssemblyRaw`;
- the proof `RelativeCancellationAssembly`;
- the projection `RelativeCancellationAssemblyRetains`;
- this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN raw consumer (`@exactRaw`).
- `retains_pair_relative`: the projection onto root's FROZEN X4a target, dropping ONLY `C`.
- The producer's closure USES root's X4a theorem as ONE black box, my X3 closed-embedding tool, the existing
  `collarDrop_of_le`, the per-end trace, and `CommonCrossing.ends`/`deep`.
- No regular-neighbourhood, collaring or transversality theorem name occurs in the closure.

NOT claimed: Whitney/DET, normalization, arbitrary simultaneous cancellation, infinite Casson, proper cancellation, the
SAME-W product. -/

#print axioms Poincare4D.ActualRelativeCancellationAssemblyProof.relativeCancellationAssemblyTarget_holds
#print axioms Poincare4D.ActualRelativeCancellationAssemblyRetains.retains_pair_relative

''' + ghdr + '''namespace Poincare4D.ActualRelativeCancellationAssemblyGate
open Poincare4D.ActualRelativeCancellationAssemblyNext
open Poincare4D.ActualRelativeCancellationAssemblyProof (relativeCancellationAssemblyTarget_holds)

example : relativeCancellationAssemblyTarget := relativeCancellationAssemblyTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_relativeCancellationAssembly : relativeCancellationAssemblyTarget :=
  relativeCancellationAssemblyTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw relativeCancellationAssemblyTarget_holds

end Poincare4D.ActualRelativeCancellationAssemblyGate

''' + audit
open(os.path.join(src, 'GateRelativeCancellationAssembly.lean'), 'w').write(gate)
print('ok', len(ret.splitlines()), len(gate.splitlines()))
