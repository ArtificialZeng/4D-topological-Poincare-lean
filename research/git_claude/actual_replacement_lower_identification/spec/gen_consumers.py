"""Generate source/ReplacementLowerIdentificationRetains.lean (projection onto my FROZEN X1 `pairExteriorOpenTarget`,
dropping ONLY the new `E`) and source/GateReplacementLowerIdentification.lean (from my accepted X1 gate b5013ab0b by
asserted single-occurrence edits)."""
import os, subprocess
REPO = '/Users/zeng/Lean4D-worktrees/claude-q'
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
tgt = open(os.path.join(src, 'ReplacementLowerIdentificationTarget.lean')).read()
hdr = tgt[tgt.index('noncomputable section'):tgt.index('namespace Poincare4D.ActualReplacementLowerIdentificationNext')]

def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)

ret = ('import ReplacementLowerIdentification\n\n/-! X3: the projection onto frozen X1, in its own module. Audited as an OWNED module by\n'
       '`GateReplacementLowerIdentification`. -/\n\n' + hdr + '''namespace Poincare4D.ActualReplacementLowerIdentificationRetains
open Poincare4D.ActualReplacementLowerIdentificationProof (replacementLowerIdentificationTarget_holds)

/-- **Projection onto my FROZEN X1 `pairExteriorOpenTarget`**, dropping ONLY the new identification `E`. -/
theorem retains_pair_exterior_open : Poincare4D.ActualPairExteriorOpenNext.pairExteriorOpenTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  obtain ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, ε₃, Φ, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, Os, Ts, h0,
    h02, hmeet⟩ := replacementLowerIdentificationTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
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
  obtain ⟨hEZ, hcov, hX1, -⟩ := hX hsingle3
  exact ⟨hEZ, hcov, hX1⟩

end Poincare4D.ActualReplacementLowerIdentificationRetains
''')
open(os.path.join(src, 'ReplacementLowerIdentificationRetains.lean'), 'w').write(ret)

g = subprocess.check_output(['git', '-C', REPO, 'show', 'b5013ab0b:research/git_claude/actual_pair_exterior_open/'
                             'source/GatePairExteriorOpen.lean']).decode()
ghdr = g[g.index('noncomputable section'):g.index('namespace Poincare4D.ActualPairExteriorOpenGate')]
audit = g[g.index('/-! ## The audit, run LAST'):]
audit = one(audit, '''  let owned : Array Name := #[`PairExteriorOpenTarget, `PairExteriorOpenRaw, `PairExteriorOpen,
    `PairExteriorOpenRetains, `GatePairExteriorOpen]''',
'''  let owned : Array Name := #[`ReplacementLowerIdentificationTarget, `ReplacementLowerIdentificationRaw,
    `ReplacementLowerTools, `ReplacementLowerIdentification, `ReplacementLowerIdentificationRetains,
    `GateReplacementLowerIdentification]''')
audit = one(audit, '      | none => `GatePairExteriorOpen\n', '      | none => `GateReplacementLowerIdentification\n')
audit = one(audit, '  let root := `Poincare4D.ActualPairExteriorOpenProof.pairExteriorOpenTarget_holds\n',
            '  let root := `Poincare4D.ActualReplacementLowerIdentificationProof.replacementLowerIdentificationTarget_holds\n')
i = audit.index('  let required : Array Name := #[')
j = audit.index('  for r in required do')
audit = audit[:i] + '''  let required : Array Name := #[`Poincare4D.ActualPairExteriorOpenProof.pairExteriorOpenTarget_holds,
    `Poincare4D.ActualReplacementLowerTools.isClosedEmbedding_adjunctionLower_of_closed,
    `DifferentialGeometry.Topology.isQuotientMap_adjunctionMk,
    `DifferentialGeometry.Topology.Manifold.Attachment.adjunctionCell_eq_lower_iff,
    `DifferentialGeometry.Topology.Manifold.Attachment.adjunctionLower_injective,
    `Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap,
    `isClosed_sum_iff, `isClosed_sigma_iff, `IsClosed.isClosedEmbedding_subtypeVal,
    `Topology.IsEmbedding.toHomeomorph]
''' + audit[j:]
gate = '''import ReplacementLowerIdentificationRetains
import ReplacementLowerIdentificationRaw
import Lean

/-! Strict all-owned FINAL gate for CL-ACTUAL-REPLACEMENT-LOWER-IDENTIFICATION (X3).

It audits ALL declarations of the owned modules:
- the frozen `ReplacementLowerIdentificationTarget` and `ReplacementLowerIdentificationRaw`;
- the tool `ReplacementLowerTools` and the proof `ReplacementLowerIdentification`;
- the projection `ReplacementLowerIdentificationRetains`;
- this gate.

Axiom collection is TRANSITIVE. The audit THROWS on a nonstandard axiom, an owned axiom, an owned
unsafe/partial/implementedBy declaration, or an unsafe constant in the producer closure.

- The REAL producer is compiled against the FROZEN raw consumer (`@exactRaw`).
- `retains_pair_exterior_open`: the projection onto my FROZEN X1 target, dropping ONLY `E`.
- The producer's closure USES my X1 theorem as ONE black box and the direct quotient closed-embedding route. Root's
  original cp3 theorem and the T1, whole3 and LB-1 theorems stay ABSENT.
- No regular-neighbourhood, collaring or transversality theorem name occurs in the closure.

NOT claimed: X4, cancellation, DET, Whitney discs, normalization, the product. -/

#print axioms Poincare4D.ActualReplacementLowerIdentificationProof.replacementLowerIdentificationTarget_holds
#print axioms Poincare4D.ActualReplacementLowerIdentificationRetains.retains_pair_exterior_open

''' + ghdr + '''namespace Poincare4D.ActualReplacementLowerIdentificationGate
open Poincare4D.ActualReplacementLowerIdentificationNext
open Poincare4D.ActualReplacementLowerIdentificationProof (replacementLowerIdentificationTarget_holds)

example : replacementLowerIdentificationTarget := replacementLowerIdentificationTarget_holds

/-- The gate's own named restatement of the producer (so the owned-module audit covers this gate). -/
theorem gate_replacementLowerIdentification : replacementLowerIdentificationTarget :=
  replacementLowerIdentificationTarget_holds

/-- The REAL producer through the FROZEN literal raw consumer. -/
example := @exactRaw replacementLowerIdentificationTarget_holds

end Poincare4D.ActualReplacementLowerIdentificationGate

''' + audit
open(os.path.join(src, 'GateReplacementLowerIdentification.lean'), 'w').write(gate)
print('ok', len(ret.splitlines()), len(gate.splitlines()))
