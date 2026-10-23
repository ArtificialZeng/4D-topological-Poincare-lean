"""Generate source/PairExteriorOpenRetains.lean: the two projections of the proved EXTERIOR-OPEN theorem.
- `retains_original_box_cp3`: onto root's FROZEN `originalBoxCP3Target` (c4d061b8). It drops ONLY the retained LB-2
  laws and the new `hsingle3 → …` conjunct, so every premise and conclusion of root's theorem is preserved.
- `retains_pair_lower_block`: onto my FROZEN LB-2 `pairLowerBlockTarget` (94f7b1da)."""
import os
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
tgt = open(os.path.join(src, 'PairExteriorOpenTarget.lean')).read()
hdr = tgt[tgt.index('noncomputable section'):tgt.index('namespace Poincare4D.ActualPairExteriorOpenNext')]
OBT = '''  intro P _ _ _ _ U g f₀ f₁ u v N A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  obtain ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, ε₃, Φ, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, Os, Ts, h0,
    h02, hmeet⟩ := pairExteriorOpenTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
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
'''
ret = ('import PairExteriorOpen\n\n/-! CL-ACTUAL-PAIR-EXTERIOR-OPEN: the two projections (retention checks), in their own module. Audited as\n'
       'an OWNED module by `GatePairExteriorOpen`. -/\n\n' + hdr + '''namespace Poincare4D.ActualPairExteriorOpenRetains
open Poincare4D.ActualPairExteriorOpenProof (pairExteriorOpenTarget_holds)

/-- **Projection onto root's FROZEN `originalBoxCP3Target`**, dropping ONLY the retained LB-2 laws and the new
`hsingle3` conjunct. -/
theorem retains_original_box_cp3 : Poincare4D.ActualBoxCP3OriginalConsumer.originalBoxCP3Target := by
''' + OBT + '''  refine ⟨M, Mres, hM1, hM2, hM3, hM4, hM5, Φψ, hΦ1, hΦ2, hface, Gc, hG2, hG3, fun hone hgap => ?_⟩
  obtain ⟨y₃, hlaw, Gl, hl2, hl3, Zlow, Ψlow, hZlow, hext, -, -, -, -, hI2, hI3, hI23, hcpt, ΨZ, hZl, hZ2, hZ3, hJ,
    -⟩ := hnew hone hgap
  exact ⟨y₃, hlaw, Gl, hl2, hl3, Zlow, Ψlow, hZlow, hext, hI2, hI3, hI23, hcpt, ΨZ, hZl, hZ2, hZ3, hJ⟩

/-- **Projection onto my FROZEN LB-2 `pairLowerBlockTarget`**, dropping ONLY the produced-lower-block conjunct of the
given-`Ψ` branch. -/
theorem retains_pair_lower_block : Poincare4D.ActualPairLowerBlockNext.pairLowerBlockTarget := by
''' + OBT + '''  exact ⟨M, Mres, hM1, hM2, hM3, hM4, hM5, Φψ, hΦ1, hΦ2, hface, Gc, hG2, hG3⟩

end Poincare4D.ActualPairExteriorOpenRetains
''')
open(os.path.join(src, 'PairExteriorOpenRetains.lean'), 'w').write(ret)
print('ok', len(ret.splitlines()))
