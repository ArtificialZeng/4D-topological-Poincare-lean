"""Generate the two consumers of the proved BOX-chart theorem.
- source/PairBoxChartRetains.lean: `retains_pair_lower_block`, the projection back onto the FROZEN LB-2 target. It
  drops ONLY the new conjunct.
- source/PairBoxChartConsumer.lean: the SAME-witness consumer `boxChartSameWitnessTarget`. It is the frozen BOX-chart
  body with the new conjunct's universal lower block turned into the lower block PRODUCED by the sibling LB-1/LB-2
  conjunct: under isolation and the window premise, there are `y₃`, `Gl`, `Zlow`, `Ψlow` with LB-2's laws AND the chart
  for the SAME `Φψ`/`G`. Every connective edit is an asserted single-occurrence edit."""
import os
here = os.path.dirname(os.path.abspath(__file__))
src = os.path.join(os.path.dirname(here), 'source')
tgt = open(os.path.join(src, 'PairBoxChartTarget.lean')).read()

def one(t, a, b):
    assert t.count(a) == 1, (a, t.count(a))
    return t.replace(a, b)

def cut(t, a):
    assert t.count(a) == 1, (a, t.count(a))
    return t.index(a)

I = ' ' * 34
hdr = tgt[cut(tgt, 'noncomputable section'):cut(tgt, 'namespace Poincare4D.ActualPairBoxChartNext')]
nsopen = tgt[cut(tgt, 'namespace Poincare4D.ActualPairBoxChartNext'):cut(tgt, '/-- **UNPROVED specification (CL-ACTUAL-PAIR-BOX-CHART).**')]
body = tgt[cut(tgt, 'def pairBoxChartTarget : Prop :=') + len('def pairBoxChartTarget : Prop :='):
           cut(tgt, 'end Poincare4D.ActualPairBoxChartNext')]

OBT = '''  intro P _ _ _ _ U g f₀ f₁ u v N A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  obtain ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, ε₃, Φ, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, Os, Ts, h0,
    h02, hmeet⟩ := pairBoxChartTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, ε₃, Φ, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, Os, Ts, h0,
    h02, ?_⟩
  intro y₀ m₀ h₀ ht ψ hK hE hO hU
  obtain ⟨ξ, Γ, R, e₂, e₃, Fh, Ehκ, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃, hsb, hF2, hE2, hEatt, hRt, hcap,
    hwh, hH0, hg, hends', ⟨a₂, a₃, law2, law3, hsq, Q, hQ2, hQ3, hΘ, Dtwo, hTop, hInc, hglue, Dthree, hsq3, hbase,
    hlb, hmoved⟩, hinc⟩ := hmeet y₀ m₀ h₀ ht ψ hK hE hO hU
  refine ⟨ξ, Γ, R, e₂, e₃, Fh, Ehκ, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃, hsb, hF2, hE2, hEatt, hRt, hcap,
    hwh, hH0, hg, hends', ⟨a₂, a₃, law2, law3, hsq, Q, hQ2, hQ3, hΘ, Dtwo, hTop, hInc, hglue, Dthree, hsq3, hbase,
    hlb, fun Ψ hΨ0 hΨ1 hΨc hΨc' hΨK => ?_⟩, hinc⟩
  obtain ⟨M, Mres, hM1, hM2, hM3, hM4, hM5, Φψ, hΦ1, hΦ2, hface, Gc, hG2, hG3, hbox⟩ := hmoved Ψ hΨ0 hΨ1 hΨc hΨc' hΨK
'''

# --- the projection back onto the FROZEN LB-2 target ---
ret = ('import PairBoxChart\n\n/-! CL-ACTUAL-PAIR-BOX-CHART: the expanded consumer (projection onto frozen LB-2), in its own module. It\n'
       'is audited as an OWNED module by `GatePairBoxChart`. -/\n\n' + hdr +
       '''namespace Poincare4D.ActualPairBoxChartRetains
open Poincare4D.ActualPairBoxChartProof (pairBoxChartTarget_holds)

/-- **Expanded consumer.** The BOX-chart target projects back onto LB-2's FROZEN `pairLowerBlockTarget` exactly,
dropping ONLY the new conjunct. -/
theorem retains_pair_lower_block : Poincare4D.ActualPairLowerBlockNext.pairLowerBlockTarget := by
''' + OBT + '''  exact ⟨M, Mres, hM1, hM2, hM3, hM4, hM5, Φψ, hΦ1, hΦ2, hface, Gc, hG2, hG3⟩

end Poincare4D.ActualPairBoxChartRetains
''')
open(os.path.join(src, 'PairBoxChartRetains.lean'), 'w').write(ret)

# --- the SAME-witness consumer: the universal lower block becomes the PRODUCED one ---
a = cut(body, I + '(∀ y₃ : {q : cellSpace F c₃ (.inl p₃)')
b = body.index('            -- EVERY MOVED attaching point of the index-three handle', a)
new = body[a:b]
new = one(new, I + '(∀ y₃ : {q : cellSpace F c₃ (.inl p₃)',
          I + '((∀ i : Index F c₂, i = Sum.inl p₂) → AdjacentGap U g f₀ f₁ (c₂ - η₂) c₂ →\n' + I +
          '  ∃ y₃ : {q : cellSpace F c₃ (.inl p₃)')
one_lines = [
    ('(H₂ (C₂.scales.cut.lowerCopy (y₃ q))).val = a₃ (m,w)) →\n', '(H₂ (C₂.scales.cut.lowerCopy (y₃ q))).val = a₃ (m,w)) ∧\n'),
    (I + '  ∀ Gl : (range', I + '  ∃ Gl : (range'),
    ('(ReferencePair.φ2 (Ec₂ (Dtwo.sourceEquiv q.val)) : StandardPair.Pt)) →\n',
     '(ReferencePair.φ2 (Ec₂ (Dtwo.sourceEquiv q.val)) : StandardPair.Pt)) ∧\n'),
    ('(ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q.val)) : StandardPair.Pt)) →\n',
     '(ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q.val)) : StandardPair.Pt)) ∧\n'),
    (I + '  ∀ (Zlow : Set (CappedCylinder (U:Set P)))', I + '  ∃ (Zlow : Set (CappedCylinder (U:Set P)))'),
    ('∃ h : y ∈ Zlow, (Ψlow ⟨y, h⟩).val = (Gl ⟨y, hy⟩).val) →\n', '∃ h : y ∈ Zlow, (Ψlow ⟨y, h⟩).val = (Gl ⟨y, hy⟩).val) ∧\n'),
]
for old, rep in one_lines:
    new = one(new, old, rep)
body_c = body[:a] + new + body[b:]
con = ('import PairBoxChart\n\n/-! CL-ACTUAL-PAIR-BOX-CHART: the SAME-witness consumer, in its own module. It is audited as an OWNED module\n'
       'by `GatePairBoxChart`. -/\n\n' + hdr + nsopen.replace('namespace Poincare4D.ActualPairBoxChartNext\n',
       'namespace Poincare4D.ActualPairBoxChartConsumer\n', 1) +
       '''/-- **The SAME-witness consumer (statement).** The frozen BOX-chart body, with the new conjunct's UNIVERSAL lower block
replaced by the lower block PRODUCED by the sibling LB-1/LB-2 conjunct. Under isolation and the window premise, and for
the GIVEN `Ψ`, there are `y₃`, `Gl`, `Zlow`, `Ψlow` with LB-2's laws AND the BOX chart for the SAME `Φψ`/`G`. -/
def boxChartSameWitnessTarget : Prop :=''' + body_c + '''
open Poincare4D.ActualPairBoxChartProof (pairBoxChartTarget_holds) in
/-- **The SAME-witness consumer, PROVED.** The lower block is the one the sibling LB-1/LB-2 conjunct produces, and the
chart is the new conjunct applied to it. -/
theorem boxChartSameWitness_holds : boxChartSameWitnessTarget := by
''' + OBT + '''  refine ⟨M, Mres, hM1, hM2, hM3, hM4, hM5, Φψ, hΦ1, hΦ2, hface, Gc, hG2, hG3, fun hone hgap => ?_⟩
  obtain ⟨y₃, hlaw, -, Gl, hl2, hl3, hblock⟩ := hlb hone
  obtain ⟨-, -, -, -, -, -, -, Zlow, Ψlow, -, -, -, -, -, hsub, -, -, -, -, hext, -⟩ := hblock hgap
  exact ⟨y₃, hlaw, Gl, hl2, hl3, Zlow, Ψlow, hsub, hext, hbox y₃ hlaw Gl hl2 hl3 Zlow Ψlow hsub hext⟩

end Poincare4D.ActualPairBoxChartConsumer
''')
open(os.path.join(src, 'PairBoxChartConsumer.lean'), 'w').write(con)
print('ok', len(ret.splitlines()), len(con.splitlines()))
