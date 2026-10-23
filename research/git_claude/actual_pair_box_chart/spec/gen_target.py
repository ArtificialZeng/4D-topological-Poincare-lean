"""Generate the FROZEN Target/Raw and the input-inhabitance statement of CL-ACTUAL-PAIR-BOX-CHART from the frozen LB-2
target (freeze cbeb05a6a, sha256 94f7b1da…). The LB-2 statement body is kept LITERALLY, with ONE new conjunct inside
the GIVEN-`Ψ` branch, right after `G`'s two chart laws, so `M`, `Mres`, `Φψ` and `G` are the SAME bound witnesses.

The lower block enters universally: for EVERY `y₃`, `Gl`, `Zlow`, `Ψlow`, `hZlow` satisfying LB-2's own laws (cut
VERBATIM from the frozen LB-2 conjunct), in particular the produced ones. `spec/TARGET_DELTA.diff` is the delta.

The inhabitance statement `boxChartInputsTarget` is the SAME LB-2 body with the LB-1/LB-2 conjunct replaced by exactly
the new conjunct's hypothesis bundle (existentially, under isolation and the window premise). It is proved from LB-2
at freeze time, so the hypotheses are inhabited by LB-2's SAME-telescope outputs."""
import difflib, hashlib, os
SRC = '/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_pair_lower_block/source/PairLowerBlockTarget.lean'
SHA = '94f7b1da4d9faafa7b3de5e2c877a4d0476f7d4468f057d27b27f841e2ba726f'
here = os.path.dirname(os.path.abspath(__file__))
out = os.path.join(here, '..', 'source')
raw_bytes = open(SRC, 'rb').read()
assert hashlib.sha256(raw_bytes).hexdigest() == SHA, 'LB-2 target drift'
lb2 = raw_bytes.decode()

def cut(t, a):
    assert t.count(a) == 1, (a, t.count(a))
    return t.index(a)

def one(t, old, new):
    assert t.count(old) == 1, (old, t.count(old))
    return t.replace(old, new)

def between(t, a, b):
    i = cut(t, a) + len(a)
    j = t.index(b, i)
    return t[i:j]

W = 'CappedCylinder (U:Set P)'
LAM = ('{q : cellSpace F c₃ (.inl p₃) // onFace F c₃ (.inl p₃) q ∧\n'
       '                                  (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q)) : StandardPair.Pt) ∈ slab StandardPair.Base}')
assert LAM in lb2
BOX = '{p : StandardPair.Pt | p ∈ slab StandardPair.Base ∧ ‖p.1.1‖ ≤ 2 ∧ ‖p.1.2‖ ≤ 2}'
ATTPSI = '((H₂.trans (Mres.trans H₂.symm)) ∘ (⇑L.symm ∘ C₃.scales.cut.attaching))'
J2 = '(Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ' + ATTPSI + ' (C₂.scales.cut.cellCopy ⟨.inl p₂, q⟩))).val'
J3 = '(Φψ (adjunctionCell C₃.scales.cut.inclusion ' + ATTPSI + ' ⟨.inl p₃, q⟩)).val'
assert J2 in lb2 and J3 in lb2, 'G source maps drift'
JLOW = ('(Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ' + ATTPSI +
        ' (C₂.scales.cut.lowerCopy ⟨x.val, hZlow x.property⟩))).val')
ZSET = ('(range (fun x : Zlow => ' + JLOW + ') ∪\n'
        '                                      range (fun q : cellSpace F c₂ (.inl p₂) => ' + J2 + ') ∪\n'
        '                                      range (fun q : cellSpace F c₃ (.inl p₃) => ' + J3 + ') : Set (' + W + '))')
P2 = '(ReferencePair.φ2 (Ec₂ (Dtwo.sourceEquiv q)) : StandardPair.Pt)'
P3 = '(ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q)) : StandardPair.Pt)'

# --- LB-2's own laws, VERBATIM ---
HYPLAW = between(lb2, '                              -- every slab-side moved attaching point IS a `C₂` lower copy of the literal point `y₃ q`\n',
                 ' ∧\n                              -- the two literal pieces meet EXACTLY along the model incidence')
GLTYPE = between(lb2, '                              ∃ Gl : ', ',\n                                (∀ q : {q : cellSpace F c₂ (.inl p₂)')
LAW2 = between(lb2, GLTYPE + ',\n', ' ∧\n                                (∀ q : {q : cellSpace F c₃ (.inl p₃) // onFace F c₃ (.inl p₃) q ∧\n'
               '                                  (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q)) : StandardPair.Pt) ∈ slab StandardPair.Base},\n'
               '                                  (Gl ⟨(y₃ q).val')
LAW3 = between(lb2, LAW2 + ' ∧\n', ' ∧\n                                -- NEW (LB-2): the LOWER BLOCK.')
HEXT = between(lb2, '                                    -- `Ψlow` EXTENDS LB-1\'s `Gl`\n',
               ' ∧\n                                    -- frontier: the part over the OPEN box')
for name, txt in [('HYPLAW', HYPLAW), ('GLTYPE', GLTYPE), ('LAW2', LAW2), ('LAW3', LAW3), ('HEXT', HEXT)]:
    assert txt.strip() and lb2.count(txt) >= 1, name
assert HYPLAW.lstrip().startswith('(∀ (q : ') and 'a₃ (m,w))' in HYPLAW
assert GLTYPE.startswith('(range (fun q : {q : cellSpace F c₂')
assert LAW2.lstrip().startswith('(∀ q : {q : cellSpace F c₂') and LAW3.lstrip().startswith('(∀ q : {q : cellSpace F c₃')
assert HEXT.lstrip().startswith('(∀ (y : CappedCylinder (U:Set P)) (hy : y ∈')
assert 'Zlow ⊆ C₂.scales.cut.lowerSet' in lb2

# --- header: LB-2's imports/opens, then a new namespace ---
header = lb2[:cut(lb2, 'namespace Poincare4D.ActualPairLowerBlockNext')]
header = one(header, 'import LowerAttachingConfigurationTarget\n', 'import PairLowerBlockTarget\n')
nsopen = lb2[cut(lb2, 'namespace Poincare4D.ActualPairLowerBlockNext'):
             cut(lb2, '/-- **UNPROVED specification (CL-ACTUAL-PAIR-LOWER-BLOCK, LB-2).**')]
nsopen = one(nsopen, 'namespace Poincare4D.ActualPairLowerBlockNext\n', 'namespace Poincare4D.ActualPairBoxChartNext\n')
body = lb2[cut(lb2, 'def pairLowerBlockTarget : Prop :=') + len('def pairLowerBlockTarget : Prop :='):
           cut(lb2, 'end Poincare4D.ActualPairLowerBlockNext')]

# --- the NEW conjunct, after `G`'s two chart laws ---
GEND = '''                                      (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q)) : StandardPair.Pt)))) ∧
            -- EVERY MOVED attaching point of the index-three handle'''
I = ' ' * 34
NEW = '''                                      (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q)) : StandardPair.Pt)) ∧
''' + I + '''-- NEW (BOX CHART). The SAME `Φψ` PLACES the lower block: `jlow x = Φψ (lower₃ (C₂.lowerCopy x))`. For the
''' + I + '''-- lower block of the SAME LB-1/LB-2 conjunct — EVERY `y₃`, `Gl`, `Zlow`, `Ψlow` with LB-2's own laws, the produced
''' + I + '''-- ones in particular — `Z = jlow (Zlow) ∪ j₂ ∪ j₃` (`j₂`, `j₃` = `G`'s two source maps) is charted onto
''' + I + '''-- `BOX ∪ H2 ∪ H3` on EVERY complete original parameter.
''' + I + '''(∀ y₃ : ''' + LAM + ''' → C₂.scales.cut.lowerSet,
''' + I + '''  ''' + HYPLAW.strip() + ''' →
''' + I + '''  ∀ Gl : ''' + GLTYPE + ''',
''' + I + '''  ''' + LAW2.strip() + ''' →
''' + I + '''  ''' + LAW3.strip() + ''' →
''' + I + '''  ∀ (Zlow : Set (''' + W + ''')) (Ψlow : Zlow ≃ₜ (''' + BOX + ''' : Set StandardPair.Pt))
''' + I + '''    (hZlow : Zlow ⊆ C₂.scales.cut.lowerSet),
''' + I + '''  ''' + HEXT.strip() + ''' →
''' + I + '''    -- the EXACT intersections of the three placed pieces
''' + I + '''    (∀ (x : Zlow) (q : cellSpace F c₂ (.inl p₂)), ''' + JLOW + ''' = ''' + J2 + ''' ↔
''' + I + '''      (Ψlow x).val = ''' + P2 + ''') ∧
''' + I + '''    (∀ (x : Zlow) (q : cellSpace F c₃ (.inl p₃)), ''' + JLOW + ''' = ''' + J3 + ''' ↔
''' + I + '''      (Ψlow x).val = ''' + P3 + ''') ∧
''' + I + '''    (∀ (q' : cellSpace F c₂ (.inl p₂)) (q : cellSpace F c₃ (.inl p₃)),
''' + I + '''      (Φψ (adjunctionLower (i := C₃.scales.cut.inclusion) ''' + ATTPSI + ''' (C₂.scales.cut.cellCopy ⟨.inl p₂, q'⟩))).val = ''' + J3 + ''' ↔
''' + I + '''      (ReferencePair.φ2 (Ec₂ (Dtwo.sourceEquiv q')) : StandardPair.Pt) = ''' + P3 + ''') ∧
''' + I + '''    IsCompact ''' + ZSET + ''' ∧
''' + I + '''    ∃ ΨZ : ''' + ZSET + ''' ≃ₜ
''' + I + '''        (''' + BOX + ''' ∪ StandardPair.H2 ∪ StandardPair.H3 : Set StandardPair.Pt),
''' + I + '''      (∀ x : Zlow, (ΨZ ⟨''' + JLOW + ''', Or.inl (Or.inl ⟨x, rfl⟩)⟩).val = (Ψlow x).val) ∧
''' + I + '''      (∀ q : cellSpace F c₂ (.inl p₂), (ΨZ ⟨''' + J2 + ''', Or.inl (Or.inr ⟨q, rfl⟩)⟩).val = ''' + P2 + ''') ∧
''' + I + '''      (∀ q : cellSpace F c₃ (.inl p₃), (ΨZ ⟨''' + J3 + ''', Or.inr ⟨q, rfl⟩⟩).val = ''' + P3 + ''')))) ∧
            -- EVERY MOVED attaching point of the index-three handle'''
body_t = one(body, GEND, NEW)

DOC = '''/-- **UNPROVED specification (CL-ACTUAL-PAIR-BOX-CHART).** The FROZEN LB-2 target (`cbeb05a6a`), literally, plus
ONE new conjunct inside the GIVEN-`Ψ` branch, right after `G`'s two chart laws. `M`, `Mres`, `Φψ`, `G` are the SAME
bound witnesses. It holds for EVERY admissible `ψ` and EVERY given isotopy `Ψ` of it.

The lower block is PLACED by the SAME realization: `jlow x = (Φψ (adjunctionLower (C₂.lowerCopy x))).val`. The
literal `Zlow` of the original `W` is NOT united with the moved cells. For EVERY lower block satisfying LB-2's own laws
(cut verbatim from the LB-1/LB-2 conjunct; LB-2 produces one under isolation and the window premise):
- the exact intersections of `jlow (Zlow)`, `j₂` and `j₃` are the model incidences;
- `Z = jlow (Zlow) ∪ range j₂ ∪ range j₃` is compact, where `j₂`, `j₃` are EXACTLY `G`'s two source maps;
- `ΨZ : Z ≃ₜ BOX ∪ H2 ∪ H3` is `Ψlow` on `jlow`, `φ2 ∘ Ec₂ ∘ Dtwo.sourceEquiv` on `j₂`, and
  `φ3 ∘ Ec₃ ∘ Dthree.sourceEquiv` on `j₃`, on EVERY complete original parameter.

No regular-neighbourhood theorem is assumed, and neither is `ΨZ` or any compatibility.

NOT claimed: the restriction of `cp3`, its conjugation, the identity extension, cancellation, the product, or the
original theorem. -/
def pairBoxChartTarget : Prop :='''
s = header + nsopen + DOC + body_t + '''end Poincare4D.ActualPairBoxChartNext

#print axioms Poincare4D.ActualPairBoxChartNext.pairBoxChartTarget
'''
open(os.path.join(out, 'PairBoxChartTarget.lean'), 'w').write(s)

# --- the literal raw consumer ---
t = s.split('\n')
i0 = t.index('noncomputable section')
i1 = next(i for i, l in enumerate(t) if l.strip().startswith('TopologicalSpace.Opens.instChartedSpace'))
d = t.index('def pairBoxChartTarget : Prop :=')
e = t.index('end Poincare4D.ActualPairBoxChartNext')
rbody = t[d + 1:e]
while rbody[-1].strip() == '':
    rbody.pop()
nslines = nsopen.rstrip('\n').split('\n')
raw = ['import PairBoxChartTarget', ''] + t[i0:i1 + 1] + ['', ''] + nslines + ['',
  '/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/',
  'theorem exactRaw (h : pairBoxChartTarget) :'] + rbody + [' := h', '',
  'end Poincare4D.ActualPairBoxChartNext', '',
  '#print axioms Poincare4D.ActualPairBoxChartNext.exactRaw', '']
open(os.path.join(out, 'PairBoxChartRaw.lean'), 'w').write('\n'.join(raw))

# --- the input-inhabitance statement: LB-2 with its LB-1/LB-2 conjunct replaced by the hypothesis bundle ---
LBA = '                          ((∀ i : Index F c₂, i = Sum.inl p₂) →\n'
LBB = '                          -- the ACTUAL moved-`W` realization, ONLY from a GIVEN level isotopy `Ψ` of `ψ`\n'
a, b = cut(body, LBA), cut(body, LBB)
INH = '''                          ((∀ i : Index F c₂, i = Sum.inl p₂) → AdjacentGap U g f₀ f₁ (c₂ - η₂) c₂ →
                            ∃ y₃ : ''' + LAM + ''' → C₂.scales.cut.lowerSet,
                              ''' + HYPLAW.strip() + ''' ∧
                              ∃ Gl : ''' + GLTYPE + ''',
                                ''' + LAW2.strip() + ''' ∧
                                ''' + LAW3.strip() + ''' ∧
                                ∃ (Zlow : Set (''' + W + ''')) (Ψlow : Zlow ≃ₜ (''' + BOX + ''' : Set StandardPair.Pt))
                                  (_hZlow : Zlow ⊆ C₂.scales.cut.lowerSet),
                                  ''' + HEXT.strip() + ''') ∧
'''
body_i = body[:a] + INH + body[b:]
IDOC = '''/-- **Input inhabitance (CL-ACTUAL-PAIR-BOX-CHART).** The FROZEN LB-2 body, with its LB-1/LB-2 conjunct replaced by
EXACTLY the hypothesis bundle of the new BOX-chart conjunct, existentially, under isolation and the window premise.
Proved from LB-2, so the bundle is inhabited by LB-2's outputs on the SAME telescope. -/
def boxChartInputsTarget : Prop :='''
si = ('import PairLowerBlock\nimport PairBoxChartTarget\n' + header[len('import PairLowerBlockTarget\n'):] +
      nsopen + IDOC + body_i + '''
open Poincare4D.ActualPairLowerBlockProof (pairLowerBlockTarget_holds) in
/-- **Input inhabitance, PROVED** from the frozen LB-2 theorem by projection. -/
theorem boxChartInputs_holds : boxChartInputsTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  obtain ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, ε₃, Φ, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, Os, Ts, h0,
    h02, hmeet⟩ := pairLowerBlockTarget_holds A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, B₃, L, Θ₂, Θ₃, hs, ε₃, Φ, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, Os, Ts, h0,
    h02, ?_⟩
  intro y₀ m₀ h₀ ht ψ hK hE hO hU
  obtain ⟨ξ, Γ, R, e₂, e₃, Fh, Ehκ, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃, hsb, hF2, hE2, hEatt, hRt, hcap,
    hwh, hH0, hg, hends', ⟨a₂, a₃, law2, law3, hsq, Q, hQ2, hQ3, hΘ, Dtwo, hTop, hInc, hglue, Dthree, hsq3, hbase,
    hlb, hmoved⟩, hinc⟩ := hmeet y₀ m₀ h₀ ht ψ hK hE hO hU
  refine ⟨ξ, Γ, R, e₂, e₃, Fh, Ehκ, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃, hsb, hF2, hE2, hEatt, hRt, hcap,
    hwh, hH0, hg, hends', ⟨a₂, a₃, law2, law3, hsq, Q, hQ2, hQ3, hΘ, Dtwo, hTop, hInc, hglue, Dthree, hsq3, hbase,
    fun hone hgap => ?_, hmoved⟩, hinc⟩
  obtain ⟨y₃, hlaw, -, Gl, hG2, hG3, hblock⟩ := hlb hone
  obtain ⟨-, -, -, -, -, -, -, Zlow, Ψlow, -, -, -, -, -, hsub, -, -, -, -, hext, -⟩ := hblock hgap
  exact ⟨y₃, hlaw, Gl, hG2, hG3, Zlow, Ψlow, hsub, hext⟩

end Poincare4D.ActualPairBoxChartNext

#print axioms Poincare4D.ActualPairBoxChartNext.boxChartInputs_holds
''')
open(os.path.join(out, 'PairBoxChartInputs.lean'), 'w').write(si)

delta = difflib.unified_diff(lb2.splitlines(keepends=True), s.splitlines(keepends=True),
                             fromfile='actual_pair_lower_block/source/PairLowerBlockTarget.lean',
                             tofile='actual_pair_box_chart/source/PairBoxChartTarget.lean')
open(os.path.join(here, 'TARGET_DELTA.diff'), 'w').write(''.join(delta))
print('ok', len(s.splitlines()), len(si.splitlines()))
