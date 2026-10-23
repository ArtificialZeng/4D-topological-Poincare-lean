"""Generate the FROZEN Target/Raw of CL-ACTUAL-PAIR-LOWER-ATTACHING-CONFIGURATION (LB-1) from the frozen whole3 target
(freeze 85a83d0aa, sha256 d7974d58…). The whole3 statement body is kept LITERALLY; ONE new conjunct is inserted inside
the SAME `Dthree` existential, BEFORE the given-isotopy branch (so it is visibly Ψ-free). See spec/TARGET_DELTA.diff."""
import difflib, hashlib, os
SRC = '/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_moved_whole_three_handle/source/MovedWholeThreeHandleTarget.lean'
SHA = 'd7974d589d8d6c1bec10ffb5818182117429a5f26649df6165fabd814d3c83c2'
here = os.path.dirname(os.path.abspath(__file__))
out = os.path.join(here, '..', 'source')
raw_bytes = open(SRC, 'rb').read()
assert hashlib.sha256(raw_bytes).hexdigest() == SHA, 'whole3 target drift'
w3 = raw_bytes.decode()

def cut(t, a):
    assert t.count(a) == 1, (a, t.count(a))
    return t.index(a)

K3 = '(handleRadius (F.interior.D p₃.val) * (C₃.scales.cut.d (.inl p₃)).s)'
FACE = '(Θ₃.symm ((Fh (m, ' + K3 + ' • (w : E2))).1, ⟨' + K3 + ' • (w : E2), hw⟩))'
W = 'CappedCylinder (U:Set P)'
FACE2 = '{q : cellSpace F c₂ (.inl p₂) // onFace F c₂ (.inl p₂) q}'
LAM = ('{q : cellSpace F c₃ (.inl p₃) // onFace F c₃ (.inl p₃) q ∧\n'
       '                                  (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q)) : StandardPair.Pt) ∈ slab StandardPair.Base}')
ATT2 = '(C₂.scales.cut.attaching ⟨⟨.inl p₂, q.val⟩, q.property⟩).val'

# --- header: the whole3 imports/opens, then a new namespace that reuses `OriginalThreeHandleData` ---
header = w3[:cut(w3, 'namespace Poincare4D.ActualMovedWholeThreeHandleNext')]
header = header.replace('import TopologicalPairRebaseTarget\nimport CompositionTarget\n', 'import MovedWholeThreeHandleTarget\n', 1)
assert header.startswith('import MovedWholeThreeHandleTarget\n')
nsopen = w3[cut(w3, 'namespace Poincare4D.ActualMovedWholeThreeHandleNext'):cut(w3, '/-- **The WHOLE ORIGINAL index-three handle**')]
nsopen = nsopen.replace('namespace Poincare4D.ActualMovedWholeThreeHandleNext\n',
                        'namespace Poincare4D.ActualLowerAttachingConfigurationNext\n'
                        'open Poincare4D.ActualMovedWholeThreeHandleNext (OriginalThreeHandleData)\n', 1)
body = w3[cut(w3, 'def movedWholeThreeHandleTarget : Prop :=') + len('def movedWholeThreeHandleTarget : Prop :='):
          cut(w3, 'end Poincare4D.ActualMovedWholeThreeHandleNext')]

NEW = '''                              C₃.homeo (C₃.scales.cut.lowerCopy (C₃.scales.cut.attaching ⟨⟨.inl p₃, q⟩, hq⟩))) ∧
                          -- NEW (LB-1): the literal LOWER attaching configuration in the ORIGINAL `C₂` lower set.
                          -- It needs no `Ψ`, and has ONE explicit premise on the ORIGINAL data: `p₂` is the ONLY cell
                          -- attached at `c₂`.
                          ((∀ i : Index F c₂, i = Sum.inl p₂) →
                            ∃ y₃ : ''' + LAM + ''' → C₂.scales.cut.lowerSet,
                              -- every slab-side moved attaching point IS a `C₂` lower copy of the literal point `y₃ q`
                              (∀ (q : ''' + LAM + ''') (m : CellBoundary 3) (w : ClosedCell 2)
                                  (hw : ''' + K3 + ''' • (w : E2) ∈ Metric.closedBall (0 : E2) ''' + K3 + '''),
                                ''' + FACE + '''.val = q.val →
                                  (H₂ (C₂.scales.cut.lowerCopy (y₃ q))).val = a₃ (m,w)) ∧
                              -- the two literal pieces meet EXACTLY along the model incidence
                              (∀ (q : ''' + FACE2 + ''') (q₃ : ''' + LAM + '''),
                                ''' + ATT2 + ''' = (y₃ q₃).val ↔
                                  (ReferencePair.φ2 (Ec₂ (Dtwo.sourceEquiv q.val)) : StandardPair.Pt) =
                                    (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q₃.val)) : StandardPair.Pt)) ∧
                              -- the CLOSED lower attaching configuration of the ORIGINAL `W`, onto `(H2 ∪ H3) ∩ slab`
                              ∃ Gl : (range (fun q : ''' + FACE2 + ''' => ''' + ATT2 + ''') ∪
                                  range (fun q : ''' + LAM + ''' => (y₃ q).val) : Set (''' + W + ''')) ≃ₜ
                                  ((StandardPair.H2 ∪ StandardPair.H3) ∩ slab StandardPair.Base : Set StandardPair.Pt),
                                (∀ q : ''' + FACE2 + ''',
                                  (Gl ⟨''' + ATT2 + ''', Or.inl ⟨q, rfl⟩⟩).val =
                                    (ReferencePair.φ2 (Ec₂ (Dtwo.sourceEquiv q.val)) : StandardPair.Pt)) ∧
                                (∀ q : ''' + LAM + ''',
                                  (Gl ⟨(y₃ q).val, Or.inr ⟨q, rfl⟩⟩).val =
                                    (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q.val)) : StandardPair.Pt))) ∧
'''
ANCHOR = '''                              C₃.homeo (C₃.scales.cut.lowerCopy (C₃.scales.cut.attaching ⟨⟨.inl p₃, q⟩, hq⟩))) ∧
'''
assert body.count(ANCHOR) == 1
body = body.replace(ANCHOR, NEW)

DOC = '''/-- **UNPROVED specification (CL-ACTUAL-PAIR-LOWER-ATTACHING-CONFIGURATION, LB-1).** The FROZEN whole3 target
(`85a83d0aa`), literally, plus ONE new conjunct inside the SAME `Dthree` existential, placed BEFORE the given-isotopy
branch. It holds for EVERY admissible `ψ`.

Under ONE explicit premise on the ORIGINAL data — `p₂` is the ONLY cell attached at `c₂`, a normalization output —
the slab-side half of the moved attaching region of the WHOLE original 3-cell lies in the ORIGINAL `C₂` lower set:
- every incoming point `q` whose model value `φ3 (Ec₃ (Dthree.sourceEquiv q))` lies in `slab Base` has its moved face
  point `H₂⁻¹ (a₃ …)` equal to the `C₂` lower copy of a literal point `y₃ q ∈ C₂.scales.cut.lowerSet ⊆ W`;
- the literal 2-handle attaching region `C₂.attaching (face₂)` and `y₃` meet EXACTLY along the model incidence;
- their union is homeomorphic to `(H2 ∪ H3) ∩ slab Base` by `φ2 ∘ Ec₂ ∘ Dtwo.sourceEquiv` and
  `φ3 ∘ Ec₃ ∘ Dthree.sourceEquiv`.

This is the TOP DATA of the lower block (LB-2), not the lower block itself. No `Ψ` is used; `ψ` and the moved
singleton stay premises. Without the isolation premise the statement is false in general: the moved sphere may run
over another cell attached at `c₂`.

NOT claimed: the lower block, the `cp3` transfer, cancellation, the product, or the original theorem. -/
def lowerAttachingConfigurationTarget : Prop :='''
s = header + nsopen + DOC + body + '''end Poincare4D.ActualLowerAttachingConfigurationNext

#print axioms Poincare4D.ActualLowerAttachingConfigurationNext.lowerAttachingConfigurationTarget
'''
open(os.path.join(out, 'LowerAttachingConfigurationTarget.lean'), 'w').write(s)

# --- the literal raw consumer ---
t = s.split('\n')
i0 = t.index('noncomputable section')
i1 = next(i for i, l in enumerate(t) if l.strip().startswith('TopologicalSpace.Opens.instChartedSpace'))
d = t.index('def lowerAttachingConfigurationTarget : Prop :=')
e = t.index('end Poincare4D.ActualLowerAttachingConfigurationNext')
rbody = t[d + 1:e]
while rbody[-1].strip() == '':
    rbody.pop()
nslines = nsopen.rstrip('\n').split('\n')
raw = ['import LowerAttachingConfigurationTarget', ''] + t[i0:i1 + 1] + ['', ''] + nslines + ['',
  '/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/',
  'theorem exactRaw (h : lowerAttachingConfigurationTarget) :'] + rbody + [' := h', '',
  'end Poincare4D.ActualLowerAttachingConfigurationNext', '',
  '#print axioms Poincare4D.ActualLowerAttachingConfigurationNext.exactRaw', '']
open(os.path.join(out, 'LowerAttachingConfigurationRaw.lean'), 'w').write('\n'.join(raw))
delta = difflib.unified_diff(w3.splitlines(keepends=True), s.splitlines(keepends=True),
                             fromfile='actual_moved_whole_three_handle/source/MovedWholeThreeHandleTarget.lean',
                             tofile='actual_lower_attaching_configuration/source/LowerAttachingConfigurationTarget.lean')
open(os.path.join(here, 'TARGET_DELTA.diff'), 'w').write(''.join(delta))
print('ok')
