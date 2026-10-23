"""Generate the FROZEN Target/Raw of CL-ACTUAL-PAIR-LOWER-BLOCK (LB-2) from the frozen LB-1 target
(freeze a8267d87b, sha256 34cfe4d2…). The LB-1 statement body is kept LITERALLY, with two insertions:
- (Δ1) TWO RETAINED top-level laws of the SAME `H₂` (ends, deep part), right after the retained `H₂ ∘ L⁻¹` law;
- (Δ2) ONE new conjunct inside LB-1's `Gl` scope, after `Gl`'s two chart laws.
See spec/TARGET_DELTA.diff."""
import difflib, hashlib, os
SRC = '/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_lower_attaching_configuration/source/LowerAttachingConfigurationTarget.lean'
SHA = '34cfe4d2cd55097e0503a1da69ad532cb41c2b545a15a3dcab7946cded90279c'
here = os.path.dirname(os.path.abspath(__file__))
out = os.path.join(here, '..', 'source')
raw_bytes = open(SRC, 'rb').read()
assert hashlib.sha256(raw_bytes).hexdigest() == SHA, 'LB-1 target drift'
lb1 = raw_bytes.decode()

def cut(t, a):
    assert t.count(a) == 1, (a, t.count(a))
    return t.index(a)

def one(t, old, new):
    assert t.count(old) == 1, (old, t.count(old))
    return t.replace(old, new)

W = 'CappedCylinder (U:Set P)'
FACE2 = '{q : cellSpace F c₂ (.inl p₂) // onFace F c₂ (.inl p₂) q}'
LAM = ('{q : cellSpace F c₃ (.inl p₃) // onFace F c₃ (.inl p₃) q ∧\n'
       '                                  (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q)) : StandardPair.Pt) ∈ slab StandardPair.Base}')
ATT2 = '(C₂.scales.cut.attaching ⟨⟨.inl p₂, q.val⟩, q.property⟩).val'
LCONF = ('(range (fun q : ' + FACE2 + ' => ' + ATT2 + ') ∪\n'
         '                                  range (fun q : ' + LAM + ' => (y₃ q).val) : Set (' + W + '))')
assert LCONF in lb1, 'Gl domain text drift'
BOX = '({p : StandardPair.Pt | p ∈ slab StandardPair.Base ∧ ‖p.1.1‖ ≤ 2 ∧ ‖p.1.2‖ ≤ 2} : Set StandardPair.Pt)'
LEV = 'c₂ - C₂.scales.cut.δ'

# --- header: LB-1's imports/opens, then a new namespace ---
header = lb1[:cut(lb1, 'namespace Poincare4D.ActualLowerAttachingConfigurationNext')]
header = one(header, 'import MovedWholeThreeHandleTarget\n', 'import LowerAttachingConfigurationTarget\n')
nsopen = lb1[cut(lb1, 'namespace Poincare4D.ActualLowerAttachingConfigurationNext'):
             cut(lb1, '/-- **UNPROVED specification (CL-ACTUAL-PAIR-LOWER-ATTACHING-CONFIGURATION, LB-1).**')]
nsopen = one(nsopen, 'namespace Poincare4D.ActualLowerAttachingConfigurationNext\n',
             'namespace Poincare4D.ActualPairLowerBlockNext\n')
body = lb1[cut(lb1, 'def lowerAttachingConfigurationTarget : Prop :=') + len('def lowerAttachingConfigurationTarget : Prop :='):
           cut(lb1, 'end Poincare4D.ActualLowerAttachingConfigurationNext')]

# --- (Δ1) the two RETAINED `H₂` laws ---
HL = '''      (∀ y, (H₂ (L.symm y)).val = B₃.dynamics.flow y.val (g y.val -
        collarDrop (c₂+(handleRadius (indexTwoChart F p₂ hk2))^2/2) ε₃ (c₃ - C₃.scales.cut.δ) (g y.val))) ∧
'''
RET = '''      -- RETAINED (LB-2; exported from the SAME strong-N3 call, never assumed): the SAME `H₂` keeps the physical
      -- ends exactly as `C₂.homeo` does, and is the identity on the deep part of the ORIGINAL `C₂` lower set
      (∀ z, ((H₂ z).val ∈ range (bottom (U:Set P)) ↔ (C₂.homeo z).val ∈ range (bottom (U:Set P))) ∧
        ((H₂ z).val ∈ range (top (U:Set P)) ↔ (C₂.homeo z).val ∈ range (top (U:Set P)))) ∧
      (∀ x : C₂.scales.cut.lowerSet, g x.val ≤ c₂ - C₂.scales.b → (H₂ (C₂.scales.cut.lowerCopy x)).val = x.val) ∧
'''
body = one(body, HL, HL + RET)

# --- (Δ2) the NEW lower-block conjunct, inside the SAME `Gl` scope ---
END3 = '''                                    (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q.val)) : StandardPair.Pt))) ∧
'''
NEW = '''                                    (ReferencePair.φ3 (Ec₃ (Dthree.sourceEquiv q.val)) : StandardPair.Pt)) ∧
                                -- NEW (LB-2): the LOWER BLOCK. ONE further explicit premise on the ORIGINAL data: the
                                -- window of width `η₂` below `c₂` is regular for `g`, `f₀` and `f₁`.
                                (AdjacentGap U g f₀ f₁ (c₂ - η₂) c₂ →
                                  -- both literal pieces of `Lconf` lie on the TOP level `c₂ − δ₂` of the ORIGINAL lower set
                                  (∀ q : ''' + FACE2 + ''', g ''' + ATT2 + ''' = ''' + LEV + ''') ∧
                                  (∀ q : ''' + LAM + ''', g (y₃ q).val = ''' + LEV + ''') ∧
                                  -- the literal downward collar of `Lconf` along ONE produced ORIGINAL band flow `B`
                                  ∃ (lo hi : ℝ) (R : RegularBand U g lo hi) (B : SmoothTransportFamily U g A₀.smooth lo hi R)
                                    (εL : ℝ) (Zlow : Set (''' + W + ''')) (Ψlow : Zlow ≃ₜ ''' + BOX + '''),
                                    c₂ - η₂ < lo ∧ lo = ''' + LEV + ''' - εL ∧ 0 < εL ∧ hi = ''' + LEV + ''' + εL ∧ hi < c₂ ∧
                                    Zlow ⊆ C₂.scales.cut.lowerSet ∧ IsCompact Zlow ∧
                                    (∀ x ∈ Zlow, x ∉ range (bottom (U:Set P)) ∧ x ∉ range (top (U:Set P))) ∧
                                    -- the level law: `Ψlow`'s height is the ORIGINAL Morse level
                                    (∀ x : Zlow, g x.val = ''' + LEV + ''' + εL * (Ψlow x).val.2) ∧
                                    -- explicit: the flow line of `B` from `y ∈ Lconf` goes to (base of `Gl y`, `−τ/εL`)
                                    (∀ (y : ''' + W + ''') (hy : y ∈ ''' + LCONF + ''') (τ : ℝ), τ ∈ Icc 0 εL →
                                      ∃ h : B.dynamics.flow y τ ∈ Zlow, (Ψlow ⟨_, h⟩).val = ((Gl ⟨y, hy⟩).val.1, -τ / εL)) ∧
                                    -- `Ψlow` EXTENDS LB-1's `Gl`
                                    (∀ (y : ''' + W + ''') (hy : y ∈ ''' + LCONF + '''),
                                      ∃ h : y ∈ Zlow, (Ψlow ⟨y, h⟩).val = (Gl ⟨y, hy⟩).val) ∧
                                    -- frontier: the part over the OPEN box is OPEN in the ORIGINAL lower set
                                    ∃ O : Set (''' + W + '''), IsOpen O ∧ ∀ x : ''' + W + ''',
                                      (x ∈ O ∧ g x ≤ ''' + LEV + ''') ↔
                                        ∃ h : x ∈ Zlow, -1 < (Ψlow ⟨x, h⟩).val.2 ∧ ‖(Ψlow ⟨x, h⟩).val.1.1‖ < 2 ∧
                                          ‖(Ψlow ⟨x, h⟩).val.1.2‖ < 2)) ∧
'''
body = one(body, END3, NEW)

DOC = '''/-- **UNPROVED specification (CL-ACTUAL-PAIR-LOWER-BLOCK, LB-2).** The FROZEN LB-1 target (`a8267d87b`), literally,
with TWO retained laws and ONE new conjunct. It holds for EVERY admissible `ψ`.

RETAINED (top level): the SAME `H₂` keeps the physical ends exactly as `C₂.homeo` does, and fixes the deep part of
the `C₂` lower set. Both come from the SAME strong-N3 call that whole3 replays; LB-1 had discarded them.

NEW (inside LB-1's `Gl` scope). Under ONE further explicit premise on the ORIGINAL data — the window
`(c₂ − η₂, c₂)` contains no critical value of `g`, `f₀`, `f₁` (`AdjacentGap`) — the lower block exists:
- both literal pieces of LB-1's `Lconf` — the 2-handle attaching region `C₂.attaching (face₂)` and the pulled-down
  moved points `y₃` — lie on the TOP level `c₂ − δ₂` of the ORIGINAL lower set;
- there is a compact `Zlow ⊆ C₂.lowerSet`, away from the ends, with `Ψlow : Zlow ≃ₜ BOX`,
  `BOX = slab Base ∩ {‖a‖ ≤ 2, ‖c‖ ≤ 2}`;
- `Zlow` is the literal downward collar of `Lconf` along ONE produced ORIGINAL band flow `B` on `[c₂ − δ₂ − εL,
  c₂ − δ₂ + εL] ⊆ (c₂ − η₂, c₂)`. `Ψlow (flow y τ) = (base of Gl y, −τ/εL)`, and the level law
  `g = c₂ − δ₂ + εL · t` holds on `Zlow`;
- `Ψlow` EXTENDS LB-1's `Gl`;
- the part of `Zlow` over the OPEN box `{−1 < t, ‖a‖ < 2, ‖c‖ < 2}` is OPEN in the ORIGINAL lower set.

No `Ψ` is used; `ψ` and the moved singleton stay premises. No topological regular-neighbourhood theorem is assumed.

NOT claimed: the `cp3` transfer, cancellation, the product, or the original theorem. -/
def pairLowerBlockTarget : Prop :='''
s = header + nsopen + DOC + body + '''end Poincare4D.ActualPairLowerBlockNext

#print axioms Poincare4D.ActualPairLowerBlockNext.pairLowerBlockTarget
'''
open(os.path.join(out, 'PairLowerBlockTarget.lean'), 'w').write(s)

# --- the literal raw consumer ---
t = s.split('\n')
i0 = t.index('noncomputable section')
i1 = next(i for i, l in enumerate(t) if l.strip().startswith('TopologicalSpace.Opens.instChartedSpace'))
d = t.index('def pairLowerBlockTarget : Prop :=')
e = t.index('end Poincare4D.ActualPairLowerBlockNext')
rbody = t[d + 1:e]
while rbody[-1].strip() == '':
    rbody.pop()
nslines = nsopen.rstrip('\n').split('\n')
raw = ['import PairLowerBlockTarget', ''] + t[i0:i1 + 1] + ['', ''] + nslines + ['',
  '/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/',
  'theorem exactRaw (h : pairLowerBlockTarget) :'] + rbody + [' := h', '',
  'end Poincare4D.ActualPairLowerBlockNext', '',
  '#print axioms Poincare4D.ActualPairLowerBlockNext.exactRaw', '']
open(os.path.join(out, 'PairLowerBlockRaw.lean'), 'w').write('\n'.join(raw))
delta = difflib.unified_diff(lb1.splitlines(keepends=True), s.splitlines(keepends=True),
                             fromfile='actual_lower_attaching_configuration/source/LowerAttachingConfigurationTarget.lean',
                             tofile='actual_pair_lower_block/source/PairLowerBlockTarget.lean')
open(os.path.join(here, 'TARGET_DELTA.diff'), 'w').write(''.join(delta))
print('ok')
