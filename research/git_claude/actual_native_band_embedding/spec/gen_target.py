"""Generate the FROZEN Target/Raw of CL-ACTUAL-NATIVE-BAND-EMBEDDING (integration dd33c490c).

This concerns the literal ORIGINAL block-native band `ActualTerminalCompactChartCover.nativeBand sign k r s`
(root b8153fb6f), on the whole `loopCircle × I` with every endpoint kept.
1. For `0 < r` and `r < s`, it is a closed embedding.
2. For `k ≠ k'`, `0 < r < s` and `0 < r' < s'`, the two literal ranges are disjoint.

There is no injection, embedding or disjointness input. The zero-height case is excluded by `0 < r`."""
import os
here = os.path.dirname(os.path.abspath(__file__))
out = os.path.join(here, '..', 'source')
HDR = '''noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeBandEmbeddingNext
open Set Topology unitInterval
open ActualTerminalCompactChartCover (nativeBand)
'''
BODY = '''  -- (1) the literal original band is a closed embedding of the whole loopCircle × I
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (r s : I), 0 < (r : ℝ) → r < s →
    IsClosedEmbedding (nativeBand sign k r s)) ∧
  -- (2) bands of distinct original ports are disjoint (any positive clock windows)
  (∀ (n : ℕ) (sign : Fin n → Bool) (k k' : Fin n) (r s r' s' : I), k ≠ k' →
    0 < (r : ℝ) → r < s → 0 < (r' : ℝ) → r' < s' →
    Disjoint (range (nativeBand sign k r s)) (range (nativeBand sign k' r' s')))'''
target = ('import TerminalCompactChartTarget\n\n' + HDR + '''
/-- **UNPROVED specification (CL-ACTUAL-NATIVE-BAND-EMBEDDING).** The literal ORIGINAL native band is a closed
embedding, and the bands of distinct original ports are disjoint. NOT claimed: changed `C_j`, 4.3, DET. -/
def nativeBandEmbeddingTarget : Prop :=
''' + BODY + '''

end Poincare4D.ActualNativeBandEmbeddingNext

#print axioms Poincare4D.ActualNativeBandEmbeddingNext.nativeBandEmbeddingTarget
''')
raw = ('import NativeBandEmbeddingTarget\n\n' + HDR + '''
/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (hT : nativeBandEmbeddingTarget) :
''' + BODY + ''' := hT

end Poincare4D.ActualNativeBandEmbeddingNext

#print axioms Poincare4D.ActualNativeBandEmbeddingNext.exactRaw
''')
if __name__ == '__main__':
    open(os.path.join(out, 'NativeBandEmbeddingTarget.lean'), 'w').write(target)
    open(os.path.join(out, 'NativeBandEmbeddingRaw.lean'), 'w').write(raw)
    print('ok')
