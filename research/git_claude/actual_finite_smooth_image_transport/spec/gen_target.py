"""Generate the FROZEN Target/Raw of CL-ACTUAL-FINITE-SMOOTH-IMAGE-TRANSPORT (integration fe8322bde).

The setting is the ORIGINAL finite quotient `FiniteKinkPlumbing.Space sign` with its canonical charts. A finite family
of compact C∞ chart pieces has the literal current image `A := ⋃ j, chartMap (c j) '' (val⁻¹' (f j '' D j))`.

1. `A` is compact, with no ambient compactness premise.
2. For ANY actual `H` with root's `SmoothChartTransport sign H` (06e3707c9, an EXPLICIT producer output), there is ONE
   common finite family indexed by `ι × Bool` such that:
   - its domains split each original `D j` EXACTLY;
   - its coordinates are jointly C∞;
   - it marks the moved ORIGINAL points pointwise at EVERY time;
   - its chart images are EXACTLY `H t '' A` at every time;
   - its slices are C∞ on compact domains, and `H t '' A` is compact.

NOT claimed: closure of the at-most-two-piece class under arbitrary composition."""
import os
here = os.path.dirname(os.path.abspath(__file__))
out = os.path.join(here, '..', 'source')
HDR = '''noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteSmoothImageTransportNext
open Set Topology GlobalSelfPlumbing
open scoped ContDiff
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualFiniteChartRelativeAvoidance (SmoothChartTransport)
'''
BODY = '''  ∀ (n : ℕ) (sign : Fin n → Bool) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ι : Type) [Finite ι] (c : ι → ChartIndex n) (D : ι → Set E) (f : ι → E → Ambient),
    (∀ j, IsCompact (D j)) → (∀ j, ContDiff ℝ ∞ (f j)) →
    ∀ (hfs : ∀ j, f j '' D j ⊆ sourceSet (c j)),
    -- (1) the literal current image is compact
    IsCompact (⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j))) ∧
    -- (2) one common finite smooth family for the moved image, for ANY H with root's SmoothChartTransport
    ∀ H : ℝ → FiniteKinkPlumbing.Space sign ≃ₜ FiniteKinkPlumbing.Space sign, SmoothChartTransport sign H →
      ∃ (c' : ι × Bool → ChartIndex n) (D' : ι × Bool → Set E) (g : ι × Bool → ℝ × E → Ambient)
        (hD' : ∀ jb, D' jb ⊆ D jb.1)
        (hg : ∀ jb (t : ℝ) x, x ∈ D' jb → g jb (t, x) ∈ sourceSet (c' jb)),
        -- compact domains, splitting each original D j EXACTLY
        (∀ jb, IsCompact (D' jb)) ∧ (∀ j, (⋃ b, D' (j, b)) = D j) ∧
        -- jointly smooth in time and source
        (∀ jb, ContDiff ℝ ∞ (g jb)) ∧
        -- pointwise mark at EVERY time: the moved ORIGINAL chart point, no reparametrization
        (∀ jb (t : ℝ) x (hx : x ∈ D' jb),
          chartMap sign (c' jb) ⟨g jb (t, x), hg jb t x hx⟩ =
            H t (chartMap sign (c jb.1) ⟨f jb.1 x, hfs jb.1 (mem_image_of_mem (f jb.1) (hD' jb hx))⟩)) ∧
        -- EXACT image equality at EVERY time
        (∀ t : ℝ, (⋃ jb, chartMap sign (c' jb) '' (Subtype.val ⁻¹' ((fun x => g jb (t, x)) '' D' jb))) =
          H t '' (⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j)))) ∧
        -- every time slice is globally smooth on a compact domain; the moved image is compact
        (∀ (t : ℝ) jb, ContDiff ℝ ∞ (fun x => g jb (t, x)) ∧ IsCompact (D' jb)) ∧
        (∀ t : ℝ, IsCompact (H t '' (⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j)))))'''
target = ('import FiniteChartRegularTarget\n\n' + HDR + '''
/-- **UNPROVED specification (CL-ACTUAL-FINITE-SMOOTH-IMAGE-TRANSPORT).** These are the compactness and the finite
smooth transport of the WHOLE current chart image under any `H` with root's `SmoothChartTransport`. They carry
pointwise original marks and the exact image at every time.

NOT claimed: at-most-two closure under composition, target-core clearing, finite composition, DET. -/
def finiteSmoothImageTransportTarget : Prop :=
''' + BODY + '''

end Poincare4D.ActualFiniteSmoothImageTransportNext

#print axioms Poincare4D.ActualFiniteSmoothImageTransportNext.finiteSmoothImageTransportTarget
''')
raw = ('import FiniteSmoothImageTransportTarget\n\n' + HDR + '''
/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (hT : finiteSmoothImageTransportTarget) :
''' + BODY + ''' := hT

end Poincare4D.ActualFiniteSmoothImageTransportNext

#print axioms Poincare4D.ActualFiniteSmoothImageTransportNext.exactRaw
''')
if __name__ == '__main__':
    open(os.path.join(out, 'FiniteSmoothImageTransportTarget.lean'), 'w').write(target)
    open(os.path.join(out, 'FiniteSmoothImageTransportRaw.lean'), 'w').write(raw)
    print('ok')
