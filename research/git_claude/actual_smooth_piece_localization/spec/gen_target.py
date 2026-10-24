"""Generate the FROZEN Target/Raw of CL-ACTUAL-SMOOTH-PIECE-LOCALIZATION (integration c5f25f7f4).

This localizes ARBITRARY finite smooth chart pieces into ONE chosen ORIGINAL canonical chart. It works on the SAME
original finite quotient `FiniteKinkPlumbing.Space sign` and the canonical
`FiniteOrientationTransitions.ChartIndex/sourceSet/chartMap/transition`.

Inputs ONLY:
- compact `D j`;
- globally C∞ `f j`, with `f j '' D j ⊆ sourceSet (c j)`;
- a chosen chart `i`, and a compact `K ⊆ sourceSet i`.

Outputs:
- compact `D' j ⊆ D j`, the EXACT original-point preimage;
- `b j = transition (c j) i ∘ f j`, which is C∞;
- `b j '' D' j ⊆ K`;
- the pointwise mark with no reparametrization;
- the EXACT physical union equality.

Empty pieces and `E = ℝ` are included."""
import os
here = os.path.dirname(os.path.abspath(__file__))
out = os.path.join(here, '..', 'source')
HDR = '''noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSmoothPieceLocalizationNext
open Set Topology GlobalSelfPlumbing
open scoped ContDiff
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap transition)
'''
BODY = '''  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : Type) [Finite ι]
    (n : ℕ) (sign : Fin n → Bool) (c : ι → ChartIndex n) (D : ι → Set E) (f : ι → E → Ambient)
    (i : ChartIndex n) (K : Set Ambient),
    (∀ j, IsCompact (D j)) → (∀ j, ContDiff ℝ ∞ (f j)) →
    ∀ (hfs : ∀ j, f j '' D j ⊆ sourceSet (c j)), IsCompact K → K ⊆ sourceSet i →
    ∃ (D' : ι → Set E) (b : ι → E → Ambient) (hD : ∀ j, D' j ⊆ D j)
      (hb : ∀ j x, x ∈ D' j → b j x ∈ sourceSet i),
      -- (1) compact restricted domains
      (∀ j, IsCompact (D' j)) ∧
      -- (2) the literal canonical affine transition, globally smooth
      (∀ j, b j = transition sign (c j) i ∘ f j) ∧ (∀ j, ContDiff ℝ ∞ (b j)) ∧
      -- (3) every coordinate in the chosen compact K
      (∀ j, b j '' D' j ⊆ K) ∧
      -- (4) EXACT original-point characterization of the restriction
      (∀ j x (hx : x ∈ D j), x ∈ D' j ↔
        chartMap sign (c j) ⟨f j x, hfs j (mem_image_of_mem (f j) hx)⟩ ∈
          chartMap sign i '' (Subtype.val ⁻¹' K)) ∧
      -- (5) pointwise mark in chart i equals the ORIGINAL chart-(c j) image, same parameter x
      (∀ j x (hx : x ∈ D' j), chartMap sign i ⟨b j x, hb j x hx⟩ =
        chartMap sign (c j) ⟨f j x, hfs j (mem_image_of_mem (f j) (hD j hx))⟩) ∧
      -- (6) EXACT physical union equality
      (⋃ j, chartMap sign i '' (Subtype.val ⁻¹' (b j '' D' j))) =
        (⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j))) ∩
          chartMap sign i '' (Subtype.val ⁻¹' K)'''
target = ('import Poincare4D.FinitePhysicalInteriorCover\n\n' + HDR + '''
/-- **UNPROVED specification (CL-ACTUAL-SMOOTH-PIECE-LOCALIZATION).** Arbitrary finite smooth chart pieces of the
ORIGINAL finite quotient, restricted to one chosen compact region `K` of one chosen canonical chart `i`:
- the EXACT original-point restriction;
- the literal canonical affine transition;
- the pointwise mark with no reparametrization;
- the EXACT physical union equality.

NOT claimed: target-core clearing, finite composition (root), changed `C_j` arcs, framing, DET. -/
def smoothPieceLocalizationTarget : Prop :=
''' + BODY + '''

end Poincare4D.ActualSmoothPieceLocalizationNext

#print axioms Poincare4D.ActualSmoothPieceLocalizationNext.smoothPieceLocalizationTarget
''')
raw = ('import SmoothPieceLocalizationTarget\n\n' + HDR + '''
/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (hT : smoothPieceLocalizationTarget) :
''' + BODY + ''' := hT

end Poincare4D.ActualSmoothPieceLocalizationNext

#print axioms Poincare4D.ActualSmoothPieceLocalizationNext.exactRaw
''')
if __name__ == '__main__':
    open(os.path.join(out, 'SmoothPieceLocalizationTarget.lean'), 'w').write(target)
    open(os.path.join(out, 'SmoothPieceLocalizationRaw.lean'), 'w').write(raw)
    print('ok')
