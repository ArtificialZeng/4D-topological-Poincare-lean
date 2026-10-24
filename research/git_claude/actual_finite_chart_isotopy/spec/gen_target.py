"""Generate the FROZEN Target/Raw of CL-ACTUAL-FINITE-CHART-ISOTOPY (integration 2bb97e3aa).

The SAME original finite quotient `FiniteKinkPlumbing.Space sign`, the ACTUAL canonical chart
`FiniteOrientationTransitions.chartMap sign i`, and the physical boundary `FiniteKinkBoundary.boundarySet sign`.

The LOCAL family `h : ℝ → Ambient ≃ₜ Ambient` is an EXPLICIT input, supplied by root's complementary cutoff theorem
(DG `addLipschitzIsotopy`, `4416b6a3f`). Its premises:
- every `h t` fixes the SAME compact `K ⊆ sourceSet i` from outside;
- joint forward and inverse continuity;
- `h 0 = id`.

The isotopy `H` and the derived memberships are OUTPUTS. There is no successful-ambient-isotopy premise, no
uniqueness premise, and no desired-disjointness premise."""
import os
here = os.path.dirname(os.path.abspath(__file__))
out = os.path.join(here, '..', 'source')
HDR = '''noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteChartIsotopyNext
open Set Metric Topology
open GlobalSelfPlumbing (Ambient)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
'''
BODY = '''  ∀ (n : ℕ) (sign : Fin n → Bool) (i : ChartIndex n) (K : Set Ambient), IsCompact K → K ⊆ sourceSet i →
    ∀ h : ℝ → Ambient ≃ₜ Ambient, (∀ t, ∀ x ∉ K, h t x = x) →
      Continuous (fun p : ℝ × Ambient => h p.1 p.2) → Continuous (fun p : ℝ × Ambient => (h p.1).symm p.2) →
      h 0 = Homeomorph.refl Ambient →
      ∃ (hmem : ∀ t (p : sourceSet i), h t (p : Ambient) ∈ sourceSet i)
        (hmem' : ∀ t (p : sourceSet i), (h t).symm (p : Ambient) ∈ sourceSet i)
        (H : ℝ → FiniteKinkPlumbing.Space sign ≃ₜ FiniteKinkPlumbing.Space sign),
        -- full pointwise original coordinate marking, both directions, EVERY time and source point
        (∀ t (p : sourceSet i), H t (chartMap sign i p) = chartMap sign i ⟨h t (p : Ambient), hmem t p⟩) ∧
        (∀ t (p : sourceSet i),
          (H t).symm (chartMap sign i p) = chartMap sign i ⟨(h t).symm (p : Ambient), hmem' t p⟩) ∧
        -- joint forward AND inverse continuity, and H 0 = id
        Continuous (fun p : ℝ × FiniteKinkPlumbing.Space sign => H p.1 p.2) ∧
        Continuous (fun p : ℝ × FiniteKinkPlumbing.Space sign => (H p.1).symm p.2) ∧
        H 0 = Homeomorph.refl (FiniteKinkPlumbing.Space sign) ∧
        -- ONE common literal compact support, each moved closure inside it, the WHOLE boundary fixed at all times
        IsCompact (chartMap sign i '' (Subtype.val ⁻¹' K)) ∧
        (∀ t x, x ∉ chartMap sign i '' (Subtype.val ⁻¹' K) → H t x = x ∧ (H t).symm x = x) ∧
        (∀ t, closure {x | H t x ≠ x} ⊆ chartMap sign i '' (Subtype.val ⁻¹' K)) ∧
        (∀ t, ∀ x ∈ FiniteKinkBoundary.boundarySet sign, H t x = x ∧ (H t).symm x = x) ∧
        -- all-time exact image transport and genuine disjointness transport
        (∀ t (A : Set Ambient), A ⊆ sourceSet i →
          H t '' (chartMap sign i '' (Subtype.val ⁻¹' A)) = chartMap sign i '' (Subtype.val ⁻¹' (h t '' A))) ∧
        (∀ t (A B : Set Ambient), A ⊆ sourceSet i → B ⊆ sourceSet i → Disjoint (h t '' A) B →
          Disjoint (H t '' (chartMap sign i '' (Subtype.val ⁻¹' A))) (chartMap sign i '' (Subtype.val ⁻¹' B))) ∧
        -- terminal stationarity, DERIVED
        ((∀ t, 1 ≤ t → h t = h 1) → ∀ t, 1 ≤ t → H t = H 1)'''
target = ('import Poincare4D.FinitePhysicalInteriorCover\n\n' + HDR + '''
/-- **UNPROVED specification (CL-ACTUAL-FINITE-CHART-ISOTOPY).** An all-time ambient isotopy of the SAME original
finite quotient, extending an explicit LOCAL isotopy `h` of an actual canonical chart domain. It has:
- the full pointwise coordinate marking at every time, both directions;
- joint forward and inverse continuity, and `H 0 = id`;
- one common literal compact support, and the whole physical boundary fixed at all times;
- all-time image and disjointness transport;
- derived terminal stationarity.

NOT claimed: the local isotopy itself (root's cutoff), the glued Stage, corrected `C_j`, Whitney, DET. -/
def finiteChartIsotopyTarget : Prop :=
''' + BODY + '''

end Poincare4D.ActualFiniteChartIsotopyNext

#print axioms Poincare4D.ActualFiniteChartIsotopyNext.finiteChartIsotopyTarget
''')
open(os.path.join(out, 'ChartIsotopyTarget.lean'), 'w').write(target)
raw = ('import ChartIsotopyTarget\n\n' + HDR + '''
/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (hT : finiteChartIsotopyTarget) :
''' + BODY + ''' := hT

end Poincare4D.ActualFiniteChartIsotopyNext

#print axioms Poincare4D.ActualFiniteChartIsotopyNext.exactRaw
''')
open(os.path.join(out, 'ChartIsotopyRaw.lean'), 'w').write(raw)
print('ok')
