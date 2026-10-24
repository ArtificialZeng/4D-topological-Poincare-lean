"""Generate the FROZEN Target/Raw of CL-ACTUAL-FINITE-NATIVE-BAND-CORE (integration 965284265).

The setting: a FINITE family of ORIGINAL native bands in the SAME original finite quotient, with
`B := ⋃ l, range (nativeBand sign (k l) (r l) (s l))`.

(1) The ENTIRE root d08bf1215 target-core clearing statement with the single `range nativeBand` replaced by `B`. There
    is ONE common cutoff, vector and isotopy for all bands. Every other field is literally root's.
(2) My 06f377a51 nested support cover, generalized to `B`, with the per-band `cf1c23d39` local band localization at
    every outer ball.

The empty family is allowed. There is no annulus localization, successful move, cover or interiority input."""
import os
here = os.path.dirname(os.path.abspath(__file__))
out = os.path.join(here, '..', 'source')
HDR = '''noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteNativeBandCoreNext
attribute [local instance] ActualFiniteChartRelativeAvoidance.blockTopology
open Set Metric unitInterval
open scoped ContDiff
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Ambient)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualSupportedTranslation ActualSupportedCutoffIsotopy
open ActualFiniteChartRelativeAvoidance (SmoothChartTransport)
open ActualTerminalCompactChartCover (nativeBand)
'''
BODY = '''  -- (1) finite-band target-core clearing: root d08bf1215's statement with B for range nativeBand; ONE common move
  (∀ (n : ℕ) (sign : Fin n → Bool) (κ : Type) [Finite κ] (k : κ → Fin n) (r s : κ → I),
    (∀ l, 0 < (r l : ℝ) ∧ r l < s l ∧ (s l : ℝ) < 1) →
    ∀ (ι : Type) [Finite ι] (c : ι → ChartIndex n)
      (D : ι → Set ℝ) (f : ι → ℝ → Ambient)
      (i : ChartIndex n) (z : Ambient) (a b R ε : ℝ)
      (P : Set (FiniteKinkPlumbing.Space sign × FiniteKinkPlumbing.Space sign)),
      (∀ j, IsCompact (D j)) → (∀ j, ContDiff ℝ ∞ (f j)) →
      (∀ j, f j '' D j ⊆ sourceSet (c j)) →
      0 < a → a < b → b < R → 0 < ε → closedBall z R ⊆ sourceSet i →
      IsCompact P → (∀ p ∈ P, p.1 ≠ p.2) →
      ∃ (ρ : Ambient → ℝ) (v : Ambient) (h : ℝ → Ambient ≃ₜ Ambient)
        (hmem : ∀ t (p : sourceSet i), h t (p : Ambient) ∈ sourceSet i)
        (hmem' : ∀ t (p : sourceSet i), (h t).symm (p : Ambient) ∈ sourceSet i)
        (H : ℝ → FiniteKinkPlumbing.Space sign ≃ₜ FiniteKinkPlumbing.Space sign),
        Cutoff ρ (closedBall z b) (ball z R) ∧ ‖v‖ < min ε (b-a) ∧
        IsotopyControl ρ (closedBall z b) (ball z R) v h ∧
        (∀ t p, H t (chartMap sign i p) = chartMap sign i ⟨h t (p : Ambient),hmem t p⟩) ∧
        (∀ t p, (H t).symm (chartMap sign i p) = chartMap sign i ⟨(h t).symm (p : Ambient),hmem' t p⟩) ∧
        Continuous (fun p : ℝ × FiniteKinkPlumbing.Space sign => H p.1 p.2) ∧
        Continuous (fun p : ℝ × FiniteKinkPlumbing.Space sign => (H p.1).symm p.2) ∧
        H 0 = Homeomorph.refl (FiniteKinkPlumbing.Space sign) ∧
        (∀ t, 1 ≤ t → H t = H 1) ∧
        IsCompact (chartMap sign i '' (Subtype.val ⁻¹' closedBall z R)) ∧
        (∀ t x, x ∉ chartMap sign i '' (Subtype.val ⁻¹' closedBall z R) → H t x = x ∧ (H t).symm x = x) ∧
        (∀ t, closure {x | H t x ≠ x} ⊆ chartMap sign i '' (Subtype.val ⁻¹' closedBall z R)) ∧
        (∀ t x, x ∈ FiniteKinkBoundary.boundarySet sign → H t x = x ∧ (H t).symm x = x) ∧
        (∀ t p, p ∈ P → H t p.1 ≠ p.2 ∧ (H t).symm p.1 ≠ p.2) ∧
        SmoothChartTransport sign H ∧
        (∀ t x, dist (h t x) x < min ε (b-a) ∧ dist ((h t).symm x) x < min ε (b-a)) ∧
        Disjoint
          (H 1 '' (⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j))))
          ((⋃ l, range (nativeBand sign (k l) (r l) (s l))) ∩
            chartMap sign i '' (Subtype.val ⁻¹' closedBall z a))) ∧
  -- (2) finite-band nested support cover with per-band one-chart localization at every outer ball
  (∀ (n : ℕ) (sign : Fin n → Bool) (κ : Type) [Finite κ] (k : κ → Fin n) (r s : κ → I),
    (∀ l, 0 < (r l : ℝ) ∧ r l < s l ∧ (s l : ℝ) < 1) →
    ∀ (A U : Set (FiniteKinkPlumbing.Space sign)), IsCompact A → IsOpen U →
      A ∩ (⋃ l, range (nativeBand sign (k l) (r l) (s l))) ⊆ U →
    ∃ (m : ℕ) (i : Fin m → ChartIndex n) (cc : Fin m → Ambient) (ρ₁ ρ₂ ρ₃ : Fin m → ℝ),
      (∀ j, 0 < ρ₁ j ∧ ρ₁ j < ρ₂ j ∧ ρ₂ j < ρ₃ j) ∧
      (∀ j, closedBall (cc j) (ρ₃ j) ⊆ sourceSet (i j)) ∧
      (∀ j, chartMap sign (i j) '' (Subtype.val ⁻¹' closedBall (cc j) (ρ₃ j)) ⊆ U) ∧
      (A ∩ (⋃ l, range (nativeBand sign (k l) (r l) (s l))) ⊆
        ⋃ j, chartMap sign (i j) '' (Subtype.val ⁻¹' ball (cc j) (ρ₁ j))) ∧
      (∀ j, IsCompact (chartMap sign (i j) '' (Subtype.val ⁻¹' closedBall (cc j) (ρ₃ j))) ∧
        Disjoint (chartMap sign (i j) '' (Subtype.val ⁻¹' closedBall (cc j) (ρ₃ j)))
          (FiniteKinkBoundary.boundarySet sign)) ∧
      (∀ j l, ∃ (m' : ℕ) (Dl : Fin m' → Set (ℝ × ℝ)) (bl : Fin m' → ℝ × ℝ → Ambient)
          (θ : Fin m' → ℝ × ℝ → loopCircle × I) (hb : ∀ q p, p ∈ Dl q → bl q p ∈ sourceSet (i j)),
        (∀ q, IsCompact (Dl q)) ∧ (∀ q, ContDiff ℝ ∞ (bl q)) ∧ (∀ q, ContinuousOn (θ q) (Dl q)) ∧
        (∀ q, Dl q ⊆ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ∧
          ((∀ p : ℝ × ℝ, θ q p = (((p.1/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)) ∨
           (∀ p : ℝ × ℝ, θ q p = ((((1+p.1)/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)))) ∧
        (∀ q, bl q '' Dl q ⊆ closedBall (cc j) (ρ₃ j)) ∧
        (⋃ q, θ q '' Dl q) = nativeBand sign (k l) (r l) (s l) ⁻¹'
          (chartMap sign (i j) '' (Subtype.val ⁻¹' closedBall (cc j) (ρ₃ j))) ∧
        (∀ q p (hp : p ∈ Dl q), chartMap sign (i j) ⟨bl q p, hb q p hp⟩ = nativeBand sign (k l) (r l) (s l) (θ q p)) ∧
        (⋃ q, chartMap sign (i j) '' (Subtype.val ⁻¹' (bl q '' Dl q))) =
          range (nativeBand sign (k l) (r l) (s l)) ∩
            chartMap sign (i j) '' (Subtype.val ⁻¹' closedBall (cc j) (ρ₃ j))))'''
target = ('import TargetCoreTarget\n\n' + HDR + '''
/-- **UNPROVED specification (CL-ACTUAL-FINITE-NATIVE-BAND-CORE).** A FINITE family of ORIGINAL native bands:
- (1) the full root target-core clearing with ONE common move against the union `B`;
- (2) the nested support cover of `A ∩ B` with the per-band local localization.

NOT claimed: the finite multi-chart iteration (root), changed `C_j` arcs, 4.2/4.3, infinite Casson, DET. -/
def finiteNativeBandCoreTarget : Prop :=
''' + BODY + '''

end Poincare4D.ActualFiniteNativeBandCoreNext

#print axioms Poincare4D.ActualFiniteNativeBandCoreNext.finiteNativeBandCoreTarget
''')
raw = ('import FiniteNativeBandCoreTarget\n\n' + HDR + '''
/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (hT : finiteNativeBandCoreTarget) :
''' + BODY + ''' := hT

end Poincare4D.ActualFiniteNativeBandCoreNext

#print axioms Poincare4D.ActualFiniteNativeBandCoreNext.exactRaw
''')
if __name__ == '__main__':
    open(os.path.join(out, 'FiniteNativeBandCoreTarget.lean'), 'w').write(target)
    open(os.path.join(out, 'FiniteNativeBandCoreRaw.lean'), 'w').write(raw)
    print('ok')
