"""Generate the FROZEN Target/Raw of CL-ACTUAL-ANNULUS-ONE-CHART-LOCALIZATION (integration abd86321f).

This localizes the ORIGINAL native annular band (`ActualTerminalCompactChartCover.nativeBand`, root b8153fb6f) into ANY
chosen canonical chart `i` and ANY compact `K ⊆ sourceSet i`. The output is finite compact pieces with:
- globally smooth coordinates in the ONE chart `i`, landing in `K`;
- the literal half-circle `θ` (as in 92f1f4d70);
- the EXACT parameter-set equality `⋃ θ j '' D j = nativeBand ⁻¹' (chartMap i '' (val⁻¹' K))`;
- the full pointwise mark, and the exact image equality with `range nativeBand ∩ chartMap i '' (val⁻¹' K)`;
- the SAME-Stage shadow marking.

An empty intersection is allowed: no nonemptiness is claimed. There is no cover, localization or differentiability
input."""
import os
here = os.path.dirname(os.path.abspath(__file__))
out = os.path.join(here, '..', 'source')
HDR = '''noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualAnnulusOneChartLocalizationNext
open Set Topology unitInterval GlobalSelfPlumbing
open scoped ContDiff
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder ActualFiniteStageRays
open ActualTerminalAnnularShadows ActualStageBoundaryLayers
open ActualTerminalCompactChartCover (nativeBand)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
'''
SHAPE = '''      (∀ j, IsCompact (D j)) ∧ (∀ j, ContDiff ℝ ∞ (b j)) ∧ (∀ j, ContinuousOn (θ j) (D j)) ∧
      (∀ j, D j ⊆ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ∧
        ((∀ p : ℝ × ℝ, θ j p = (((p.1/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)) ∨
         (∀ p : ℝ × ℝ, θ j p = ((((1+p.1)/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)))) ∧
      -- (1) every coordinate lands in the chosen compact K
      (∀ j, b j '' D j ⊆ K) ∧'''
BODY = '''  -- the ORIGINAL finite block, ONE chosen chart i, ONE chosen compact K ⊆ sourceSet i
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (r s : I),
    0 < (r : ℝ) → r < s → (s : ℝ) < 1 →
    ∀ (i : ChartIndex n) (K : Set Ambient), IsCompact K → K ⊆ sourceSet i →
    ∃ (m : ℕ) (D : Fin m → Set (ℝ × ℝ)) (b : Fin m → ℝ × ℝ → Ambient) (θ : Fin m → ℝ × ℝ → loopCircle × I)
      (hb : ∀ j p, p ∈ D j → b j p ∈ sourceSet i),
''' + SHAPE + '''
      -- (2) EXACT original parameter set
      (⋃ j, θ j '' D j) = nativeBand sign k r s ⁻¹' (chartMap sign i '' (Subtype.val ⁻¹' K)) ∧
      -- (3) full pointwise original mark in the ONE chart i
      (∀ j p (hp : p ∈ D j), chartMap sign i ⟨b j p, hb j p hp⟩ = nativeBand sign k r s (θ j p)) ∧
      -- (4) exact image equality
      (⋃ j, chartMap sign i '' (Subtype.val ⁻¹' (b j '' D j))) =
        range (nativeBand sign k r s) ∩ chartMap sign i '' (Subtype.val ⁻¹' K)) ∧
  -- (5) the SAME original Stage through the original terminal block
  (∀ (T : LevelTree) (N : ℕ) (q : TerminalPort T N) (r s : I),
    0 < (r : ℝ) → r < s → (s : ℝ) < 1 →
    ∀ (i : ChartIndex (T.kinkCount N q.1)) (K : Set Ambient), IsCompact K → K ⊆ sourceSet i →
    ∃ (m : ℕ) (D : Fin m → Set (ℝ × ℝ)) (b : Fin m → ℝ × ℝ → Ambient) (θ : Fin m → ℝ × ℝ → loopCircle × I)
      (hb : ∀ j p, p ∈ D j → b j p ∈ sourceSet i),
''' + SHAPE + '''
      (⋃ j, θ j '' D j) =
        nativeBand (T.sign N q.1) q.2 r s ⁻¹' (chartMap (T.sign N q.1) i '' (Subtype.val ⁻¹' K)) ∧
      ∀ j p (hp : p ∈ D j), stageBlock T N N le_rfl q.1 (chartMap (T.sign N q.1) i ⟨b j p, hb j p hp⟩) =
        shadow T N (originalCircle T N q) r s (θ j p))'''
target = ('import TerminalCompactChartMain\n\n' + HDR + '''
/-- **UNPROVED specification (CL-ACTUAL-ANNULUS-ONE-CHART-LOCALIZATION).** The ORIGINAL native annular band
localized into ONE chosen canonical chart `i` and ONE chosen compact `K ⊆ sourceSet i`:
- finite compact pieces with globally smooth coordinates in `K`;
- the literal half-circle parameters;
- the EXACT parameter-set and image equalities;
- the full pointwise mark, and the SAME-Stage shadow marking.

NOT claimed: changed `C_j` arcs, multi-chart iteration, old-pair protection (root), framing, Whitney, DET. -/
def annulusOneChartLocalizationTarget : Prop :=
''' + BODY + '''

end Poincare4D.ActualAnnulusOneChartLocalizationNext

#print axioms Poincare4D.ActualAnnulusOneChartLocalizationNext.annulusOneChartLocalizationTarget
''')
raw = ('import AnnulusOneChartLocalizationTarget\n\n' + HDR + '''
/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (hT : annulusOneChartLocalizationTarget) :
''' + BODY + ''' := hT

end Poincare4D.ActualAnnulusOneChartLocalizationNext

#print axioms Poincare4D.ActualAnnulusOneChartLocalizationNext.exactRaw
''')
if __name__ == '__main__':
    open(os.path.join(out, 'AnnulusOneChartLocalizationTarget.lean'), 'w').write(target)
    open(os.path.join(out, 'AnnulusOneChartLocalizationRaw.lean'), 'w').write(raw)
    print('ok')
