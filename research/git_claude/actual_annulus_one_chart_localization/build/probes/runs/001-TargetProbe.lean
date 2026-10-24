import TerminalCompactChartMain

noncomputable section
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

/-- **UNPROVED specification (CL-ACTUAL-ANNULUS-ONE-CHART-LOCALIZATION).** The ORIGINAL native annular band
localized into ONE chosen canonical chart `i` and ONE chosen compact `K ⊆ sourceSet i`:
- finite compact pieces with globally smooth coordinates in `K`;
- the literal half-circle parameters;
- the EXACT parameter-set and image equalities;
- the full pointwise mark, and the SAME-Stage shadow marking.

NOT claimed: changed `C_j` arcs, multi-chart iteration, old-pair protection (root), framing, Whitney, DET. -/
def annulusOneChartLocalizationTarget : Prop :=
  -- the ORIGINAL finite block, ONE chosen chart i, ONE chosen compact K ⊆ sourceSet i
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (r s : I),
    0 < (r : ℝ) → r < s → (s : ℝ) < 1 →
    ∀ (i : ChartIndex n) (K : Set Ambient), IsCompact K → K ⊆ sourceSet i →
    ∃ (m : ℕ) (D : Fin m → Set (ℝ × ℝ)) (b : Fin m → ℝ × ℝ → Ambient) (θ : Fin m → ℝ × ℝ → loopCircle × I)
      (hb : ∀ j p, p ∈ D j → b j p ∈ sourceSet i),
      (∀ j, IsCompact (D j)) ∧ (∀ j, ContDiff ℝ ∞ (b j)) ∧ (∀ j, ContinuousOn (θ j) (D j)) ∧
      (∀ j, D j ⊆ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ∧
        ((∀ p : ℝ × ℝ, θ j p = (((p.1/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)) ∨
         (∀ p : ℝ × ℝ, θ j p = ((((1+p.1)/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)))) ∧
      -- (1) every coordinate lands in the chosen compact K
      (∀ j, b j '' D j ⊆ K) ∧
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
      (∀ j, IsCompact (D j)) ∧ (∀ j, ContDiff ℝ ∞ (b j)) ∧ (∀ j, ContinuousOn (θ j) (D j)) ∧
      (∀ j, D j ⊆ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ∧
        ((∀ p : ℝ × ℝ, θ j p = (((p.1/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)) ∨
         (∀ p : ℝ × ℝ, θ j p = ((((1+p.1)/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)))) ∧
      -- (1) every coordinate lands in the chosen compact K
      (∀ j, b j '' D j ⊆ K) ∧
      (⋃ j, θ j '' D j) =
        nativeBand (T.sign N q.1) q.2 r s ⁻¹' (chartMap (T.sign N q.1) i '' (Subtype.val ⁻¹' K)) ∧
      ∀ j p (hp : p ∈ D j), stageBlock T N N le_rfl q.1 (chartMap (T.sign N q.1) i ⟨b j p, hb j p hp⟩) =
        shadow T N (originalCircle T N q) r s (θ j p))

end Poincare4D.ActualAnnulusOneChartLocalizationNext

#print axioms Poincare4D.ActualAnnulusOneChartLocalizationNext.annulusOneChartLocalizationTarget
