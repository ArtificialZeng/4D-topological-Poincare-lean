import TerminalCompactChartMain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTerminalShadowChartPiecesNext
open Set Topology unitInterval GlobalSelfPlumbing
open scoped ContDiff
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder ActualFiniteStageRays
open ActualTerminalAnnularShadows ActualStageBoundaryLayers
open ActualTerminalCompactChartCover (nativeBand)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)

/-- **UNPROVED specification (CL-ACTUAL-TERMINAL-SHADOW-CHART-PIECES).** These are finite compact pieces with GLOBALLY
smooth canonical-chart coordinates of the ORIGINAL native terminal annular band.
- Every endpoint is retained, and the cover is the whole parameter space.
- The literal half-circle parameter forms are pinned.
- The marking is pointwise, and it is transported to the SAME-Stage shadow.

NOT claimed: changed `C_j` arcs, localization, framing, Whitney, DET, 4.3. -/
def terminalShadowChartPiecesTarget : Prop :=
  -- (1) the ORIGINAL finite block: smooth canonical-chart pieces of the native annular band, whole parameter space
  (∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (r s : I),
    0 < (r : ℝ) → r < s → (s : ℝ) < 1 →
    ∃ (m : ℕ) (c : Fin m → ChartIndex n) (D : Fin m → Set (ℝ × ℝ))
      (b : Fin m → ℝ × ℝ → Ambient) (θ : Fin m → ℝ × ℝ → loopCircle × I)
      (hb : ∀ j p, p ∈ D j → b j p ∈ sourceSet (c j)),
      (∀ j, IsCompact (D j)) ∧ (∀ j, ContDiff ℝ ∞ (b j)) ∧ (∀ j, ContinuousOn (θ j) (D j)) ∧
      (⋃ j, θ j '' D j) = univ ∧
      (∀ j, D j ⊆ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ∧
        ((∀ p : ℝ × ℝ, θ j p = (((p.1/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)) ∨
         (∀ p : ℝ × ℝ, θ j p = ((((1+p.1)/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)))) ∧
      ∀ j p (hp : p ∈ D j), chartMap sign (c j) ⟨b j p, hb j p hp⟩ = nativeBand sign k r s (θ j p)) ∧
  -- (2) the SAME original Stage: the same pieces through the original terminal block mark the actual shadow
  (∀ (T : LevelTree) (N : ℕ) (i : TerminalPort T N) (r s : I),
    0 < (r : ℝ) → r < s → (s : ℝ) < 1 →
    ∃ (m : ℕ) (c : Fin m → ChartIndex (T.kinkCount N i.1)) (D : Fin m → Set (ℝ × ℝ))
      (b : Fin m → ℝ × ℝ → Ambient) (θ : Fin m → ℝ × ℝ → loopCircle × I)
      (hb : ∀ j p, p ∈ D j → b j p ∈ sourceSet (c j)),
      (∀ j, IsCompact (D j)) ∧ (∀ j, ContDiff ℝ ∞ (b j)) ∧ (∀ j, ContinuousOn (θ j) (D j)) ∧
      (⋃ j, θ j '' D j) = univ ∧
      (∀ j, D j ⊆ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ∧
        ((∀ p : ℝ × ℝ, θ j p = (((p.1/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)) ∨
         (∀ p : ℝ × ℝ, θ j p = ((((1+p.1)/2 : ℝ) : loopCircle), projIcc (0:ℝ) 1 zero_le_one p.2)))) ∧
      ∀ j p (hp : p ∈ D j), stageBlock T N N le_rfl i.1 (chartMap (T.sign N i.1) (c j) ⟨b j p, hb j p hp⟩) =
        shadow T N (originalCircle T N i) r s (θ j p))

end Poincare4D.ActualTerminalShadowChartPiecesNext

#print axioms Poincare4D.ActualTerminalShadowChartPiecesNext.terminalShadowChartPiecesTarget
