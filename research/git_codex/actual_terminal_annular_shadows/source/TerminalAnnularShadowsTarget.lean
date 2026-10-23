import StageBoundaryLayersMain

/-! Original finite tower terminal attaching circles and their positive-band
annular shadows (Freedman p389). Every circle is supplied, not assumed.
Zero-time embedding/smooth/general-position/Kirby data are separate. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTerminalAnnularShadows
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageConnectingSpine
open ActualFiniteStageMappingCylinder ActualFiniteStageRays ActualStageBoundaryLayers

abbrev TerminalPort (T : LevelTree) (N : ℕ) := Σ v : Vertex T N, Fin (T.kinkCount N v)

structure TerminalShadowFamily (T : LevelTree) (N : ℕ) where
  circle : TerminalPort T N → C(loopCircle,PositiveBoundary T N)
  marked : ∀ i z, (circle i z).val = stageBlock T N N le_rfl i.1
    (ExplicitFiniteGeneratorTubes.coreCircle (T.sign N i.1) i.2 z)
  circle_embedded : ∀ i, IsClosedEmbedding (circle i)
  circle_avoids_negative : ∀ i z, (circle i z).val ∉ negativeFace T N
  circles_disjoint : Pairwise (fun i j => Disjoint (range (circle i)) (range (circle j)))
  annuli_embedded : ∀ i (r s : I), 0 < r → r < s →
    IsClosedEmbedding (shadow T N (circle i) r s)
  top_marked : ∀ i (r : I) z, shadow T N (circle i) r 1 (z,1) =
    stageBlock T N N le_rfl i.1 (ExplicitFiniteGeneratorTubes.coreCircle (T.sign N i.1) i.2 z)
  endpoints : ∀ i (r s : I) z,
    shadow T N (circle i) r s (z,0) = layer T N r (circle i z) ∧
    shadow T N (circle i) r s (z,1) = layer T N s (circle i z)
  avoids_spine : ∀ i (r s : I), 0 < r → r < s →
    ∀ p, shadow T N (circle i) r s p ∉ connectingSpine T N
  avoids_negative : ∀ i (r s : I), 0 < r → r < s →
    ∀ p, shadow T N (circle i) r s p ∉ negativeFace T N
  level_slices : ∀ i (r s : I), 0 < r → r < s → ∀ t : I, r ≤ t → t ≤ s →
    range (shadow T N (circle i) r s) ∩ range (layer T N t) =
      range (fun z => layer T N t (circle i z))
  annuli_disjoint : ∀ i j, i ≠ j → ∀ r s u v : I,
    0 < r → r < s → 0 < u → u < v →
    Disjoint (range (shadow T N (circle i) r s)) (range (shadow T N (circle j) u v))

def terminalAnnularShadowsTarget : Prop :=
  ∀ (T : LevelTree) (N : ℕ), Nonempty (TerminalShadowFamily T N)

end Poincare4D.ActualTerminalAnnularShadows
#print axioms Poincare4D.ActualTerminalAnnularShadows.terminalAnnularShadowsTarget
