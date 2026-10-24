import WholeChildImageCoverCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualWholeChildImageCover
open Set Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas (lChartedSpace)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualTruncatedThirdCoreIncidence (truncC3Map)

theorem wholeChildImageCover_raw :
  ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    ∃ (n : ℕ) (e : Fin n → ℂ → ieSet T (T.children 1 w).1) (L : Fin n → Set ℂ),
      (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (L i)) ∧
      (∀ z : FiniteKinkCore.SourceDisk (T.kinkCount 2 w),
        ∃ i, ∃ x ∈ L i, e i x = truncC3Map T w (Sum.inl z)) ∧
      range (fun z : FiniteKinkCore.SourceDisk (T.kinkCount 2 w) => truncC3Map T w (Sum.inl z)) ⊆
        ⋃ i, e i '' L i := wholeChildImageCoverTarget_holds

/-- The exact range cover for the finite-sheet Sard consumer. -/
theorem wholeChildImageCover_range (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) :
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    ∃ (n : ℕ) (e : Fin n → ℂ → ieSet T (T.children 1 w).1) (L : Fin n → Set ℂ),
      (∀ i, ContMDiff IPlane JFour ∞ (e i)) ∧ (∀ i, IsCompact (L i)) ∧
      range (fun z : FiniteKinkCore.SourceDisk (T.kinkCount 2 w) => truncC3Map T w (Sum.inl z)) ⊆
        ⋃ i, e i '' L i := by
  obtain ⟨n, e, L, he, hL, _, hrange⟩ := wholeChildImageCoverTarget_holds T hT w
  exact ⟨n, e, L, he, hL, hrange⟩

end Poincare4D.ActualWholeChildImageCover
#print axioms Poincare4D.ActualWholeChildImageCover.wholeChildImageCoverTarget_holds
#print axioms Poincare4D.ActualWholeChildImageCover.wholeChildImageCover_raw
#print axioms Poincare4D.ActualWholeChildImageCover.wholeChildImageCover_range
