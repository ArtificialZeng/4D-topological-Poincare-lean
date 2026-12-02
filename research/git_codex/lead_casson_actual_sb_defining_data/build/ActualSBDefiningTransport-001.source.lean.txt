import ActualSBDefiningTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualSBDefining
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (FullHandle Stage)
open GlobalSelfPlumbing (Ambient)
open CassonMarkedFamily.Arbitrary (baseRescale)
open CassonDesignRealization.ArbitraryTree
  (NodeHandle nodeEmbedding isClosedEmbedding_nodeEmbedding actualFiniteModel)
open CorrectedPresentation (definingRegion)
open DifferentialGeometry.Manifold.Homeomorph
  (pullbackChartedSpace chartAt_pullback instIsManifoldPullback
    contMDiff_pullback contMDiff_symm_pullback pullbackDiffeomorph)

/-- The root and node coordinates differ only in their original base radii. -/
def sliceCoordinates (T : LevelTree) (n : ℕ) (v : Vertex T (n+1)) :
    FullHandle T ≃ₜ NodeHandle T (n+1) v :=
  (baseRescale (CoreCassonTarget.rootKinks T)).trans (baseRescale (T.kinkCount (n+1) v)).symm

theorem sliceCoordinates_normal (T : LevelTree) (n : ℕ) (v : Vertex T (n+1))
    (x : FullHandle T) : (sliceCoordinates T n v x).2 = x.2 := rfl

theorem sliceCoordinates_symm_normal (T : LevelTree) (n : ℕ) (v : Vertex T (n+1))
    (y : NodeHandle T (n+1) v) : ((sliceCoordinates T n v).symm y).2 = y.2 := rfl

/-- The real slice is the original node embedded onto its original closed range. -/
def actualSlice (T : LevelTree) (n : ℕ) (v : Vertex T (n+1)) :
    FullHandle T ≃ₜ definingRegion T n v :=
  (sliceCoordinates T n v).trans (isClosedEmbedding_nodeEmbedding T (n+1) v).isEmbedding.toHomeomorph

theorem actualSlice_val (T : LevelTree) (n : ℕ) (v : Vertex T (n+1)) (x : FullHandle T) :
    (actualSlice T n v x).val = nodeEmbedding T (n+1) v (sliceCoordinates T n v x) := rfl

/-- Pull back the chosen original stage atlas by the literal finite model's inverse. -/
@[instance_reducible] def actualExteriorCharts (T : LevelTree) (n : ℕ) :
    ChartedSpace (EuclideanHalfSpace 4) (Exterior T n) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (Stage T n) := (certifiedSmoothStage T n).charts
  exact pullbackChartedSpace (actualFiniteModel T n).symm

theorem actualExteriorCharts_atlas (T : LevelTree) (n : ℕ) :
    (actualExteriorCharts T n).atlas =
      (fun c : OpenPartialHomeomorph (Stage T n) (EuclideanHalfSpace 4) =>
        (actualFiniteModel T n).symm.toOpenPartialHomeomorph.trans c) ''
          (certifiedSmoothStage T n).charts.atlas := rfl

theorem actualExteriorCharts_chartAt (T : LevelTree) (n : ℕ) (x : Exterior T n) :
    letI := (certifiedSmoothStage T n).charts
    letI := actualExteriorCharts T n
    chartAt (EuclideanHalfSpace 4) x =
      (actualFiniteModel T n).symm.toOpenPartialHomeomorph.trans
        (chartAt (EuclideanHalfSpace 4) ((actualFiniteModel T n).symm x)) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (Stage T n) := (certifiedSmoothStage T n).charts
  exact chartAt_pullback (actualFiniteModel T n).symm x

theorem actualExterior_isManifold (T : LevelTree) (n : ℕ) :
    letI := actualExteriorCharts T n
    IsManifold (𝓡∂ 4) ∞ (Exterior T n) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (Stage T n) := (certifiedSmoothStage T n).charts
  let : IsManifold (𝓡∂ 4) ∞ (Stage T n) := (certifiedSmoothStage T n).manifold
  exact instIsManifoldPullback (I := 𝓡∂ 4) (n := ∞) (actualFiniteModel T n).symm

theorem actualExterior_forward (T : LevelTree) (n : ℕ) :
    letI := (certifiedSmoothStage T n).charts
    letI := actualExteriorCharts T n
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (actualFiniteModel T n) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (Stage T n) := (certifiedSmoothStage T n).charts
  let : IsManifold (𝓡∂ 4) ∞ (Stage T n) := (certifiedSmoothStage T n).manifold
  simpa only [Homeomorph.symm_symm] using
    contMDiff_symm_pullback (I := 𝓡∂ 4) (n := ∞) (actualFiniteModel T n).symm

theorem actualExterior_inverse (T : LevelTree) (n : ℕ) :
    letI := (certifiedSmoothStage T n).charts
    letI := actualExteriorCharts T n
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (actualFiniteModel T n).symm := by
  let : ChartedSpace (EuclideanHalfSpace 4) (Stage T n) := (certifiedSmoothStage T n).charts
  let : IsManifold (𝓡∂ 4) ∞ (Stage T n) := (certifiedSmoothStage T n).manifold
  exact contMDiff_pullback (I := 𝓡∂ 4) (n := ∞) (actualFiniteModel T n).symm

/-- The actual finite model as a diffeomorphism in the specified atlases. -/
def actualExteriorDiffeomorph (T : LevelTree) (n : ℕ) :
    letI := (certifiedSmoothStage T n).charts
    letI := actualExteriorCharts T n
    Stage T n ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ Exterior T n := by
  let : ChartedSpace (EuclideanHalfSpace 4) (Stage T n) := (certifiedSmoothStage T n).charts
  let : IsManifold (𝓡∂ 4) ∞ (Stage T n) := (certifiedSmoothStage T n).manifold
  let : ChartedSpace (EuclideanHalfSpace 4) (Exterior T n) := actualExteriorCharts T n
  exact (pullbackDiffeomorph (I := 𝓡∂ 4) (n := ∞) (actualFiniteModel T n).symm).symm

theorem actualExteriorDiffeomorph_apply (T : LevelTree) (n : ℕ) (x : Stage T n) :
    letI := (certifiedSmoothStage T n).charts
    letI := actualExteriorCharts T n
    (actualExteriorDiffeomorph T n) x = actualFiniteModel T n x := rfl

theorem actualExteriorDiffeomorph_symm_apply (T : LevelTree) (n : ℕ) (x : Exterior T n) :
    letI := (certifiedSmoothStage T n).charts
    letI := actualExteriorCharts T n
    (actualExteriorDiffeomorph T n).symm x = (actualFiniteModel T n).symm x := rfl

/-- The original prescribed block maps, composed with the exact exterior
diffeomorphism. Their full source is inherited from the original stage charts. -/
theorem actualExterior_block_charts (T : LevelTree) (n d : ℕ) (hd : d ≤ n)
    (v : Vertex T d) (i : Option (FiniteKinkPorts.Label (T.kinkCount d v))) :
    letI := actualExteriorCharts T n
    ∃ ψ : PartialDiffeomorph 𝓘(ℝ,Ambient) (𝓡∂ 4) Ambient (Exterior T n) ∞,
      ψ.source = ThreeStageSmoothAtlas.blockSrc i ∧
      ∀ p hp, ψ p = actualFiniteModel T n
        (PlacementContractR3.blockIn T n d hd v
          (ThreeStageSmoothAtlas.blockMap (T.sign d v) i ⟨p,hp⟩).val) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (Stage T n) := (certifiedSmoothStage T n).charts
  let : ChartedSpace (EuclideanHalfSpace 4) (Exterior T n) := actualExteriorCharts T n
  obtain ⟨φ,hsrc,hread⟩ := (certifiedSmoothStage T n).block_charts d hd v i
  let ψ := φ.trans (actualExteriorDiffeomorph T n).toPartialDiffeomorph
  refine ⟨ψ, ?_, ?_⟩
  · change φ.source ∩ (fun p => φ p) ⁻¹' univ = _
    rw [preimage_univ, inter_univ, hsrc]
  · intro p hp
    change (actualExteriorDiffeomorph T n) (φ p) = _
    rw [actualExteriorDiffeomorph_apply, hread p hp]

end Poincare4D.ActualSBDefining
