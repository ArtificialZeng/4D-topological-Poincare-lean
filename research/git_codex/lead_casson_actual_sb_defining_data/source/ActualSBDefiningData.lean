import ActualSBDefiningTransport

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualSBDefining
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open PlacementContractR3 (FullHandle Stage SBDefiningData RootTorus rootMark standardMark)
open GlobalSelfPlumbing (Ambient)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open CassonDesignRealization.ArbitraryTree
  (actualRegions nodeEmbedding actualFiniteModel actualFiniteModel_coherent
    actualFiniteModel_root definingRegionsStrictNesting_holds)
open CorrectedPresentation (definingRegion)

/-- The literal placement record over the original, closed defining regions. -/
def actualSBDefiningData (T : LevelTree) (hT : NoTerminalVertices T) : SBDefiningData T where
  infinite := hT
  calibration := PlacementContractR3.correctedCalibration
  spines := SpinesR3Assembly.finiteSpines T 5
  region := definingRegion T
  slice := actualSlice T
  compact n v := (actualRegions T).compact (n+1) v
  nonempty n v := (actualRegions T).nonempty (n+1) v
  nested := definingRegionsStrictNesting_holds T
  disjoint n := (actualRegions T).disjoint (n+1)
  finiteModel := actualFiniteModel T
  finite_coherent := actualFiniteModel_coherent T
  finite_root := actualFiniteModel_root T
  smoothStage := certifiedSmoothStage T
  exteriorCharts := actualExteriorCharts T
  exteriorManifold := actualExterior_isManifold T
  finite_forward := actualExterior_forward T
  finite_inverse := actualExterior_inverse T

theorem actualSBDefiningData_region (T : LevelTree) (hT : NoTerminalVertices T) :
    (actualSBDefiningData T hT).region = definingRegion T := rfl

theorem actualSBDefiningData_finiteModel (T : LevelTree) (hT : NoTerminalVertices T) (n : ℕ) :
    (actualSBDefiningData T hT).finiteModel n = actualFiniteModel T n := rfl

theorem actualSBDefiningData_smoothStage (T : LevelTree) (hT : NoTerminalVertices T) :
    (actualSBDefiningData T hT).smoothStage = certifiedSmoothStage T := rfl

theorem actualSBDefiningData_exteriorCharts (T : LevelTree) (hT : NoTerminalVertices T) (n : ℕ) :
    (actualSBDefiningData T hT).exteriorCharts n = actualExteriorCharts T n := rfl

theorem actualSBDefiningData_alphabet_positive (T : LevelTree) (hT : NoTerminalVertices T)
    (d : ℕ) (v : Vertex T d) : 0 < T.kinkCount d v :=
  (actualSBDefiningData T hT).infinite d v

theorem actualSBDefiningData_slice_val (T : LevelTree) (hT : NoTerminalVertices T)
    (n : ℕ) (v : Vertex T (n+1)) (x : FullHandle T) :
    ((actualSBDefiningData T hT).slice n v x).val =
      nodeEmbedding T (n+1) v (sliceCoordinates T n v x) :=
  actualSlice_val T n v x

theorem actualSBDefiningData_finite_ambient (T : LevelTree) (hT : NoTerminalVertices T)
    (n : ℕ) (x : Stage T n) : ((actualSBDefiningData T hT).finiteModel n x).val = x.val :=
  rfl

theorem actualSBDefiningData_finite_root (T : LevelTree) (hT : NoTerminalVertices T)
    (n : ℕ) (a : RootTorus T) :
    ((actualSBDefiningData T hT).finiteModel n (rootMark T n a)).val =
      standardMark (rootKinks T) a :=
  (actualSBDefiningData T hT).finite_root n a

theorem actualSBDefiningData_exterior_atlas (T : LevelTree) (hT : NoTerminalVertices T) (n : ℕ) :
    ((actualSBDefiningData T hT).exteriorCharts n).atlas =
      (fun c : OpenPartialHomeomorph (Stage T n) (EuclideanHalfSpace 4) =>
        (actualFiniteModel T n).symm.toOpenPartialHomeomorph.trans c) ''
          (certifiedSmoothStage T n).charts.atlas :=
  actualExteriorCharts_atlas T n

theorem actualSBDefiningData_block_charts (T : LevelTree) (hT : NoTerminalVertices T)
    (n d : ℕ) (hd : d ≤ n) (v : Vertex T d) (i : Option (FiniteKinkPorts.Label (T.kinkCount d v))) :
    letI := ((actualSBDefiningData T hT).smoothStage n).charts
    ∃ φ : PartialDiffeomorph 𝓘(ℝ,Ambient) (𝓡∂ 4) Ambient (Stage T n) ∞,
      φ.source = ThreeStageSmoothAtlas.blockSrc i ∧
      ∀ p hp, φ p = PlacementContractR3.blockIn T n d hd v
        (ThreeStageSmoothAtlas.blockMap (T.sign d v) i ⟨p,hp⟩).val :=
  ((actualSBDefiningData T hT).smoothStage n).block_charts d hd v i

theorem actualSBDefiningData_transported_block_charts (T : LevelTree) (hT : NoTerminalVertices T)
    (n d : ℕ) (hd : d ≤ n) (v : Vertex T d) (i : Option (FiniteKinkPorts.Label (T.kinkCount d v))) :
    letI : ChartedSpace (EuclideanHalfSpace 4) (Exterior T n) :=
      (actualSBDefiningData T hT).exteriorCharts n
    ∃ φ : PartialDiffeomorph 𝓘(ℝ,Ambient) (𝓡∂ 4) Ambient (Exterior T n) ∞,
      φ.source = ThreeStageSmoothAtlas.blockSrc i ∧
      ∀ p hp, φ p = (actualSBDefiningData T hT).finiteModel n
        (PlacementContractR3.blockIn T n d hd v
          (ThreeStageSmoothAtlas.blockMap (T.sign d v) i ⟨p,hp⟩).val) :=
  actualExterior_block_charts T n d hd v i

/-- The exact record consumer with the specified original fields. -/
theorem actualSBDefiningDataTarget_holds : ActualSBDefiningDataTarget := by
  intro T hT
  exact ⟨actualSBDefiningData T hT, rfl, fun _ => HEq.rfl, rfl⟩

end Poincare4D.ActualSBDefining
