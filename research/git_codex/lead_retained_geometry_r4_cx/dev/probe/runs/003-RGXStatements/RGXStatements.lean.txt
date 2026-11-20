import PlacementSanityR3

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.PlacementContractR4
open FiniteBranchingPlumbingTower (LevelTree rootVertex)
open GlobalSelfPlumbing ThreadingContract PlacementContractR3

/-- The retained atlas is exactly the transported certified finite atlas. -/
structure RetainedGeometryR4 {T : LevelTree} (D : SBDefiningData T) where
  hausdorff : T2Space D.K
  dense : DenseRange (Subtype.val : D.Retained → D.K)
  endPoint : D.limitSet
  attaching_mem : ∀ a, D.openAttaching a ∈ D.positiveFrontierᶜ
  finiteCharts : ∀ n, D.FiniteChart n → OpenPartialHomeomorph (EuclideanHalfSpace 4) D.Retained
  source_eq : ∀ n c, (finiteCharts n c).source = {p | p ∈ c.val.target ∧ D.stableFinitePoint n (c.val.symm p)}
  value_eq : ∀ n c p, p ∈ (finiteCharts n c).source →
    (finiteCharts n c p).val = D.finitePoint n (c.val.symm p)
  charts : ChartedSpace (EuclideanHalfSpace 4) D.Retained
  atlas_eq : charts.atlas = ⋃ n, range (fun c => (finiteCharts n c).symm)
  manifold : letI := charts; IsManifold (𝓡∂ 4) ∞ D.Retained
  regular : Set D.K
  regular_eq : regular = (D.q '' D.limitSet)ᶜ
  retained_regular : ∀ x : D.Retained, x.val ∈ regular
  regularCharts : ChartedSpace (EuclideanHalfSpace 4) regular
  regularManifold : letI := regularCharts; IsManifold (𝓡∂ 4) ∞ regular
  regular_chart_eq : ∀ n c, ∃ r ∈ regularCharts.atlas,
    (finiteCharts n c).source ⊆ r.target ∧
    ∀ p, p ∈ (finiteCharts n c).source → (r.symm p).val = (finiteCharts n c p).val
  retained_smooth : letI := charts; letI := regularCharts;
    SmoothEmbedding4 (fun x : D.Retained => (⟨x.val,retained_regular x⟩ : regular))

structure SourcePlacementR4 {Q : LevelTree} (G : GeometricTower Q 5) where
  tree : LevelTree
  defining : SBDefiningData tree
  geometry : RetainedGeometryR4 defining
  intoTower : C(defining.K,Stage Q 5)
  embedding : IsEmbedding intoTower
  negative_eq : intoTower '' range defining.closedAttaching = range (rootMark Q 5)
  boundary_meet : range intoTower ∩ physicalBoundary Q 5 = range (rootMark Q 5)
  stage_frontier : frontier (range intoTower) = intoTower '' defining.positiveFrontier
  four_spines : ∀ j : Fin 4,
    intoTower '' (defining.q '' (fun x => (defining.finiteModel 5 x).val) ''
      lowerSpine defining.spines ⟨j.val,by omega⟩) = lowerSpine G.spines ⟨j.val,by omega⟩
  smooth_retained : letI := geometry.charts; letI := G.smoothStage.charts;
    SmoothEmbedding4 (fun x : defining.Retained => intoTower x.val)
  smooth_regular : letI := geometry.regularCharts; letI := G.smoothStage.charts;
    SmoothEmbedding4 (fun x : geometry.regular => intoTower x.val)

def sourceTheorem51TargetR4 : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 5), Nonempty (SourcePlacementR4 G)

structure CollarLiftR4 {Q : LevelTree} {G : GeometricTower Q 5} {cut : ℝ}
    (C : AdmissibleCollar Q cut) (S : SourcePlacementR4 G) where
  collar : C(OpenCollar Q cut,S.defining.Retained)
  embedding : IsEmbedding collar
  root_eq : ∀ a : OpenTorus (CoreCassonTarget.rootKinks Q), ∀ x : OpenCollar Q cut,
    x.val = CoreCassonTarget.standardAttachingMap Q a → S.intoTower (collar x).val = rootOpen Q 5 a
  closedCollar : C(ClosedCollar Q C.closedCut,S.defining.K)
  closed_embedding : IsEmbedding closedCollar
  closed_eq : ∀ z, S.intoTower (closedCollar z) = C.closedFrame z
  restrict_eq : ∀ x, (collar x).val = closedCollar (collarRestriction Q C.closedCut cut C.closedCut_lt x)

def collarLiftTargetR4 {Q : LevelTree} {G : GeometricTower Q 5} {cut : ℝ}
    (C : AdmissibleCollar Q cut) (S : SourcePlacementR4 G) : Prop := Nonempty (CollarLiftR4 C S)

structure ControlledSBPlacementR4 {Q : LevelTree} (G : GeometricTower Q 5) {cut : ℝ}
    (C : AdmissibleCollar Q cut) where
  source : SourcePlacementR4 G
  lift : CollarLiftR4 C source

/-- Source and admissible collar are selected jointly. -/
def controlledSBPlacementTargetR4 : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 5), ∃ cut : ℝ,
    ∃ C : AdmissibleCollar Q cut, Nonempty (ControlledSBPlacementR4 G C)
end Poincare4D.PlacementContractR4
