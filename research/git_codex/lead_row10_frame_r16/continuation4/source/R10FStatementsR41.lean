import R10FCorrectedReturn
import R10FCorrectedModel

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContinuousMap Manifold ContDiff

namespace Poincare4D.R10F.R41

open FiniteBranchingPlumbingTower (LevelTree)
open GlobalSelfPlumbing ThreadingContract PlacementContractR3 PlacementContractR4
open R4NonVacuity (actualGeometricTower5)

/-- The source on the corrected stage with the printed lower-three agreement. -/
structure SourcePlacement {Q : LevelTree} (G : GeometricTower Q 5) where
  tree : LevelTree
  defining : SBDefiningData tree
  geometry : RetainedGeometryR4 defining
  intoTower : C(defining.K,Stage Q 5)
  embedding : IsEmbedding intoTower
  negative_eq : intoTower '' range defining.closedAttaching = range (rootMark Q 5)
  boundary_meet : range intoTower ∩ physicalBoundary Q 5 = range (rootMark Q 5)
  stage_frontier : frontier (range intoTower) = intoTower '' defining.positiveFrontier
  three_spines : ∀ j : Fin 3,
    intoTower '' (defining.q '' (fun x => (defining.finiteModel 5 x).val) ''
      lowerSpine defining.spines ⟨j.val,by omega⟩) = lowerSpine G.spines ⟨j.val,by omega⟩
  smooth_retained : letI := geometry.charts; letI := G.smoothStage.charts;
    SmoothEmbedding4 (fun x : defining.Retained => intoTower x.val)
  smooth_regular : letI := geometry.regularCharts; letI := G.smoothStage.charts;
    SmoothEmbedding4 (fun x : geometry.regular => intoTower x.val)

structure CollarLift {Q : LevelTree} {G : GeometricTower Q 5} {cut : ℝ}
    (C : AdmissibleCollar Q cut) (S : SourcePlacement G) where
  collar : C(OpenCollar Q cut,S.defining.Retained)
  embedding : IsEmbedding collar
  root_eq : ∀ a : OpenTorus (CoreCassonTarget.rootKinks Q), ∀ x : OpenCollar Q cut,
    x.val = CoreCassonTarget.standardAttachingMap Q a → S.intoTower (collar x).val = rootOpen Q 5 a
  closedCollar : C(ClosedCollar Q C.closedCut,S.defining.K)
  closed_embedding : IsEmbedding closedCollar
  closed_eq : ∀ z, S.intoTower (closedCollar z) = C.closedFrame z
  restrict_eq : ∀ x, (collar x).val = closedCollar (collarRestriction Q C.closedCut cut C.closedCut_lt x)

structure SourceChoice (Q : LevelTree) (hQ : CoreCassonTarget.NoTerminalVertices Q) where
  source : SourcePlacement (actualGeometricTower5 Q hQ)
  defining_actual : R10F.DefinesActual source.defining

def SourcePlacement.ofR4 {Q : LevelTree} {G : GeometricTower Q 5}
    (S : SourcePlacementR4 G) : SourcePlacement G where
  tree := S.tree
  defining := S.defining
  geometry := S.geometry
  intoTower := S.intoTower
  embedding := S.embedding
  negative_eq := S.negative_eq
  boundary_meet := S.boundary_meet
  stage_frontier := S.stage_frontier
  three_spines j := S.four_spines ⟨j.val, by omega⟩
  smooth_retained := S.smooth_retained
  smooth_regular := S.smooth_regular

end Poincare4D.R10F.R41
