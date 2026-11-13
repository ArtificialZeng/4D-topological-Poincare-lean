import PlacementGeometryR3
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.PlacementContractR3
open FiniteBranchingPlumbingTower GlobalSelfPlumbing ThreadingContract

structure SourcePlacement {Q : LevelTree} (G : GeometricTower Q 5) where
  tree : LevelTree
  defining : SBDefiningData tree
  geometry : RetainedGeometry defining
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

def sourceTheorem51TargetR3 : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 5), Nonempty (SourcePlacement G)

abbrev ClosedCollar (Q : LevelTree) (b : ℝ) :=
  {z : FullHandle Q | b ≤ ‖(z.1 : ℂ)‖}
def collarRestriction (Q : LevelTree) (b a : ℝ) (h : b < a) :
    C(OpenCollar Q a,ClosedCollar Q b) :=
  ⟨fun x => ⟨(x.val.1,⟨x.val.2.val,ball_subset_closedBall x.val.2.property⟩),h.le.trans x.property.le⟩,
    by fun_prop⟩

structure AdmissibleCollar (Q : LevelTree) (cut : ℝ) where
  cut_pos : 0 < cut
  cut_lt : cut < FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks Q)
  closedCut : ℝ
  closedCut_pos : 0 < closedCut
  closedCut_lt : closedCut < cut
  closedFrame : C(ClosedCollar Q closedCut,Stage Q 5)
  embedding : IsEmbedding closedFrame
  root_eq : ∀ a (z : ClosedCollar Q closedCut), z.val = standardMark _ a → closedFrame z = rootMark Q 5 a
  boundary_contact : ∀ z, closedFrame z ∈ physicalBoundary Q 5 → closedFrame z ∈ range (rootMark Q 5)

def admissibleCollarTarget : Prop :=
  ∀ (Q : LevelTree) (_G : GeometricTower Q 5), ∃ cut : ℝ, Nonempty (AdmissibleCollar Q cut)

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

def collarLiftTarget {Q : LevelTree} {G : GeometricTower Q 5} {cut : ℝ}
    (C : AdmissibleCollar Q cut) (S : SourcePlacement G) : Prop := Nonempty (CollarLift C S)

structure ControlledSBPlacement {Q : LevelTree} (G : GeometricTower Q 5) {cut : ℝ}
    (C : AdmissibleCollar Q cut) where
  source : SourcePlacement G
  lift : CollarLift C source

/-- Source and admissible collar are selected jointly. -/
def controlledSBPlacementTargetR3 : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 5), ∃ cut : ℝ,
    ∃ C : AdmissibleCollar Q cut, Nonempty (ControlledSBPlacement G C)
end Poincare4D.PlacementContractR3
