import OrigTorusIncTarget
import FixedSheetTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
open Set
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalMarkedTorusSphere
open DifferentialGeometry.Topology (CellBoundary)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualOriginalTorusCompactIncidence (unitTorus)

/-- A globally smooth parametrization of the whole original marked torus image. -/
def originalMarkedTorusSphereTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    let v := (T.children 1 w).1
    let j := (T.children 1 w).2
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    let c := ieMarkedChart T v hT j
    ∃ qT : CellBoundary 3 → ieSet T v,
      ContMDiff SphereModel JFour ∞ qT ∧ Set.range qT = c.toPartialEquiv '' unitTorus

end Poincare4D.ActualOriginalMarkedTorusSphere

#print axioms Poincare4D.ActualOriginalMarkedTorusSphere.originalMarkedTorusSphereTarget
