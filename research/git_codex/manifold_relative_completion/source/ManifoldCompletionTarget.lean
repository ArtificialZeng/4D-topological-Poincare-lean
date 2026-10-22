import RemainingManifoldTasks
import DifferentialGeometry.Topology.Manifold.InteriorChart

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ManifoldRelativeCompletion
/-- IDENTICAL full raw target, imported from the sealed preceding source.
No additional chart, output, chain or boundarylessness hypothesis. -/
def rawTarget : Prop := ManifoldRelativeImmersion.manifoldRelativeImmersionTarget
/-- The exact preceding open native-chart contract. -/
def nativeChartTarget : Prop := ManifoldRelativeImmersion.nativeInteriorChartTarget
/-- The exact preceding open finite smoothing contract. -/
def finiteSmoothingTarget : Prop := ManifoldRelativeImmersion.finiteManifoldSmoothingTarget
/-- The exact preceding open finite immersion contract. -/
def finiteImmersionTarget : Prop := ManifoldRelativeImmersion.finiteManifoldImmersionTarget
end Poincare4D.ManifoldRelativeCompletion
