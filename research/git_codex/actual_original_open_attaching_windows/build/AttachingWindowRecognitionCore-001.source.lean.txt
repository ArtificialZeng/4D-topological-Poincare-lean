import WindowHomeomorphCore
import WindowClosureCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalOpenWindows
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalFiniteCollars ActualOriginalAttachingCollar

theorem attachingWindowRecognitionTarget_holds : attachingWindowRecognitionTarget := by
  intro X _ _ _ _ B c
  exact ⟨{
    closed_range := actual_closed_window_range B c
    strict_range := actual_strict_window_range B c
    ambient_open := actual_window_ambient_open B c
    homeomorph := actualWindowHomeomorph B c
    homeomorph_apply := fun _ => rfl
    inverse_circle := fun _ => rfl
    inverse_radial := fun _ => rfl
    inverse_normal := fun _ => rfl
    open_embedding := actual_strict_window_open_embedding B c
    core_inside := original_core_inside_window B c
    closure_eq := actual_window_closure B c
    compact_closed := actual_closed_window_compact B c
    physical_side := fun p => c.cell_iff (strictToClosed p)
    physical_frontier := fun p => c.frontier_iff (strictToClosed p)
    native_chart_mark := fun p => c.chart_identity (strictToClosed p)
    original_zero_mark := fun u t => c.zero_core u ⟨t.val,⟨t.property.1.le,t.property.2.le⟩⟩
    parameter_left := fun p => c.parameter_left (strictToClosed p) }⟩

end Poincare4D.ActualOriginalOpenWindows
#print axioms Poincare4D.ActualOriginalOpenWindows.attachingWindowRecognitionTarget_holds
