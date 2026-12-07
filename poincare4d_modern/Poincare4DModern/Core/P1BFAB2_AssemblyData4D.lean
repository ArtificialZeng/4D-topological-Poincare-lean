import Poincare4DModern.Core.OAIPreparedGeometricTowerAssemblyV3_4D
import OAI.DifferentialTopology.Handles.NewCap
import OAI.DifferentialTopology.Handles.StackTowers
import OAI.DifferentialTopology.Handles.ExtendStage
import OAI.DifferentialTopology.Handles.FrameDisk
import OAI.DifferentialTopology.Handles.TowerCollars
import OAI.DifferentialTopology.Handles.CornerTori

/-!
# FAB2 — the ambient assembly data for one Whitney index

The data of an admissible four-level OAI tower carrying the *prescribed*
attaching germ `OG.b_W k`, sitting in an open model chart of the ambient
manifold `M`.  This is the single geometric object the pillar-1B assembly
residual needs and that no other lane constructs.

Split out of `Core/P1BFAB2_TowerAssembly4D.lean` so that the assembly
proposition and the data structure can be imported independently.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open scoped Manifold ContDiff
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## The ambient assembly data for one Whitney index

It consists of

* `tower`: an admissible OAI tower in the model `complexTwoSpace` with the
  four-level capping pattern;
* `W`: an open subset of the model carrying the tower;
* `V`, `chart`: the open region of `M` carrying the tower and the model chart;
* `germ`: the tower's attaching germ is the prescribed boundary, read through
  the model chart. -/
structure FAB2AssemblyData {M : Type} [TopologicalSpace M] {K : Set M}
    (b : FramedDiskBoundary M K) where
  /-- The admissible OAI tower with the prescribed attaching germ. -/
  tower : Tower
  /-- Its admissibility. -/
  admissible : tower.Admissible
  /-- The four-level capping pattern. -/
  levels : tower.HasLevels Tower.cappingPattern
  /-- The open region of the model carrying the tower. -/
  W : Set complexTwoSpace
  /-- The open region of `M` carrying the tower. -/
  V : Set M
  /-- The model chart. -/
  chart : V ≃ₜ W
  /-- The tower lies in the model region. -/
  tower_sub : tower.interiorSupport ⊆ W
  /-- The tower's attaching circle lies in the model region. -/
  germ_sub : tower.attachingBoundary.support ⊆ W
  /-- The attaching germ of the tower is the prescribed boundary, transported
  into `M` through the model chart.  The tower's attaching circle is the unit
  circle in the model; the prescribed boundary is read off the model chart. -/
  germ : ∀ p : ↑attachingRegion,
    b.map p = chart.symm ⟨tower.attachingBoundary.chart
        (oaiEuc2Iso p.1.1, 0),
      germ_sub (by
        have hz : tower.attachingBoundary.chart (oaiEuc2Iso p.1.1, 0)
            ∈ tower.attachingBoundary.support := by
          rw [FramedCircle.support, mem_image]
          refine ⟨(oaiEuc2Iso p.1.1, 0), ?_, rfl⟩
          refine attachingCircle_iff.mpr ⟨?_, rfl⟩
          have hn : ‖(oaiEuc2Iso p.1.1 : ℂ)‖ = 1 := by
            rw [LinearIsometryEquiv.norm_map]
            exact mem_sphere_zero_iff_norm.mp p.2
          exact hn
        exact hz)⟩


end Poincare4DModern.Core
