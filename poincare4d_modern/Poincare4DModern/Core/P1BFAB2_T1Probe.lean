import OAI.DifferentialTopology.Handles.AttachingCircle
import OAI.DifferentialTopology.Handles.FramedCaps
import OAI.DifferentialTopology.Handles.FrameDisk

set_option autoImplicit false
noncomputable section
namespace OAI.DifferentialTopology.Handles
open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff

-- candidate full-rank chart agreeing with the normal collapse ON the attaching circle:
--   chart (u,v) = (u, 0) is rank-2, so try instead a map that keeps the normal coordinate
--   but vanishes it only on the circle.  First: is the plain projection map a local
--   diffeomorphism anywhere?  No.  So a FramedCircle chart must be full rank.

-- Does OAI provide a standard FramedCircle of the model itself?
example : Nonempty (FramedCircle) := by
  -- use empty_framedSurface with the identity germ
  obtain ⟨t, _, hg, _⟩ := empty_framedSurface (g := id) (by
    refine ⟨?_, ?_⟩
    · intro x hx
      exact LocalDiffeoAt.id x
    · exact Set.injOn_id _)
  exact ⟨t.attachingBoundary⟩

end OAI.DifferentialTopology.Handles
