import I4VFrontierSplit
import I4VSideCollarHomotopy
import I4VChartMoveHomotopy
import I4VPathTransport
import I4VHalfBallHomotopy
import I4VJoinedTipsHomotopy
import I4VEndPrepareHomotopy
import I4VEndConnHomotopy
import I4VHomotopicArcSite
import I4VCloseI4

/-! Full-packet signature & axiom audit for `I4V` (`LEAD-R17-H1-I4ARC`). -/
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4V

-- Gate root 1 (T2): exact required type on arbitrary R
#check (i4HomotopicHalfArcLeaf_holds :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
    (R : OriginalCountableMorseDecomposition.OriginalRealization U),
    I4U.I4HomotopicHalfArcLeaf R)

-- Gate root 2 (T3): exact required type on arbitrary R
#check (i4GeometryWR22_holds :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : TopologicalSpace.Opens P}
    (R : OriginalCountableMorseDecomposition.OriginalRealization U),
    I4C.i4GeometryWR22 R)

-- Axiom audits on ALL headline theorems
#print axioms band_open_between_compact
#print axioms exists_nearby_distinct_frontierSide
#print axioms push_side_path_into_interiorX_homotopic
#print axioms exists_homotopic_half_arcRequest
#print axioms convex_chartMove_homotopic_id
#print axioms convex_ball_paths_homotopic
#print axioms path_convex_transport
#print axioms joined_tips_path_homotopic
#print axioms homotopic_end_prepare
#print axioms homotopic_connector_for_prepared
#print axioms homotopic_arcSite_holds
#print axioms singleHalfOneSite_homotopic_of_arcRequest
#print axioms i4HomotopicHalfArcLeaf_holds
#print axioms i4GeometryWR22_holds
#print axioms exists_anchored_i4_closed

end Poincare4D.H1.Handle.I4V
