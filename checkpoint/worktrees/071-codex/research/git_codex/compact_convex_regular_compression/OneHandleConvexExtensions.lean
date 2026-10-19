import CompactConvexBoundary
import OneHandleConvex

/-! Actual one-handle applications: retain the cylindrical core, both thin
three-disks, and the chosen original points literally in the germ types. -/
noncomputable section
open Set Poincare4D LashofHandleContract
open LashofRegularGerms LashofLocalGermRestriction
open DS042OneHandleTrace DS043OneHandleConvex

namespace LashofOneHandleConvexExtensions
variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]

theorem original_core_germ_extension (g : Germ P Euclidean4 Q ({0}:Set Euclidean4)) :
    ∃ G : Germ P Euclidean4 Q handleCore,
      restrict (LashofCompactConvexBoundary.point_subset zero_mem_core) G = g :=
  LashofCompactConvexBoundary.exists_germ_extension core_compact core_convex zero_mem_core g

theorem negative_trace_germ_extension
    (g : Germ P Euclidean4 Q ({-EuclideanSpace.single (0:Fin 4) (1:ℝ)}:Set Euclidean4)) :
    ∃ G : Germ P Euclidean4 Q negativeTrace,
      restrict (LashofCompactConvexBoundary.point_subset negative_center_mem) G = g :=
  LashofCompactConvexBoundary.exists_germ_extension negative_compact negative_convex
    negative_center_mem g

theorem positive_trace_germ_extension
    (g : Germ P Euclidean4 Q ({EuclideanSpace.single (0:Fin 4) (1:ℝ)}:Set Euclidean4)) :
    ∃ G : Germ P Euclidean4 Q positiveTrace,
      restrict (LashofCompactConvexBoundary.point_subset positive_center_mem) G = g :=
  LashofCompactConvexBoundary.exists_germ_extension positive_compact positive_convex
    positive_center_mem g

end LashofOneHandleConvexExtensions
#print axioms LashofOneHandleConvexExtensions.original_core_germ_extension
#print axioms LashofOneHandleConvexExtensions.negative_trace_germ_extension
#print axioms LashofOneHandleConvexExtensions.positive_trace_germ_extension
