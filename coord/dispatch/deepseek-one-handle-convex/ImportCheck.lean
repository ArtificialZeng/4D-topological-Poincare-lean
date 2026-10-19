import OneHandleTraces
import PhysicalCoreCompression
import Mathlib.Analysis.Normed.Module.Convex
set_option autoImplicit false
open Set Poincare4D LashofHandleContract DS042OneHandleTrace
#check handleCore
#check negativeTrace
#check positiveTrace
#check negative_closed
#check positive_closed
#check zero_mem_core
#check LashofPhysicalCoreCompression.oneCoordinates
#check LashofPhysicalCoreCompression.one_core
#check Convex
#check convex_closedBall
#check IsCompact.of_isClosed_subset
#check (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : Euclidean4)
#print axioms LashofPhysicalCoreCompression.one_core
#print axioms DS042OneHandleTrace.negative_closed
