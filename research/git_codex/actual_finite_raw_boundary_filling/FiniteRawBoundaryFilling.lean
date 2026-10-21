import FiniteRawBoundaryDisk
import NativeRawBoundaryBasePath

/-! Unconditional original-boundary filling and nullhomotopy for every
finite kink count, using the independently constructed actual base paths. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFiniteRawBoundaryFilling
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing unitInterval FramingInvariant
open ActualRawCorrectedTraceBridge (normalBase)

def outsidePathData (n : ℕ) : OutsidePathData n where
  path a := Classical.choose (FiniteRawBoundaryBasePath.exists_base_path_to_outer a)
  start a := (Classical.choose_spec (FiniteRawBoundaryBasePath.exists_base_path_to_outer a)).1
  outer a := (Classical.choose_spec (FiniteRawBoundaryBasePath.exists_base_path_to_outer a)).2

/-- Actual continuous boundary filling with every hole filled geometrically. -/
def boundaryFillingDisk {n : ℕ} (s : Fin n → Bool) :
    C(FiniteKinkCore.SourceDisk n,RawBoundary s) := originalBoundaryDisk s (outsidePathData n)

/-- Its rim is the literal original outer marking at full normal radius. -/
theorem boundaryFillingDisk_outerCircle {n : ℕ} (s : Fin n → Bool)
    (z : sphere (0:Plane) (FiniteKinkPorts.outerRadius n)) :
    (boundaryFillingDisk s ⟨(z:Plane),sphere_subset_closedBall z.property⟩ : RawSpace s) =
      FiniteKinkPlumbing.outerMark s (z,normalBase) :=
  originalBoundaryDisk_outerCircle s (outsidePathData n) z

/-- The ORIGINAL zero-normal outer core is zero in pi1 of the REAL boundary,
for arbitrary n and every sign assignment, including n=0. -/
theorem boundaryCoreClass_eq_one {n : ℕ} (s : Fin n → Bool) : boundaryCoreClass s = 1 :=
  boundaryCoreClass_eq_one_of_paths s (outsidePathData n)

/-- Exact terminal: a based nullhomotopy IN the original physical boundary. -/
theorem boundaryCore_null_in_boundary {n : ℕ} (s : Fin n → Bool) :
    (baseCircleLoop.map (boundaryCore s).continuous).Homotopic (Path.refl (boundaryCore s 0)) :=
  boundaryCore_null_in_boundary_of_paths s (outsidePathData n)

/-- The actual original outer longitude is zero in H1=pi1 abelianization. -/
theorem boundaryCoreNullHomologous {n : ℕ} (s : Fin n → Bool) :
    BoundaryCoreNullHomologous s := boundaryCoreNullHomologous_of_paths s (outsidePathData n)

end Poincare4D.ActualFiniteRawBoundaryFilling
