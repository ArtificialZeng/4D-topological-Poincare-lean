import B7OutsideRadialPush
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
open Set Metric Topology
namespace Poincare4D.B7PositiveRoot
open GlobalSelfPlumbing (Plane portRadius normalRadius)
open PlacementContract (PositiveBoundary)
open scoped unitInterval

theorem outsideBase_pathConnected (n : ℕ) : PathConnectedSpace (FiniteKinkPorts.Base n) :=
  isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_outsideBase n)

private theorem normalCircle_pathConnected :
    PathConnectedSpace ↥(sphere (0 : Plane) normalRadius) := by
  have hd : 1 < Module.rank ℝ Plane := by rw [Complex.rank_real_complex]; norm_num
  exact isPathConnected_iff_pathConnectedSpace.mp
    (isPathConnected_sphere hd _ (by norm_num [normalRadius]))

theorem outsideRim_pathConnected (n : ℕ) : PathConnectedSpace (OutsideRim n) := by
  let : PathConnectedSpace (FiniteKinkPorts.Base n) := outsideBase_pathConnected n
  let : PathConnectedSpace ↥(sphere (0 : Plane) normalRadius) := normalCircle_pathConnected
  infer_instance

/-- A connector between arbitrary marked points on the actual outside port rims. -/
def outsideMarkedPath {n : ℕ} (a b : BoundaryTrace n) : Path (attachOutside a) (attachOutside b) :=
  letI := outsideRim_pathConnected n
  PathConnectedSpace.somePath _ _

/-- For the two gluing objects, the connecting path can hold the common normal
phase fixed for all parameters. Both base coordinates are the original port marks. -/
def outsideSamePhasePath {n : ℕ} (a b : FiniteKinkPorts.Label n)
    (z w : sphere (0 : Plane) portRadius) (v : sphere (0 : Plane) normalRadius) :
    Path (attachOutside (⟨a,(z,v)⟩ : BoundaryTrace n))
      (attachOutside (⟨b,(w,v)⟩ : BoundaryTrace n)) := by
  letI := outsideBase_pathConnected n
  exact (PathConnectedSpace.somePath
    (attachOutside (⟨a,(z,v)⟩ : BoundaryTrace n)).1
    (attachOutside (⟨b,(w,v)⟩ : BoundaryTrace n)).1).prod (Path.refl v)

theorem outsideSamePhasePath_normal {n : ℕ} (a b : FiniteKinkPorts.Label n)
    (z w : sphere (0 : Plane) portRadius) (v : sphere (0 : Plane) normalRadius) (t : I) :
    (outsideSamePhasePath a b z w v t).2 = v :=
  rfl

/-- The original positive-face path used to compare the two phase objects. -/
def positiveOutsidePhaseConnector {n : ℕ} (s : Fin n → Bool) (k : Fin n)
    (z : sphere (0 : Plane) portRadius) (v : sphere (0 : Plane) normalRadius) :
    Path (outsideToPositive s (attachOutside ⟨(k,false),(z,v)⟩))
      (outsideToPositive s (attachOutside ⟨(k,true),(z,v)⟩)) :=
  (outsideSamePhasePath (k,false) (k,true) z z v).map (continuous_outsideToPositive s)

theorem positiveOutsidePhaseConnector_in_outside {n : ℕ} (s : Fin n → Bool) (k : Fin n)
    (z : sphere (0 : Plane) portRadius) (v : sphere (0 : Plane) normalRadius) :
    range (positiveOutsidePhaseConnector s k z v) ⊆ range (outsideToPositive s) := by
  rintro _ ⟨t,rfl⟩
  exact mem_range_self (outsideSamePhasePath (k,false) (k,true) z z v t)

end Poincare4D.B7PositiveRoot
