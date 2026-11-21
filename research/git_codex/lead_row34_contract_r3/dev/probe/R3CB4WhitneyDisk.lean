import R3CB4Moves
import R3CB4WhitneyLoop
import DifferentialGeometry.Topology.Homotopy.FreeLoopNullhomotopy
import PoincareLib.Topology.Homotopy.Sphere.SphereDiskExtension

noncomputable section
set_option autoImplicit false
open Set Metric Topology ContinuousMap
open DifferentialGeometry.Topology (loopCircle pathToCircle pathToCircle_coe
  pathToCircle_nullhomotopic_iff)
namespace Poincare4D.Row34R3
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Thm51Rows34
open Thm51Rows34.R2 (intersectionLabel intersectionSign Plane)

private def diskBoundaryAngle : sphere (0 : Plane) 1 ≃ₜ loopCircle :=
  (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm

/-- A based null homotopy gives a closed disk with its entire parametrized
boundary prescribed, including the two matching endpoint parameters. -/
theorem disk_filling_of_based_null {X : Type*} [TopologicalSpace X] {x : X}
    (p : Path x x) (hn : p.Homotopic (Path.refl x)) :
    ∃ F : C(closedBall (0 : Plane) 1,X), ∀ t : unitInterval,
      F ⟨(diskBoundaryAngle.symm (t.val : loopCircle)).val,
        sphere_subset_closedBall (diskBoundaryAngle.symm (t.val : loopCircle)).property⟩ = p t := by
  let q := (pathToCircle p).comp
    (diskBoundaryAngle : C(↑(sphere (0 : Plane) 1),loopCircle))
  have hq : q.Nullhomotopic := ((pathToCircle_nullhomotopic_iff p).mpr hn).comp_left _
  obtain ⟨F,hF⟩ := Poincare.Topology.exists_disk_extension_of_nullhomotopic q hq
  refine ⟨F,fun t => ?_⟩
  rw [hF]
  change pathToCircle p (diskBoundaryAngle (diskBoundaryAngle.symm _)) = p t
  rw [diskBoundaryAngle.apply_symm_apply,pathToCircle_coe]

/-- A marked pair keeps the two incidences indexed in the original finite
enumeration. Both signs and the basepoint labels belong to that enumeration. -/
structure B4CancellingPair {Q : LevelTree} {E : Row3Geometry Q} (S : B4Configuration E) where
  dualPort : PortIndex Q 1
  corePort : PortIndex Q 1
  positive : Fin (S.intersections dualPort corePort).count
  negative : Fin (S.intersections dualPort corePort).count
  distinct : positive ≠ negative
  label_eq :
    intersectionLabel (S.dual_based dualPort) (S.core_based corePort)
        ((S.intersections dualPort corePort).first positive)
        ((S.intersections dualPort corePort).second positive)
        ((S.intersections dualPort corePort).transverse positive).incidence =
    intersectionLabel (S.dual_based dualPort) (S.core_based corePort)
        ((S.intersections dualPort corePort).first negative)
        ((S.intersections dualPort corePort).second negative)
        ((S.intersections dualPort corePort).transverse negative).incidence
  positive_sign : intersectionSign (S.dual_immersion dualPort) (S.immersion corePort)
    ((S.intersections dualPort corePort).first positive)
    ((S.intersections dualPort corePort).second positive) = 1
  negative_sign : intersectionSign (S.dual_immersion dualPort) (S.immersion corePort)
    ((S.intersections dualPort corePort).first negative)
    ((S.intersections dualPort corePort).second negative) = -1

namespace B4CancellingPair
variable {Q : LevelTree} {E : Row3Geometry Q} {S : B4Configuration E}

theorem nonempty_of_excess (h : S.HasExcessPair) : Nonempty (B4CancellingPair S) := by
  obtain ⟨a,b,i,j,hij,he,hi,hj⟩ := h
  exact ⟨⟨a,b,i,j,hij,he,hi,hj⟩⟩

variable (P : B4CancellingPair S)

abbrev intersections := S.intersections P.dualPort P.corePort

abbrev positiveIncidence := (P.intersections.transverse P.positive).incidence
abbrev negativeIncidence := (P.intersections.transverse P.negative).incidence

def loop : Path (S.dual P.dualPort (P.intersections.first P.positive))
    (S.dual P.dualPort (P.intersections.first P.positive)) :=
  basedWhitneyLoop (S.dual_based P.dualPort) (S.core_based P.corePort)
    (P.intersections.first P.positive) (P.intersections.first P.negative)
    (P.intersections.second P.positive) (P.intersections.second P.negative)
    P.positiveIncidence P.negativeIncidence

theorem loop_null : P.loop.Homotopic (Path.refl _) :=
  basedWhitneyLoop_null _ _ _ _ _ _ _ _ P.label_eq

theorem continuous_filling :
    ∃ F : C(closedBall (0 : Plane) 1,Complement Q), ∀ t : unitInterval,
      F ⟨(diskBoundaryAngle.symm (t.val : loopCircle)).val,
        sphere_subset_closedBall (diskBoundaryAngle.symm (t.val : loopCircle)).property⟩ =
        P.loop t :=
  disk_filling_of_based_null P.loop P.loop_null

end B4CancellingPair
end Poincare4D.Row34R3
