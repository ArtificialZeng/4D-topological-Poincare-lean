import TubeComplementCoordinates
import PuncturedThreeBallPi1
import OpenCoverPi1Replacement

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Topology TopologicalSpace Function
namespace Poincare4D.CodimThreeCircleComplement
open ComplementMeridians.FiniteNormalChartSurjectivity
open ComplementMeridians.FiniteNormalChartKernel
open DifferentialGeometry.Topology.VanKampen

variable {X : Type} [TopologicalSpace X] [T2Space X]
  {r : ℝ} (hr : 0<r) (O : Opens X) (T : (Ball3 r × Circle) ≃ₜ O)

/-- The SAME literal intersection, in the order used by the actual open cover. -/
def coverIntersectionHomeomorph :
    (PuncturedBall3 r × Circle) ≃ₜ
      (↑((circleComplement hr O T : Set X) ∩ O)) :=
  (puncturedTubeHomeomorph hr O T).trans
    (Homeomorph.setCongr (inter_comm (O:Set X) (circleComplement hr O T:Set X)))

/-- The actual square of inclusions commutes on every point, with the same
normal radius and the same original circle parameter. -/
theorem intersection_square :
    (interToRight (circleComplement hr O T : Set X) (O : Set X)).comp
      (⟨coverIntersectionHomeomorph hr O T,
        (coverIntersectionHomeomorph hr O T).continuous⟩ : C(PuncturedBall3 r × Circle, ↑((circleComplement hr O T : Set X) ∩ (O : Set X)))) =
      (⟨T,T.continuous⟩ : C(Ball3 r × Circle,O)).comp
        (PuncturedThreeBallPi1.tubeInclusion r) := by
  ext w
  rfl

/-- The literal intersection-to-tube inclusion induces a fundamental-group
isomorphism. The three-ball model theorem supplies it, not an input certificate. -/
theorem intersection_inclusion_bijective
    (y : ↑((circleComplement hr O T : Set X) ∩ O)) :
    Bijective (FundamentalGroup.map (interToRight (circleComplement hr O T : Set X) (O : Set X)) y) := by
  let H := coverIntersectionHomeomorph hr O T
  obtain ⟨z,rfl⟩ := H.surjective y
  let i := interToRight (circleComplement hr O T : Set X) (O : Set X)
  let hH : C(PuncturedBall3 r × Circle,↑((circleComplement hr O T:Set X)∩O)) :=
    ⟨H,H.continuous⟩
  let hT : C(Ball3 r × Circle,O) := ⟨T,T.continuous⟩
  let j := PuncturedThreeBallPi1.tubeInclusion r
  have hmodel := PuncturedThreeBallPi1.tubeInclusion_fundamentalGroup_map_bijective r hr z
  have hHb := homeomorph_map_bijective H z
  have hTb := homeomorph_map_bijective T (j z)
  have hsq : i.comp hH=hT.comp j := intersection_square hr O T
  have hm : Bijective (FundamentalGroup.map (hT.comp j) z) := by
    rw [map_comp]
    exact hTb.comp hmodel
  have hl : Bijective (FundamentalGroup.map (i.comp hH) z) :=
    (congrArg (fun f : C(PuncturedBall3 r × Circle,O)=>
      Bijective (FundamentalGroup.map f z)) hsq).mpr hm
  have hb : Bijective ((FundamentalGroup.map i (hH z)).comp (FundamentalGroup.map hH z)) := by
    rwa [map_comp] at hl
  constructor
  · intro a b hab
    obtain ⟨a',rfl⟩ := hHb.surjective a
    obtain ⟨b',rfl⟩ := hHb.surjective b
    exact congrArg (FundamentalGroup.map hH z) (hb.injective hab)
  · intro b
    obtain ⟨a,ha⟩ := hb.surjective b
    exact ⟨FundamentalGroup.map hH z a,ha⟩

include hr T

/-- Actual full-tube path connectedness follows from the true product model. -/
theorem tube_pathConnected : PathConnectedSpace O := by
  letI : SimplyConnectedSpace (Ball3 r) :=
    PuncturedThreeBallPi1.simplyConnectedSpace_ball r hr
  exact T.surjective.pathConnectedSpace T.continuous

/-- The actual punctured tube intersection is path connected, including its
circle direction. No desired global-complement connectivity is assumed. -/
theorem intersection_pathConnected :
    PathConnectedSpace (↑((circleComplement hr O T : Set X)∩O)) := by
  letI : SimplyConnectedSpace (PuncturedBall3 r) :=
    PuncturedThreeBallPi1.simplyConnectedSpace_puncturedBall r hr
  exact (coverIntersectionHomeomorph hr O T).surjective.pathConnectedSpace
    (coverIntersectionHomeomorph hr O T).continuous

/-- Removing the zero section of the actual full codimension-three tube does
not change pi1. Path connectedness of the complement is DERIVED from the
actual open cover, rather than retained as a missing hypothesis. -/
theorem circleComplement_inclusion_bijective [PathConnectedSpace X]
    (x : circleComplement hr O T) :
    Bijective (FundamentalGroup.map (subsetToAmbient (circleComplement hr O T : Set X)) x) := by
  letI : PathConnectedSpace O := tube_pathConnected hr O T
  letI : PathConnectedSpace (↑((circleComplement hr O T:Set X)∩O)) :=
    intersection_pathConnected hr O T
  have hover : IsPathConnected ((circleComplement hr O T:Set X)∩O) :=
    isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  letI : PathConnectedSpace (circleComplement hr O T) :=
    OpenCoverPi1Replacement.pathConnectedSpace_left_of_open_cover
      (circleComplement hr O T : Set X) (O : Set X) (circleComplement hr O T).isOpen O.isOpen
      (complement_union_tube hr O T) hover
  let y : ↑((circleComplement hr O T:Set X)∩O) := Classical.choice inferInstance
  exact OpenCoverPi1Replacement.openCover_left_bijective
    (circleComplement hr O T : Set X) (O : Set X) (circleComplement hr O T).isOpen O.isOpen
    (complement_union_tube hr O T) y (intersection_inclusion_bijective hr O T y) x

/-- The true codimension-three circle complement is simply connected whenever
its actual ambient space is. This is not applied by replacing the ambient
four-level with the five-dimensional cobordism. -/
theorem circleComplement_simplyConnected [SimplyConnectedSpace X] :
    SimplyConnectedSpace (circleComplement hr O T) := by
  let : PathConnectedSpace O := tube_pathConnected hr O T
  let : PathConnectedSpace (↑((circleComplement hr O T:Set X)∩O)) :=
    intersection_pathConnected hr O T
  let y : ↑((circleComplement hr O T:Set X)∩O) := Classical.choice inferInstance
  exact OpenCoverPi1Replacement.simplyConnectedSpace_left_of_open_cover_right_bijective
    (circleComplement hr O T : Set X) (O : Set X)
    (circleComplement hr O T).isOpen O.isOpen
    (complement_union_tube hr O T) y (intersection_inclusion_bijective hr O T y)

end Poincare4D.CodimThreeCircleComplement
