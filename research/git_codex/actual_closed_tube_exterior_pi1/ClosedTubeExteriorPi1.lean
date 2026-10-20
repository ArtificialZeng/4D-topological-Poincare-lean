import ClosedTubeComplementCoordinates
import ThreeAnnulusPi1
import OpenCoverPi1Replacement

/-! Fundamental-group control for the literal closed positive-radius tube
exterior. All actual normal coordinates, the given tube, and Circle are kept. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open Set Topology TopologicalSpace Function

namespace Poincare4D.ClosedTubeExteriorPi1
open CodimThreeCircleComplement ClosedTubeComplementCoordinates
open ComplementMeridians.FiniteNormalChartSurjectivity
open ComplementMeridians.FiniteNormalChartKernel
open DifferentialGeometry.Topology.VanKampen

variable {X : Type} [TopologicalSpace X] [T2Space X]
  {s r : ℝ} (hs0 : 0 ≤ s) (hsr : s < r)
  (O : Opens X) (T : (Ball3 r × Circle) ≃ₜ O)

/-- Equality of the actual inclusion square; the normal vector and Circle
coordinate are unchanged in the given T. -/
theorem intersection_square :
    (interToRight (closedTubeExterior hsr O T : Set X) (O : Set X)).comp
      (⟨annulusTubeHomeomorph hsr O T,
        (annulusTubeHomeomorph hsr O T).continuous⟩ :
        C(Annulus3 s r × Circle, ↑((closedTubeExterior hsr O T : Set X) ∩ O))) =
      (⟨T,T.continuous⟩ : C(Ball3 r × Circle,O)).comp
        (ThreeAnnulusPi1.tubeInclusion s r) := by
  ext w
  exact congrArg Subtype.val (annulusTube_inclusion hsr O T w)

include hs0 hsr T

/-- The overlap-to-tube inclusion is the genuine annular model inclusion,
so its pi1 map is bijective at every actual overlap basepoint. -/
theorem intersection_inclusion_bijective
    (y : ↑((closedTubeExterior hsr O T : Set X) ∩ O)) :
    Bijective (FundamentalGroup.map
      (interToRight (closedTubeExterior hsr O T : Set X) (O : Set X)) y) := by
  let H : (Annulus3 s r × Circle) ≃ₜ
      ↑((closedTubeExterior hsr O T : Set X) ∩ O) := annulusTubeHomeomorph hsr O T
  obtain ⟨z,rfl⟩ := H.surjective y
  let i := interToRight (closedTubeExterior hsr O T : Set X) (O : Set X)
  let hH : C(Annulus3 s r × Circle, ↑((closedTubeExterior hsr O T : Set X) ∩ O)) :=
    ⟨H,H.continuous⟩
  let hT : C(Ball3 r × Circle,O) := ⟨T,T.continuous⟩
  let j := ThreeAnnulusPi1.tubeInclusion s r
  have hmodel := ThreeAnnulusPi1.tubeInclusion_fundamentalGroup_map_bijective
    s r hs0 hsr z
  have hHb := homeomorph_map_bijective H z
  have hTb := homeomorph_map_bijective T (j z)
  have hsq : i.comp hH = hT.comp j := intersection_square hsr O T
  have hm : Bijective (FundamentalGroup.map (hT.comp j) z) := by
    rw [map_comp]
    exact hTb.comp hmodel
  have hl : Bijective (FundamentalGroup.map (i.comp hH) z) :=
    (congrArg (fun f : C(Annulus3 s r × Circle,O) =>
      Bijective (FundamentalGroup.map f z)) hsq).mpr hm
  have hb : Bijective ((FundamentalGroup.map i (hH z)).comp
      (FundamentalGroup.map hH z)) := by
    rwa [map_comp] at hl
  constructor
  · intro a b hab
    obtain ⟨a',rfl⟩ := hHb.surjective a
    obtain ⟨b',rfl⟩ := hHb.surjective b
    exact congrArg (FundamentalGroup.map hH z) (hb.injective hab)
  · intro b
    obtain ⟨a,ha⟩ := hb.surjective b
    exact ⟨FundamentalGroup.map hH z a,ha⟩

omit [T2Space X] in
/-- Actual tube connectedness comes from the unchanged ball × Circle model. -/
theorem tube_pathConnected : PathConnectedSpace O := by
  let : SimplyConnectedSpace (Ball3 r) :=
    PuncturedThreeBallPi1.simplyConnectedSpace_ball r (hs0.trans_lt hsr)
  exact T.surjective.pathConnectedSpace T.continuous

/-- The literal annular overlap is path connected and nonempty, supplied
by DS110's genuine annulus simple connectivity and the unchanged Circle. -/
theorem intersection_pathConnected :
    PathConnectedSpace (↑((closedTubeExterior hsr O T : Set X) ∩ O)) := by
  let : SimplyConnectedSpace (Annulus3 s r) :=
    ThreeAnnulusPi1.simplyConnectedSpace_A s r hs0 hsr
  exact (annulusTubeHomeomorph hsr O T).surjective.pathConnectedSpace
    (annulusTubeHomeomorph hsr O T).continuous

/-- Exterior path connectedness is a conclusion of the true open cover,
not a target hypothesis. -/
theorem closedTubeExterior_pathConnected [PathConnectedSpace X] :
    PathConnectedSpace (closedTubeExterior hsr O T) := by
  let : PathConnectedSpace (↑((closedTubeExterior hsr O T : Set X) ∩ O)) :=
    intersection_pathConnected hs0 hsr O T
  exact OpenCoverPi1Replacement.pathConnectedSpace_left_of_open_cover
    (closedTubeExterior hsr O T : Set X) (O : Set X)
    (closedTubeExterior hsr O T).isOpen O.isOpen
    (closedTubeExterior_union_tube hsr O T)
    (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)

/-- The actual exterior inclusion preserves pi1 at EVERY original exterior
basepoint. This removes the whole closed tube, including its radius-s face. -/
theorem closedTubeExterior_inclusion_bijective [PathConnectedSpace X]
    (x : closedTubeExterior hsr O T) :
    Bijective (FundamentalGroup.map
      (subsetToAmbient (closedTubeExterior hsr O T : Set X)) x) := by
  let : PathConnectedSpace O := tube_pathConnected hs0 hsr O T
  let : PathConnectedSpace (↑((closedTubeExterior hsr O T : Set X) ∩ O)) :=
    intersection_pathConnected hs0 hsr O T
  let y : ↑((closedTubeExterior hsr O T : Set X) ∩ O) := Classical.choice inferInstance
  exact OpenCoverPi1Replacement.openCover_left_bijective_of_pathConnected_ambient
    (closedTubeExterior hsr O T : Set X) (O : Set X)
    (closedTubeExterior hsr O T).isOpen O.isOpen
    (closedTubeExterior_union_tube hsr O T) y
    (intersection_inclusion_bijective hs0 hsr O T y) x

/-- Actual ambient simple connectivity gives simple connectivity of the
literal closed-tube exterior; no different-dimensional ambient is substituted. -/
theorem closedTubeExterior_simplyConnected [SimplyConnectedSpace X] :
    SimplyConnectedSpace (closedTubeExterior hsr O T) := by
  let : PathConnectedSpace O := tube_pathConnected hs0 hsr O T
  let : PathConnectedSpace (↑((closedTubeExterior hsr O T : Set X) ∩ O)) :=
    intersection_pathConnected hs0 hsr O T
  let y : ↑((closedTubeExterior hsr O T : Set X) ∩ O) := Classical.choice inferInstance
  exact OpenCoverPi1Replacement.simplyConnectedSpace_left_of_open_cover_right_bijective
    (closedTubeExterior hsr O T : Set X) (O : Set X)
    (closedTubeExterior hsr O T).isOpen O.isOpen
    (closedTubeExterior_union_tube hsr O T) y
    (intersection_inclusion_bijective hs0 hsr O T y)

end Poincare4D.ClosedTubeExteriorPi1
