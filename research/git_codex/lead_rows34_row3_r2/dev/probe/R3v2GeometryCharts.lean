import R3v2GeometryTopology
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree rootVertex)
open PlacementContractR3

/-- A single open coordinate chart induces an oriented atlas on its source. -/
def r2_singleChart {X : Type*} [TopologicalSpace X]
    (e : OpenPartialHomeomorph X FourSpace) : OrientedCharts FourSpace X where
  regular := e.source
  open_regular := e.open_source
  chart _ := e
  source_subset _ := Subset.rfl
  mem_source _ hx := hx
  smooth_transition _ _ := by
    apply contDiffOn_id.congr
    intro z hz
    exact e.right_inv hz.1
  positive_transition _ _ z hz _ := by
    have he : (e ∘ e.symm) =ᶠ[𝓝 (e z)] id := e.eventually_right_inverse' hz
    have hd := he.fderiv_eq (𝕜 := ℝ)
    rw [hd, fderiv_id]
    norm_num

/-- Ordinary interior coordinates on a closed complex disk. -/
def r2_diskChart (r : ℝ) (hr : 0 < r) :
    OpenPartialHomeomorph (closedBall (0 : ℂ) r) ℂ := by
  let s : TopologicalSpace.Opens ℂ := ⟨ball 0 r,isOpen_ball⟩
  have hs : Nonempty s := ⟨⟨0,mem_ball_self hr⟩⟩
  let e : OpenPartialHomeomorph s ℂ := s.openPartialHomeomorphSubtypeCoe hs
  have hi : IsOpenEmbedding (Set.inclusion (ball_subset_closedBall : ball (0 : ℂ) r ⊆ closedBall 0 r)) :=
    IsOpenEmbedding.inclusion _ (isOpen_ball.preimage continuous_subtype_val)
  exact e.lift_openEmbedding hi

theorem r2_diskChart_source (r : ℝ) (hr : 0 < r) (z : closedBall (0 : ℂ) r) :
    z ∈ (r2_diskChart r hr).source ↔ ‖(z : ℂ)‖ < r := by
  change (∃ a : ball (0 : ℂ) r, a ∈ (univ : Set (ball (0 : ℂ) r)) ∧
    Set.inclusion ball_subset_closedBall a = z) ↔ _
  constructor
  · rintro ⟨a,_,ha⟩
    have hv := congrArg Subtype.val ha
    exact hv ▸ mem_ball_zero_iff.mp a.property
  · intro hz
    exact ⟨⟨z.val,mem_ball_zero_iff.mpr hz⟩,mem_univ _,Subtype.ext rfl⟩

/-- Product coordinates in the containing root handle. -/
def r2_rootChart (T : LevelTree) : OpenPartialHomeomorph (Handle T) FourSpace :=
  (r2_diskChart (FiniteKinkPorts.outerRadius (T.kinkCount 0 (rootVertex T)))
    (FiniteKinkPorts.outerRadius_pos _)).prod
    (r2_diskChart GlobalSelfPlumbing.normalRadius (by norm_num [GlobalSelfPlumbing.normalRadius]))

def r2_rootCharts (T : LevelTree) : OrientedCharts FourSpace (Handle T) :=
  r2_singleChart (r2_rootChart T)

theorem r2_rootCharts_regular (T : LevelTree) (x : Handle T) :
    x ∈ (r2_rootCharts T).regular ↔
      ‖(x.1 : ℂ)‖ < FiniteKinkPorts.outerRadius (T.kinkCount 0 (rootVertex T)) ∧
      ‖(x.2 : ℂ)‖ < GlobalSelfPlumbing.normalRadius := by
  change x ∈ (r2_rootChart T).source ↔ _
  exact and_congr (r2_diskChart_source _ _ _) (r2_diskChart_source _ _ _)

end Poincare4D.Thm51Rows34.R2
