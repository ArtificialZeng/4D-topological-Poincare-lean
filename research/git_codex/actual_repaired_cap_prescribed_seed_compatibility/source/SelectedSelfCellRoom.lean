import PrescribedSeedTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualRepairedCapPrescribedSeedCompatibility
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion CoreReembedding.WhitneyGeneralPosition
open ActualDoublePointNormalForm ActualDoublePointPlumbing
open ActualOriginalInteriorSelfPlumbing ActualOriginalFiniteSelfPlumbing
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
omit [T2Space X] [IsManifold JFour ∞ X]

/-- A true open physical room inside the SAME entire selected closed cell,
using the SAME actual partial chart. No new chart or uncontrolled radius. -/
theorem selected_self_cell_open_room (f : ℂ → X) (S : Set ℂ) (x y : ℂ) (q : X)
    (P : IsolatedSelfPlumbing f S x y q) :
    ∃ U : Set X,IsOpen U ∧ q∈U ∧ U⊆selfCell P ∧ U⊆P.localData.neighborhood := by
  let C := P.localData.plumbing.normalForm
  let r := P.localData.plumbing.radius
  let U : Set X := P.localData.neighborhood ∩
    (C.chart.source ∩ C.chart ⁻¹' (ball (0:ℂ) r ×ˢ ball (0:ℂ) r))
  have hU : IsOpen U := P.localData.neighborhood_open.inter
    (C.chart.toOpenPartialHomeomorph.isOpen_inter_preimage (isOpen_ball.prod isOpen_ball))
  have hq : q∈U := by
    refine ⟨P.localData.center_mem,C.center_mem,?_⟩
    change C.chart q∈ball (0:ℂ) r ×ˢ ball (0:ℂ) r
    rw [C.center_eq]
    exact ⟨mem_ball_self P.localData.plumbing.radius_pos,mem_ball_self P.localData.plumbing.radius_pos⟩
  refine ⟨U,hU,hq,?_,inter_subset_left⟩
  intro a ha
  change a∈(H0 C '' closedPolydisk r) ∪ (H1 C '' closedPolydisk r)
  exact Or.inl ⟨C.chart a,⟨ball_subset_closedBall ha.2.2.1,ball_subset_closedBall ha.2.2.2⟩,C.chart.left_inv ha.2.1⟩

/-- Only transport the actual normal-form indices along their real equalities.
The total physical partial chart and native source radius are unchanged. -/
def rebaseSelfNormalForm {f : ℂ → X} {x y x' y' : ℂ} {q : X}
    (N : DoublePointNormalForm f f x y q) (hx : x'=x) (hy : y'=y) (hq : f x'=q) :
    DoublePointNormalForm f f x' y' (f x') := by
  subst x'
  subst y'
  subst q
  exact N

theorem rebaseSelfNormalForm_chart {f : ℂ → X} {x y x' y' : ℂ} {q : X}
    (N : DoublePointNormalForm f f x y q) (hx : x'=x) (hy : y'=y) (hq : f x'=q) :
    (rebaseSelfNormalForm N hx hy hq).chart=N.chart := by
  subst x'
  subst y'
  subst q
  rfl

theorem rebaseSelfNormalForm_radius {f : ℂ → X} {x y x' y' : ℂ} {q : X}
    (N : DoublePointNormalForm f f x y q) (hx : x'=x) (hy : y'=y) (hq : f x'=q) :
    (rebaseSelfNormalForm N hx hy hq).radius=N.radius := by
  subst x'
  subst y'
  subst q
  rfl
end Poincare4D.ActualRepairedCapPrescribedSeedCompatibility
