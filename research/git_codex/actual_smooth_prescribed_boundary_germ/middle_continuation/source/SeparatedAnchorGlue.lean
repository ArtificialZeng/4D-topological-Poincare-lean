import ActualMiddleScalarStrips

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualSmoothPrescribedBoundaryGerm
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ActualImmersionSelfPairs ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualWholeBoundaryInteger ActualNativeTwistRoom ActualNativeTwistFitting
open ActualFramingCoordinateNaturality
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}


variable {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}


open ActualPrescribedFramingConsumerSpec

open ActualZeroFramingNextSpec ActualSmoothPrescribedBoundaryGerm
open ActualSmoothNormalTrivialization

open ActualMiddleGermNextSpec

/-- Select on disjoint open rooms. Values outside all rooms are irrelevant. -/
def selectScalar (R : Fin 4 → Set ℂ) (f : Fin 4 → ℂ → ℂ) (z : ℂ) : ℂ :=
  if h : ∃ i, z ∈ R i then f h.choose z else 0

theorem selectScalar_of_mem (R : Fin 4 → Set ℂ) (f : Fin 4 → ℂ → ℂ)
    (hd : Pairwise (fun i j => Disjoint (R i) (R j))) (i : Fin 4) (z : ℂ) (hz : z∈R i) :
    selectScalar R f z=f i z := by
  have he : ∃ j, z∈R j := ⟨i,hz⟩
  have hi : he.choose=i := by
    by_contra hn
    exact Set.disjoint_left.mp (hd hn) he.choose_spec hz
  simp only [selectScalar,dite_eq_left he,hi]

theorem finite_open_scalar_glue (R : Fin 4 → Set ℂ) (f : Fin 4 → ℂ → ℂ)
    (ho : ∀ i, IsOpen (R i)) (hd : Pairwise (fun i j => Disjoint (R i) (R j)))
    (hf : ∀ i, ContMDiffOn IPlane IPlane ∞ (f i) (R i)) :
    ContMDiffOn IPlane IPlane ∞ (selectScalar R f) (⋃ i, R i) ∧
      ∀ i z, z∈R i → selectScalar R f z=f i z := by
  refine ⟨?_,selectScalar_of_mem R f hd⟩
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  have he : selectScalar R f =ᶠ[𝓝 z] f i := by
    filter_upwards [(ho i).mem_nhds hi] with y hy
    exact selectScalar_of_mem R f hd i y hy
  exact (((hf i).contMDiffAt ((ho i).mem_nhds hi)).congr_of_eventuallyEq he).contMDiffWithinAt

/-- Explicit separated windows around the two corners and two middle graphs. -/
def anchorWindows (ρ : ℝ) : Fin 4 → Set ℂ :=
  ![{z | (planeCoordinates z).1 < ρ/4},
    {z | 1-ρ/4 < (planeCoordinates z).1},
    {z | ρ/2 < (planeCoordinates z).1 ∧ (planeCoordinates z).1 < 1-ρ/2 ∧
      (planeCoordinates z).2 < (planeCoordinates z).1*(1-(planeCoordinates z).1)/3},
    {z | ρ/2 < (planeCoordinates z).1 ∧ (planeCoordinates z).1 < 1-ρ/2 ∧
      2*(planeCoordinates z).1*(1-(planeCoordinates z).1)/3 < (planeCoordinates z).2}]

theorem anchorWindows_open (ρ : ℝ) (i : Fin 4) : IsOpen (anchorWindows ρ i) := by
  have hx : Continuous (fun z : ℂ => (planeCoordinates z).1) := planeCoordinates.continuous.fst
  have hy : Continuous (fun z : ℂ => (planeCoordinates z).2) := planeCoordinates.continuous.snd
  fin_cases i
  · exact isOpen_lt hx continuous_const
  · exact isOpen_lt continuous_const hx
  · exact (isOpen_lt continuous_const hx).inter ((isOpen_lt hx continuous_const).inter
      (isOpen_lt hy ((hx.mul (continuous_const.sub hx)).div_const 3)))
  · exact (isOpen_lt continuous_const hx).inter ((isOpen_lt hx continuous_const).inter
      (isOpen_lt (((continuous_const.mul hx).mul (continuous_const.sub hx)).div_const 3) hy))

theorem anchorWindows_disjoint {ρ : ℝ} (hρ : 0<ρ) (hρq : ρ≤1/4) :
    Pairwise (fun i j => Disjoint (anchorWindows ρ i) (anchorWindows ρ j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro z hi hj
  fin_cases i <;> fin_cases j <;> simp_all [anchorWindows] <;> nlinarith

end Poincare4D.ActualSmoothPrescribedBoundaryGerm
