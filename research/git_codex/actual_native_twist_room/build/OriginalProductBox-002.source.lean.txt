import NativeNormalFrame
import NativeSphereRoom
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTwistRoom
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ManifoldRelativeImmersion WholeWhitneyCollar ActualMatchedWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualLowerWhitneyRepresentative OpenEqOnWhitneyCollar
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

theorem quarterTurn_smooth : ContDiff ℝ ∞ normalQuarterTurn := by
  unfold normalQuarterTurn
  apply PiLp.contDiff_toLp.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp <;> fun_prop

def normalPoint {r : ℝ} (a : NormalBall r) (n : ℝ → E2) (q : Four) : E2 :=
  a.val+q 2 • n (q 0)+q 3 • normalQuarterTurn (n (q 0))

theorem positive_four_box {U : Set Four} (hU : IsOpen U) (hp : center∈U) :
    ∃ d : ℝ, 0<d ∧ box d ⊆ U := by
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
  refine ⟨d,hd,?_⟩
  intro q hq
  apply hball
  apply (dist_pi_lt_iff hd).mpr
  intro i
  fin_cases i
  · simpa [center,Real.dist_eq] using hq.1
  · simpa [center,Real.dist_eq] using hq.2.1
  · simpa [center,Real.dist_eq] using hq.2.2.1
  · simpa [center,Real.dist_eq] using hq.2.2.2

theorem normalPoint_eq {r : ℝ} (a : NormalBall r) (n : ℝ → E2) (hn : ∀ t,n t≠0) (q : Four) :
    normalPoint a n q=a.val ↔ q 2=0 ∧ q 3=0 := by
  have he : normalPoint a n q=a.val+normalColumns (n (q 0)) (q 2,q 3) := by
    simp [normalPoint,normalColumns_apply,add_assoc]
  rw [he,add_eq_left]
  constructor
  · intro hz
    have hh := normalColumns_injective (hn (q 0)) (hz.trans (map_zero _).symm)
    exact ⟨congrArg Prod.fst hh,congrArg Prod.snd hh⟩
  · rintro ⟨h2,h3⟩
    simp [h2,h3,normalColumns_apply]

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}

theorem original_normal_product_box (A : TubeArcData O T Q S a b)
    (γL γR : ℝ → CellBoundary 3) (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    ∃ (R : SphereRoom γL) (d : ℝ), 0<d ∧
      ∀ q∈box d, (q 0,q 1)∈R.chart.source ∧
        normalPoint a E.edges.F.P.normal q∈Metric.ball (0:E2) r := by
  obtain ⟨R⟩ := original_sphere_room A γL γR E
  let U : Set Four := {q | (q 0,q 1)∈R.chart.source ∧ normalPoint a E.edges.F.P.normal q∈Metric.ball (0:E2) r}
  have hn : ContDiff ℝ ∞ (normalPoint a E.edges.F.P.normal) := by
    have hs := E.edges.F.P.normal_smooth
    have hj := quarterTurn_smooth
    unfold normalPoint
    fun_prop
  have hU : IsOpen U :=
    (R.chart.open_source.preimage (by fun_prop)).inter (Metric.isOpen_ball.preimage hn.continuous)
  have hp : center∈U := by
    constructor
    · simpa [center] using R.source_box (1/2) 0 (by simpa using R.positive) (by simpa using R.positive)
    · simpa [center,normalPoint] using a.property
  obtain ⟨d,hd,hbox⟩ := positive_four_box hU hp
  exact ⟨R,d,hd,hbox⟩

/-- Exact ORIGINAL entire-sheet incidence for the literal product formula. -/
theorem original_sheet_formula (A : TubeArcData O T Q S a b)
    (γL γR : ℝ → CellBoundary 3) (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (q : Four) (y : CellBoundary 3) (z : NormalBall r)
    (hz : z.val=normalPoint a E.edges.F.P.normal q) :
    ((T (z,y)).val∈range (normalSlice O T a) ↔ q 2=0 ∧ q 3=0) := by
  rw [←normalPoint_eq a E.edges.F.P.normal E.edges.F.P.normal_ne_zero q,←hz]
  constructor
  · rintro ⟨u,hu⟩
    have he : T (a,u)=T (z,y) := Subtype.ext hu
    exact congrArg (fun p : NormalSphereProduct r=>p.1.val) (T.injective he).symm
  · intro he
    have ha : z=a := Subtype.ext he
    exact ⟨y,by rw [ha];rfl⟩
end Poincare4D.ActualNativeTwistRoom
