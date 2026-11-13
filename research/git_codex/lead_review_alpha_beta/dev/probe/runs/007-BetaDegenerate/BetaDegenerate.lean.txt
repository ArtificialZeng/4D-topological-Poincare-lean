import BetaChecks
set_option autoImplicit false
noncomputable section
open Set Function Topology Metric
open Poincare4D Poincare4D.ActualBetaDesign Poincare4D.PlacementContract
open Poincare4D.FiniteBranchingPlumbingTower
namespace IndependentBetaDegenerate
variable {T : LevelTree} {D : SBDefiningData T} (B : BetaPresentation D)

-- Two concrete points of every presentation's collar, sharing the base coordinate.
def collarAt (z : ball (0 : ℂ) GlobalSelfPlumbing.normalRadius) : ThreadingContract.OpenCollar T B.cut :=
  ⟨(⟨(FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks T) : ℂ), by
      have hp : 0 < FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks T) := lt_trans B.cut_pos B.cut_lt
      simp [Metric.mem_closedBall,dist_zero_right,abs_of_pos hp]⟩,z), by
    have hp : 0 < FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks T) := lt_trans B.cut_pos B.cut_lt
    simpa [abs_of_pos hp] using B.cut_lt⟩
def normalZero : ball (0 : ℂ) GlobalSelfPlumbing.normalRadius :=
  ⟨0, by norm_num [GlobalSelfPlumbing.normalRadius]⟩
def normalHalf : ball (0 : ℂ) GlobalSelfPlumbing.normalRadius :=
  ⟨(GlobalSelfPlumbing.normalRadius / 2 : ℝ), by norm_num [GlobalSelfPlumbing.normalRadius]⟩
theorem collar_points_distinct : collarAt B normalZero ≠ collarAt B normalHalf := by
  intro he
  have hn := congrArg (fun x : ThreadingContract.OpenCollar T B.cut => (x.val.2 : ℂ)) he
  norm_num [collarAt,normalZero,normalHalf,GlobalSelfPlumbing.normalRadius] at hn

-- Degenerate constant design collar refutes the identification obligation.
theorem constant_design_collar_fails {Y : Type} [TopologicalSpace Y]
    (f : C(PUnit.{1},Y)) :
    ¬ actualBetaDesignIdentificationTarget B f (ContinuousMap.const _ (PUnit.unit : PUnit.{1})) := by
  intro h
  have hi := IndependentBetaReview.designCollar_injective B f (ContinuousMap.const _ (PUnit.unit : PUnit.{1})) h
  exact collar_points_distinct B (hi rfl)

-- Relative recognition already requires collar injectivity, even without separation.
theorem recognition_collar_injective {Y : Type} [MetricSpace Y] (r : B.Space ≃ₜ Y)
    (h : actualBetaRecognitionTarget B r) : Injective (fun x => B.q (B.collar x)) := by
  obtain ⟨a,ha,hfix⟩ := h.2 (fun _ => 1) continuous_const (fun _ => zero_lt_one)
  intro x y he
  apply B.collar_embedding.injective
  apply a.injective
  rw [hfix _ (mem_range_self x),hfix _ (mem_range_self y)]
  exact congrArg r he

-- An arbitrary qα is only a parameter. A constant one cannot meet an embedded full collar.
theorem constant_alpha_fails {N X Y : Type} [TopologicalSpace N] [TopologicalSpace X] [MetricSpace Y]
    {Q : LevelTree} {F : ThreadingContract.FramedTower N Q}
    (P : ThreadingContract.OpenCassonPlacement F X) (model : X ≃ₜ D.Retained)
    (y : Y) (u v : ThreadingContract.OpenCollar Q F.cut) (hne : u ≠ v) :
    ¬ actualBetaToCommonQuotientTarget B P model (ContinuousMap.const _ y) := by
  rintro ⟨r,hq,hp,hab,hc⟩
  obtain ⟨a,ha,hfix⟩ := hab (fun _ => 1) continuous_const (fun _ => zero_lt_one)
  have he : P.collar u = P.collar v := by
    apply a.injective
    rw [hfix _ (mem_range_self u),hfix _ (mem_range_self v)]
    exact (hc u).symm.trans (hc v)
  exact hne (P.collar_embedding.injective he)
#print axioms constant_design_collar_fails
#print axioms constant_alpha_fails
end IndependentBetaDegenerate
