import GPLGlobalStatements

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.GPL.Global.Sanity
open Thm51Rows34.R2

def flatCharts (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : OrientedCharts V V where
  regular := univ
  open_regular := isOpen_univ
  chart := fun _ => OpenPartialHomeomorph.refl V
  source_subset := fun _ => subset_univ _
  mem_source := fun _ _ => mem_univ _
  smooth_transition := by
    intro x y
    change ContDiffOn ℝ ∞ (fun z : V => z) _
    exact contDiff_id.contDiffOn
  positive_transition := by
    intro x y z hx hy
    change 0 < LinearMap.det (fderiv ℝ (fun q : V => q) z).toLinearMap
    simp

abbrev ambient : IntersectionAmbient E where
  Space := E
  topology := inferInstance
  into := ContinuousMap.id E
  embedding := Topology.IsEmbedding.id
  charts := flatCharts E

abbrev geo : Geometry ambient where
  atlas := ⟨1, fun _ => 0, fun _x _ => ⟨0, mem_univ _⟩⟩
  metric := inferInstance
  compatible := rfl
  compact_balls := fun x r => isCompact_closedBall x r

def leftMap : C(ℂ, E) := ⟨fun z => (z, 0), continuous_id.prodMk continuous_const⟩
def rightMap : C(ℂ, E) := ⟨fun z => (0, z), continuous_const.prodMk continuous_id⟩

theorem left_deriv (z : ℂ) : fderiv ℝ leftMap z = ContinuousLinearMap.inl ℝ ℂ ℂ := by
  exact ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℂ) z)).fderiv

theorem right_deriv (z : ℂ) : fderiv ℝ rightMap z = ContinuousLinearMap.inr ℝ ℂ ℂ := by
  exact ((hasFDerivAt_const (0 : ℂ) z).prodMk (hasFDerivAt_id z)).fderiv

def leftImmersion : ImmersedSurface ambient leftMap where
  source := flatCharts ℂ
  image_regular := fun _ _ => mem_univ _
  smooth := by
    intro a ha
    change ContDiffAt ℝ ∞ (fun z : ℂ => (z, (0 : ℂ))) a
    exact (contDiff_id.prodMk contDiff_const).contDiffAt
  rank_two := by
    intro a ha
    change Function.Injective (fderiv ℝ leftMap a)
    rw [left_deriv]
    intro x y h
    exact congrArg Prod.fst h

def rightImmersion : ImmersedSurface ambient rightMap where
  source := flatCharts ℂ
  image_regular := fun _ _ => mem_univ _
  smooth := by
    intro a ha
    change ContDiffAt ℝ ∞ (fun z : ℂ => ((0 : ℂ), z)) a
    exact (contDiff_const.prodMk contDiff_id).contDiffAt
  rank_two := by
    intro a ha
    change Function.Injective (fderiv ℝ rightMap a)
    rw [right_deriv]
    intro x y h
    exact congrArg Prod.snd h

def leftWindow : Window geo leftImmersion where
  window := closedBall 0 1
  compact := isCompact_closedBall _ _
  regular := subset_univ _
  count := 1
  piece := fun _ => {
    center := 0
    compactSet := closedBall 0 2
    compact := isCompact_closedBall _ _
    in_source := subset_univ _
    slot := 0
    parameterOpen := univ
    open_parameter := isOpen_univ
    in_target := subset_univ _
    parameter_cover := subset_univ _
    image_in_chart := fun _ _ => mem_univ _
    extension := leftMap
    smooth_extension := contDiff_id.prodMk contDiff_const
    coordinates := fun _ _ => rfl }
  cover := by
    intro z hz
    apply mem_iUnion.mpr
    refine ⟨0, ?_⟩
    have hb : z ∈ ball (0 : ℂ) 2 := lt_of_le_of_lt (mem_closedBall.mp hz) (by norm_num)
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (isOpen_ball.mem_nhds hb) ball_subset_closedBall)

def rightWindow : Window geo rightImmersion where
  window := closedBall 0 1
  compact := isCompact_closedBall _ _
  regular := subset_univ _
  count := 1
  piece := fun _ => {
    center := 0
    compactSet := closedBall 0 2
    compact := isCompact_closedBall _ _
    in_source := subset_univ _
    slot := 0
    parameterOpen := univ
    open_parameter := isOpen_univ
    in_target := subset_univ _
    parameter_cover := subset_univ _
    image_in_chart := fun _ _ => mem_univ _
    extension := rightMap
    smooth_extension := contDiff_const.prodMk contDiff_id
    coordinates := fun _ _ => rfl }
  cover := by
    intro z hz
    apply mem_iUnion.mpr
    refine ⟨0, ?_⟩
    have hb : z ∈ ball (0 : ℂ) 2 := lt_of_le_of_lt (mem_closedBall.mp hz) (by norm_num)
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (isOpen_ball.mem_nhds hb) ball_subset_closedBall)

def normal : Row4Design.NormalCrossings rightImmersion where
  count := 0
  first := Fin.elim0
  second := Fin.elim0
  distinct := fun i => Fin.elim0 i
  transverse := fun i => Fin.elim0 i
  complete := by
    intro a b hn
    constructor
    · intro he
      exact (hn (congrArg Prod.snd he)).elim
    · rintro ⟨i, hi⟩; exact Fin.elim0 i
  simple := fun i => Fin.elim0 i

def problem : Problem geo leftImmersion rightImmersion where
  first := leftWindow
  second := rightWindow
  normal := ⟨normal⟩
  fixedSet := ∅
  closed_fixedSet := isClosed_empty
  region := univ
  open_region := isOpen_univ
  region_regular := subset_univ _
  region_in_range := fun x _ => ⟨x, rfl⟩
  movable := fun _ => Or.inr (mem_univ _)
  buffer := 1 / 2
  buffer_pos := by norm_num
  separated := by
    intro a b h
    change 1 / 2 ≤ dist (a, (0 : ℂ)) (0, b)
    simp only [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_zero, zero_sub, norm_neg]
    rcases h with ha | hb
    · have hh : 1 < ‖a‖ := by simpa [leftWindow, mem_closedBall, dist_eq_norm] using ha
      exact (by linarith : (1 / 2 : ℝ) ≤ ‖a‖).trans (le_max_left _ _)
    · have hh : 1 < ‖b‖ := by simpa [rightWindow, mem_closedBall, dist_eq_norm] using hb
      exact (by linarith : (1 / 2 : ℝ) ≤ ‖b‖).trans (le_max_right _ _)
  prepared := ⟨∅, isOpen_empty, subset_rfl, fun _ _ h => h.elim⟩

theorem transverse : TransverseAt leftImmersion rightImmersion 0 0 := by
  refine ⟨mem_univ _, mem_univ _, rfl, ?_⟩
  have he : intersectionDerivative leftImmersion rightImmersion 0 0 = ContinuousLinearMap.id ℝ E := by
    apply ContinuousLinearMap.ext
    intro p
    change fderiv ℝ leftMap 0 p.1 + fderiv ℝ rightMap 0 p.2 = p
    rw [left_deriv, right_deriv]
    change (p.1, (0 : ℂ)) + (0, p.2) = p
    ext <;> simp
  rw [he]
  simp

/-- Concrete single-pair enumeration only; no generic bridge assigned to DeepSeek is proved. -/
def ledger : FiniteIntersections leftImmersion rightImmersion where
  count := 1
  first := fun _ => 0
  second := fun _ => 0
  transverse := fun _ => transverse
  complete := by
    intro a b
    constructor
    · intro he
      have ha : a = 0 := congrArg Prod.fst he
      have hb : 0 = b := congrArg Prod.snd he
      subst a; subst b
      exact ⟨0, ⟨rfl, rfl⟩, fun _ _ => Subsingleton.elim _ _⟩
    · rintro ⟨i, ⟨ha, hb⟩, _⟩
      rw [← ha, ← hb]
      rfl

/-- A full one-chart instance of the frozen RESULT and its ordinary input. -/
def result : Result problem 1 where
  H := fun _ => Homeomorph.refl E
  lift := fun _ => Homeomorph.refl E
  marking := fun _ _ => rfl
  joint := continuous_snd
  joint_inverse := continuous_snd
  lift_joint := continuous_snd
  lift_joint_inverse := continuous_snd
  smooth := fun _ _ _ _ _ _ => contDiff_snd.contDiffAt
  smooth_inverse := fun _ _ _ _ _ _ => contDiff_snd.contDiffAt
  initial := fun _ _ => rfl
  lift_initial := fun _ _ => rfl
  terminal := fun _ _ => rfl
  lift_terminal := fun _ _ => rfl
  support := ∅
  compact_support := isCompact_empty
  support_region := empty_subset _
  disjoint_fixedSet := by simp [problem]
  fixed := fun _ _ _ => ⟨rfl, rfl⟩
  fixed_near := ⟨univ, isOpen_univ, subset_univ _, fun _ _ _ => ⟨rfl, rfl⟩⟩
  small := by
    intro t x
    change dist x x < min (1 : ℝ) ((1 / 2) / 2) ∧ dist x x < min (1 : ℝ) ((1 / 2) / 2)
    norm_num
  chart_small := fun _ _ => Or.inl rfl
  chart_small_inverse := fun _ _ => Or.inl rfl
  immersion := leftImmersion
  same_source := rfl
  intersections := ⟨ledger⟩

/-- Rejected relative variant: fixing the entire ambient cannot repair two
coincident tangent planes without a prepared-transversality hypothesis. -/
theorem identical_planes_not_transverse : ¬ SheetTransverse leftMap leftMap 0 0 := by
  intro ht
  have hi := derivative_injective_of_det_ne ht
  have he : ((fderiv ℝ leftMap 0).coprod (fderiv ℝ leftMap 0)) ((1 : ℂ), -1) =
      ((fderiv ℝ leftMap 0).coprod (fderiv ℝ leftMap 0)) 0 := by
    rw [left_deriv]
    change (((1 : ℂ), (0 : ℂ)) : E) + ((-1 : ℂ), (0 : ℂ)) = (0 : E) + (0 : E)
    ext <;> simp
  have hh := congrArg (fun p : E => p.1) (hi he)
  norm_num at hh

theorem fixing_all_cannot_repair (H : ℝ → E ≃ₜ E) (hfix : ∀ t x, H t x = x) :
    ¬ SheetTransverse (fun z => H 1 (leftMap z)) leftMap 0 0 := by
  have he : (fun z => H 1 (leftMap z)) = (leftMap : ℂ → E) := funext (fun z => hfix 1 _)
  rw [he]
  exact identical_planes_not_transverse

end Poincare4D.GPL.Global.Sanity
