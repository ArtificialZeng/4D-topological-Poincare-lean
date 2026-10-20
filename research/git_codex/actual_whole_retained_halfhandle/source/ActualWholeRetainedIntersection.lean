import ActualWholeNearFeet
import ActualWholeMiddleAvoidance

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualWholeRetainedHalfhandle
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents
  ActualWholeCalibratedHalfhandle ActualCompensatedRetainedFoot ActualClosedTailCompactRegion

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U} {m : ℕ}

/-- Exact whole actual retained intersection after reducing only the original
inward scale. Neither a retention law nor middle raw-height negativity is input. -/
theorem exists_bottom_retained_normal_scale
    {D : Set P} {p q : P} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
      {x | bottom (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}
    (F : BottomWholeCalibratedHalfhandle R C H)
    (hd0 : deriv (fun t => R.bottom_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.bottom_function (T.center t)) 1) :
    ∃ τ : unitInterval, 0 < (τ:ℝ) ∧ (τ:ℝ) < 1 ∧
      ∀ q : WholeHalfHandleDomain F.base.radius,
        F.map (wholeNormalScale τ q) ∈ retainedSet R m ↔
          (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1 := by
  have hh : ContDiff ℝ ∞ (fun t => R.bottom_function (T.center t)) :=
    (R.data.bottom_smooth.comp T.smooth).contDiff
  obtain ⟨S⟩ := exists_retained_halfhandle_scalar_control F.parameters hh hd0 hd1 C.width_pos
  obtain ⟨e,hepos,_heone,hmid⟩ := exists_bottom_middle_scale F S
  obtain ⟨A⟩ := exists_inward_scale_choice F.parameters.width S.normal_width
    F.parameters.width_pos S.normal_width_pos e hepos
  refine ⟨A.scale,A.scale_pos,A.scale_lt_one,?_⟩
  intro q
  constructor
  · intro hmem
    by_cases h0 : (q.1.1:ℝ)=0
    · exact Or.inl h0
    by_cases h1 : (q.1.1:ℝ)=1
    · exact Or.inr h1
    exfalso
    have ht0 : 0 < (q.1.1:ℝ) := lt_of_le_of_ne q.1.1.property.1 (Ne.symm h0)
    have ht1 : (q.1.1:ℝ) < 1 := lt_of_le_of_ne q.1.1.property.2 h1
    by_cases hinitial : (q.1.1:ℝ) ≤ S.end_width
    · have hzero : (0:ℝ) ∈ Icc (0:ℝ) S.end_width := ⟨le_rfl,S.end_width_pos.le⟩
      have hstrict := S.initial_antitone hzero ⟨q.1.1.property.1,hinitial⟩ ht0
      have hlevel : R.bottom_function (T.center 0) = R.inputs.level m :=
        original_axis_foot_level C (Or.inl rfl)
      have hstrict' : R.bottom_function (T.center (q.1.1:ℝ)) < R.inputs.level m := by
        simpa only [hlevel] using hstrict
      have hraw : R.inputs.level m ≤ R.function (F.map (wholeNormalScale A.scale q)) := hmem.1
      rw [bottom_initial_height F S A q ⟨q.1.1.property.1,hinitial⟩] at hraw
      exact not_lt_of_ge hraw hstrict'
    by_cases hterminal : 1-S.end_width ≤ (q.1.1:ℝ)
    · have hone : (1:ℝ) ∈ Icc (1-S.end_width) 1 := ⟨by linarith [S.end_width_pos],le_rfl⟩
      have hstrict := S.terminal_monotone ⟨hterminal,q.1.1.property.2⟩ hone ht1
      have hlevel : R.bottom_function (T.center 1) = R.inputs.level m :=
        original_axis_foot_level C (Or.inr rfl)
      have hstrict' : R.bottom_function (T.center (q.1.1:ℝ)) < R.inputs.level m := by
        simpa only [hlevel] using hstrict
      have hraw : R.inputs.level m ≤ R.function (F.map (wholeNormalScale A.scale q)) := hmem.1
      rw [bottom_terminal_height F S A q ⟨hterminal,q.1.1.property.2⟩] at hraw
      exact not_lt_of_ge hraw hstrict'
    exact hmid A q ⟨(lt_of_not_ge hinitial).le,(lt_of_not_ge hterminal).le⟩ hmem
  · intro hfeet
    exact bottom_attached_foot_mem_retained F q.1.1 hfeet q.1.2
      (scaledTime A.scale q.2)

/-- Exact whole actual retained intersection after reducing only the original
inward scale. Neither a retention law nor middle raw-height negativity is input. -/
theorem exists_top_retained_normal_scale
    {D : Set U} {p q : U} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.top_function (R.inputs.level m)
      {x | top (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (top (U:Set P))}
    (F : TopWholeCalibratedHalfhandle R C H)
    (hd0 : deriv (fun t => R.top_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.top_function (T.center t)) 1) :
    ∃ τ : unitInterval, 0 < (τ:ℝ) ∧ (τ:ℝ) < 1 ∧
      ∀ q : WholeHalfHandleDomain F.base.radius,
        F.map (wholeNormalScale τ q) ∈ retainedSet R m ↔
          (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1 := by
  have hh : ContDiff ℝ ∞ (fun t => R.top_function (T.center t)) :=
    (R.data.top_smooth.comp T.smooth).contDiff
  obtain ⟨S⟩ := exists_retained_halfhandle_scalar_control F.parameters hh hd0 hd1 C.width_pos
  obtain ⟨e,hepos,_heone,hmid⟩ := exists_top_middle_scale F S
  obtain ⟨A⟩ := exists_inward_scale_choice F.parameters.width S.normal_width
    F.parameters.width_pos S.normal_width_pos e hepos
  refine ⟨A.scale,A.scale_pos,A.scale_lt_one,?_⟩
  intro q
  constructor
  · intro hmem
    by_cases h0 : (q.1.1:ℝ)=0
    · exact Or.inl h0
    by_cases h1 : (q.1.1:ℝ)=1
    · exact Or.inr h1
    exfalso
    have ht0 : 0 < (q.1.1:ℝ) := lt_of_le_of_ne q.1.1.property.1 (Ne.symm h0)
    have ht1 : (q.1.1:ℝ) < 1 := lt_of_le_of_ne q.1.1.property.2 h1
    by_cases hinitial : (q.1.1:ℝ) ≤ S.end_width
    · have hzero : (0:ℝ) ∈ Icc (0:ℝ) S.end_width := ⟨le_rfl,S.end_width_pos.le⟩
      have hstrict := S.initial_antitone hzero ⟨q.1.1.property.1,hinitial⟩ ht0
      have hlevel : R.top_function (T.center 0) = R.inputs.level m :=
        original_axis_foot_level C (Or.inl rfl)
      have hstrict' : R.top_function (T.center (q.1.1:ℝ)) < R.inputs.level m := by
        simpa only [hlevel] using hstrict
      have hraw : R.inputs.level m ≤ R.function (F.map (wholeNormalScale A.scale q)) := hmem.1
      rw [top_initial_height F S A q ⟨q.1.1.property.1,hinitial⟩] at hraw
      exact not_lt_of_ge hraw hstrict'
    by_cases hterminal : 1-S.end_width ≤ (q.1.1:ℝ)
    · have hone : (1:ℝ) ∈ Icc (1-S.end_width) 1 := ⟨by linarith [S.end_width_pos],le_rfl⟩
      have hstrict := S.terminal_monotone ⟨hterminal,q.1.1.property.2⟩ hone ht1
      have hlevel : R.top_function (T.center 1) = R.inputs.level m :=
        original_axis_foot_level C (Or.inr rfl)
      have hstrict' : R.top_function (T.center (q.1.1:ℝ)) < R.inputs.level m := by
        simpa only [hlevel] using hstrict
      have hraw : R.inputs.level m ≤ R.function (F.map (wholeNormalScale A.scale q)) := hmem.1
      rw [top_terminal_height F S A q ⟨hterminal,q.1.1.property.2⟩] at hraw
      exact not_lt_of_ge hraw hstrict'
    exact hmid A q ⟨(lt_of_not_ge hinitial).le,(lt_of_not_ge hterminal).le⟩ hmem
  · intro hfeet
    exact top_attached_foot_mem_retained F q.1.1 hfeet q.1.2
      (scaledTime A.scale q.2)

end Poincare4D.ActualWholeRetainedHalfhandle
