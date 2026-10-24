import CompactPairProtection

noncomputable section
set_option autoImplicit false
universe u
namespace Poincare4D.ActualFiniteChartRelativeAvoidance
attribute [local instance] blockTopology
open Set Metric
open GlobalSelfPlumbing (Ambient)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)
open ActualSupportedTranslation ActualSupportedCutoffIsotopy

/-- Strengthen the SAME actual clearing isotopy by a compact safety condition,
including its inverse at every time. The positive budget is produced internally. -/
theorem finiteChartRelativeAvoidanceTarget_holds : finiteChartRelativeAvoidanceTarget.{u} := by
  intro n sign i ι κ _ _ a I b J c r R ε P hP hneq hr hR hε hball hI hJ ha hb hAs hBs hloc
  obtain ⟨δ,hδ,hprotect⟩ := chart_protection_margin (chartMap sign i)
    (FiniteOrientationTransitions.isOpenEmbedding_chartMap sign i).continuous
    (isCompact_closedBall c R) hball P hP hneq
  obtain ⟨ρ,v,h,hmem,hmem',H,hρ,hv,hiso,hmark,hmark',hcont,hcont',hzero,
    htail,hcomp,hfix,hclosure,hbd,himage,havoid⟩ :=
    ActualFiniteChartAvoidingIsotopy.finiteChartAvoidanceTarget_holds n sign i
      ι κ a I b J c r R (min ε δ) hr hR (lt_min hε hδ) hball hI hJ ha hb hAs hBs hloc
  have hvδ : ‖v‖ < δ := lt_of_lt_of_le hv (min_le_right _ _)
  have hlocalfix (t : ℝ) (x : Ambient) (hx : x ∉ closedBall c R) :
      h t x = x ∧ (h t).symm x = x := by
    apply hiso.2.2.2.2.2 t x
    intro hs
    exact hx (ball_subset_closedBall (hρ.2.2.2.2 hs))
  have hsize (t : ℝ) : ‖Real.smoothTransition t • v‖ ≤ ‖v‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)
  have hsmall (t : ℝ) (x : Ambient) : dist (h t x) x < δ :=
    ((hiso.1 t).2.2.2.2.2.1 x |>.trans (hsize t)).trans_lt hvδ
  have hsmall' (t : ℝ) (x : Ambient) : dist ((h t).symm x) x < δ :=
    ((hiso.1 t).2.2.2.2.2.2 x |>.trans (hsize t)).trans_lt hvδ
  refine ⟨ρ,v,h,hmem,hmem',H,hρ,lt_of_lt_of_le hv (min_le_left _ _),hiso,
    hmark,hmark',hcont,hcont',hzero,htail,hcomp,hfix,hclosure,hbd,himage,?_,havoid⟩
  intro t p hp
  constructor
  · exact hprotect (h t) (hmem t) (H t) (hmark t)
      (fun x hx => (hlocalfix t x hx).1) (fun x hx => (hfix t x hx).1) (hsmall t) p hp
  · exact hprotect (h t).symm (hmem' t) (H t).symm (hmark' t)
      (fun x hx => (hlocalfix t x hx).2) (fun x hx => (hfix t x hx).2) (hsmall' t) p hp

theorem exact_consumer : finiteChartRelativeAvoidanceTarget.{u} :=
  exactRaw finiteChartRelativeAvoidanceTarget_holds

end Poincare4D.ActualFiniteChartRelativeAvoidance
