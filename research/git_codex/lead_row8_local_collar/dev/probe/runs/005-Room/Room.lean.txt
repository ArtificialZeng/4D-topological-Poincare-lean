import StandardRootChart

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.LocalCollar
open PlacementContractR3 FiniteBranchingPlumbingTower GlobalSelfPlumbing
variable {Q : LevelTree} {X : Type} [TopologicalSpace X]
  {positive : Set X} {mark : RootTorus Q → X}

/-- Openness around the whole compact root gives a uniform closed shell.
The maximum of the complement's radial coordinate is strictly below the root. -/
theorem RoundedRootChart.exists_closed_shell
    (R : RoundedRootChart Q X positive mark) :
    ∃ b : ℝ, 0 < b ∧ b < FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks Q) ∧
      ∀ z : FullHandle Q, b ≤ ‖(z.1 : ℂ)‖ → z ∈ R.chart.source := by
  classical
  have hpos := FiniteKinkPorts.outerRadius_pos (CoreCassonTarget.rootKinks Q)
  by_cases hn : R.chart.sourceᶜ.Nonempty
  · obtain ⟨z, hz, hm⟩ := R.chart.open_source.isClosed_compl.isCompact.exists_isMaxOn hn
      (show ContinuousOn (fun z : FullHandle Q => ‖(z.1 : ℂ)‖) _ by fun_prop)
    have hlt : ‖(z.1 : ℂ)‖ < FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks Q) := by
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.1.property) ?_
      intro he
      let a : RootTorus Q := (⟨z.1.val, by simpa only [mem_sphere, dist_zero_right] using he⟩, z.2)
      have ha : standardMark _ a = z := rfl
      exact hz (ha ▸ R.root_source a)
    obtain ⟨b, hb, hbR⟩ := exists_between (max_lt hpos hlt)
    refine ⟨b, (le_max_left _ _).trans_lt hb, hbR, ?_⟩
    intro x hx
    by_contra hxs
    have hm' := hm hxs
    have hb' : ‖(z.1 : ℂ)‖ < b := (le_max_right _ _).trans_lt hb
    exact (not_lt_of_ge (hx.trans hm')) hb'
  · refine ⟨_, half_pos hpos, half_lt_self hpos, ?_⟩
    intro z _
    by_contra hz
    exact hn ⟨z, hz⟩

end Poincare4D.LocalCollar
