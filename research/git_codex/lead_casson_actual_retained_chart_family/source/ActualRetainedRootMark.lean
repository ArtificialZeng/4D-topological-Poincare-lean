import ActualRetainedStableBoundary

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.CorrectedPresentation
open Set Topology Metric FiniteBranchingPlumbingTower PlacementContractR3
open CassonDesignRealization.ArbitraryTree
open GlobalSelfPlumbing (normalRadius)

theorem rootOuter_not_mem_closedLevel (T : LevelTree) (n : ℕ) (a : RootTorus T) :
    rootOuter T a ∉ ⋃ v, definingRegion T n v := by
  intro h
  have h₁ : rootOuter T a ∈ InfiniteCorrected.levelSet T 1 :=
    InfiniteCorrected.antitone_levelSet T (show 1 ≤ n+1 by omega) h
  obtain ⟨v,x,hx⟩ := mem_iUnion.mp h₁
  change nodeEmbedding T 0 (T.children 0 v).1
    (cap (T.sign 0 (T.children 0 v).1) (T.children 0 v).2 (T.kinkCount 1 v) x) =
      rootOuter T a at hx
  generalize hev : T.children 0 v = ev at hx
  rcases ev with ⟨p,k⟩
  have hp := rootVertex_unique T p
  subst p
  change cap (T.sign 0 (rootVertex T)) k (T.kinkCount 1 v) x = rootOuter T a at hx
  exact outer_not_mem_cap (T.sign 0 (rootVertex T)) k (T.kinkCount 1 v) a ⟨x,hx⟩

variable {T : LevelTree} (D : SBDefiningData T)

theorem rootOpen_rawRetained (hregion : D.region = definingRegion T)
    (a : OpenTorus (CoreCassonTarget.rootKinks T)) :
    rootOuter T (fullParameter _ a) ∈ rawRetained D := by
  have hn : ‖(a.2 : ℂ)‖ < normalRadius := mem_ball_zero_iff.mp a.2.property
  have hl : rootOuter T (fullParameter _ a) ∉ D.limitSet := by
    rw [definingData_limitSet_eq D hregion]
    exact root_not_limit T (fullParameter _ a)
  rintro (hr | hr)
  · exact hn.ne hr
  · exact hl hr

theorem root_openAttaching_mem (hregion : D.region = definingRegion T)
    (a : OpenTorus (CoreCassonTarget.rootKinks T)) : D.openAttaching a ∈ D.Retained :=
  (mem_retained_iff_raw D hregion _).mpr (rootOpen_rawRetained D hregion a)

/-- All original open attaching parameters lie in the exact stable chart
window at every depth, with the full finite-model marking unchanged. -/
theorem rootOpen_stableFinitePoint (hregion : D.region = definingRegion T)
    (n : ℕ) (a : OpenTorus (CoreCassonTarget.rootKinks T)) :
    D.stableFinitePoint n (rootOpen T n a) := by
  apply (actual_stableFinitePoint_iff D hregion n _).mpr
  change (D.finiteModel n (rootMark T n (fullParameter _ a))).val ∈ _
  rw [D.finite_root]
  have h : rootOuter T (fullParameter _ a) ∈ outsideLevel D n := by
    rw [outsideLevel, hregion]
    exact rootOuter_not_mem_closedLevel T n (fullParameter _ a)
  exact ⟨rootOpen_rawRetained D hregion a, h⟩

def originalOpenParameter (T : LevelTree) : OpenTorus (CoreCassonTarget.rootKinks T) :=
  let r := FiniteKinkPorts.outerRadius (CoreCassonTarget.rootKinks T)
  let hr := FiniteKinkPorts.outerRadius_pos (CoreCassonTarget.rootKinks T)
  (⟨(r : ℂ), mem_sphere_zero_iff_norm.mpr (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr])⟩,
    ⟨0, mem_ball_self (by norm_num [normalRadius])⟩)

end Poincare4D.CorrectedPresentation
