import CompactAvoidanceRaw

noncomputable section
set_option autoImplicit false
universe u v
namespace Poincare4D.ActualCompactSupportedAvoidance
open Set Metric
open ActualSupportedTranslation
open scoped ContDiff NNReal

/-- Localization of the original intersections, compactness and closedness
supply the quantitative shell input. Empty sets are included. -/
theorem compactShellTarget_holds : compactShellTarget.{u} := by
  intro V _ A B U hA hB hU hloc
  have hdis : Disjoint (A \ U) B := by
    apply Set.disjoint_left.mpr
    intro x hx hb
    exact hx.2 (hloc ⟨hx.1,hb⟩)
  obtain ⟨r,hr,hbound⟩ := Metric.exists_pos_forall_lt_edist (hA.diff hU) hB hdis
  refine ⟨(r : ℝ),by exact_mod_cast hr,?_⟩
  intro x hx hxu y hy
  have he := hbound x ⟨hx,hxu⟩ y hy
  rw [edist_nndist] at he
  have hh : r < nndist x y := by exact_mod_cast he
  exact le_of_lt (show (r : ℝ) < dist x y from by exact_mod_cast hh)

/-- An actual cutoff for every finite-dimensional real norm, including the
product norm on the original coordinates ℂ × ℂ. -/
theorem exists_normed_ball_cutoff {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (c : V) (r R : ℝ) (hr : 0 < r) (hR : r < R) :
    ∃ ρ : V → ℝ, Cutoff ρ (closedBall c r) (ball c R) := by
  let b : ContDiffBump c := ⟨r,(r+R)/2,hr,by linarith⟩
  refine ⟨b,b.contDiff,b.hasCompactSupport,fun _ => ⟨b.nonneg,b.le_one⟩,?_,?_⟩
  · intro x hx
    exact b.one_of_mem_closedBall hx
  · rw [b.tsupport_eq]
    exact closedBall_subset_ball (by dsimp [b]; linarith)

/-- All quantitative separation and cutoff data are produced internally from
the stated finite compact geometry. -/
theorem compactAvoidanceTarget_holds : compactAvoidanceTarget.{u,v} := by
  intro V _ _ _ _ hV ι κ _ _ a I b J c r R ε hr hR hε hI hJ ha hb hloc
  have hA : IsCompact (⋃ i, a i '' I i) :=
    isCompact_iUnion fun i => (hI i).image_of_continuousOn (ha i).continuousOn
  have hB : IsCompact (⋃ j, b j '' J j) :=
    isCompact_iUnion fun j => (hJ j).image_of_continuousOn (hb j).continuousOn
  obtain ⟨δ,hδ,hsep⟩ := compactShellTarget_holds V _ _ _ hA hB.isClosed isOpen_ball hloc
  obtain ⟨ρ,hρ⟩ := exists_normed_ball_cutoff c r R hr hR
  obtain ⟨v,h,hv,hm,havoid⟩ := supportedAvoidanceTarget_holds V hV ι κ a I b J
    ρ (closedBall c r) (ball c R) δ ε ha hb hρ hδ hε (by
      intro i s hs hn j t ht
      exact hsep (a i s) (mem_iUnion.mpr ⟨i,mem_image_of_mem _ hs⟩)
        (fun hh => hn (ball_subset_closedBall hh)) (b j t)
        (mem_iUnion.mpr ⟨j,mem_image_of_mem _ ht⟩))
  exact ⟨ρ,v,h,hρ,hv,hm,havoid⟩

theorem exact_consumer : compactShellTarget.{u} ∧ compactAvoidanceTarget.{u,v} :=
  exactRaw compactShellTarget_holds compactAvoidanceTarget_holds

end Poincare4D.ActualCompactSupportedAvoidance
