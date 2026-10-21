import SmoothLocalPointPush

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff
namespace Poincare4D.SmoothDisjointSphereArcs
open CleanSphereArcs

/-- The smooth point-pushing orbit is open and relatively closed in an open
preconnected set, using actual local compact-support smooth flow pushes. -/
theorem smooth_point_push_in_open {U : Set Plane}
    (hU : IsOpen U) (hc : IsPreconnected U) {p q : Plane} (hp : p∈U) (hq : q∈U) :
    ∃ h : PlaneDiffeomorph, EqOn h id Uᶜ ∧ h p=q := by
  classical
  let A : Set Plane := {x | x∈U ∧ ∃ h : PlaneDiffeomorph, EqOn h id Uᶜ ∧ h p=x}
  have hfixsymm {h : PlaneDiffeomorph} (hh : EqOn h id Uᶜ) : EqOn h.symm id Uᶜ := by
    intro x hx
    exact (congrArg h.symm (hh hx)).symm.trans (h.symm_apply_apply x)
  have hlocal (x : Plane) (hx : x∈U) :
      ∃ V : Set Plane, IsOpen V ∧ x∈V ∧ V⊆U ∧
        ∀ y∈V, ∃ h : PlaneDiffeomorph, EqOn h id Uᶜ ∧ h x=y := by
    obtain ⟨δ,hδ,hmove⟩ := smooth_small_point_push hU x hx
    exact ⟨ball x δ ∩ U,isOpen_ball.inter hU,⟨mem_ball_self hδ,hx⟩,
      inter_subset_right,fun y hy => hmove y hy.1⟩
  have hA : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hxU,h,hfix,hpx⟩
    obtain ⟨V,hV,hxV,hVU,hmove⟩ := hlocal x hxU
    apply Filter.mem_of_superset (hV.mem_nhds hxV)
    intro y hy
    obtain ⟨g,hgfix,hxy⟩ := hmove y hy
    refine ⟨hVU hy,h.trans g,?_,?_⟩
    · intro z hz
      change g (h z)=z
      exact (congrArg g (hfix hz)).trans (hgfix hz)
    · change g (h p)=y
      rw [hpx,hxy]
  have hB : IsOpen (U \ A) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨hxU,hxA⟩
    obtain ⟨V,hV,hxV,hVU,hmove⟩ := hlocal x hxU
    apply Filter.mem_of_superset (hV.mem_nhds hxV)
    intro y hy
    refine ⟨hVU hy,?_⟩
    rintro ⟨_,h,hfix,hpy⟩
    obtain ⟨g,hgfix,hxy⟩ := hmove y hy
    apply hxA
    refine ⟨hxU,h.trans g.symm,?_,?_⟩
    · intro z hz
      change g.symm (h z)=z
      exact (congrArg g.symm (hfix hz)).trans (hfixsymm hgfix hz)
    · change g.symm (h p)=x
      rw [hpy,←hxy,g.symm_apply_apply]
  have hpA : p∈A := ⟨hp,Diffeomorph.refl 𝓘(ℝ,Plane) Plane (⊤ : ℕ∞),
    (fun _ _ => rfl),rfl⟩
  have hUA : U⊆A := hc.subset_left_of_subset_union hA hB disjoint_sdiff_right
    (fun x hx => by
      by_cases h : x∈A
      · exact Or.inl h
      · exact Or.inr ⟨hx,h⟩)
    ⟨p,hp,hpA⟩
  exact (hUA hq).2

theorem smoothPointMoveTarget_holds : smoothPointMoveTarget := by
  intro F hF p q hp hq
  have hrank : 1<Module.rank ℝ Plane := by
    rw [←Module.finrank_eq_rank]
    norm_num [Plane]
  have hc := hF.countable.isPathConnected_compl_of_one_lt_rank hrank
  obtain ⟨h,hfix,hmap⟩ := smooth_point_push_in_open hF.isClosed.isOpen_compl
    hc.isConnected.isPreconnected hp hq
  exact ⟨h,by simpa using hfix,hmap⟩

end Poincare4D.SmoothDisjointSphereArcs

#print axioms Poincare4D.SmoothDisjointSphereArcs.smoothPointMoveTarget_holds
