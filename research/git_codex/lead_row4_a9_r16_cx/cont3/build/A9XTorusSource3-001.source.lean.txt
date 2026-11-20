import A9XAngleAtlas3

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff

namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2

def inwardTorusParam (p : S1 × S1) : OpenPartialHomeomorph ℂ (S1 × S1) :=
  Complex.equivRealProdCLM.toHomeomorph.transOpenPartialHomeomorph
    ((torusAngle p.1).prod (torusAngle p.2))

theorem inwardTorusParam_source (p : S1 × S1) :
    (inwardTorusParam p).source = {z | z.re ∈ torusAngleInterval ∧ z.im ∈ torusAngleInterval} :=
  rfl

theorem inwardTorusParam_target (p : S1 × S1) :
    (inwardTorusParam p).target = (torusAngle p.1).target ×ˢ (torusAngle p.2).target := rfl

theorem inwardTorusParam_angle (p : S1 × S1) (z : ℂ) :
    inwardTorusParam p z = (torusAngle p.1 z.re,torusAngle p.2 z.im) :=
  rfl

theorem inwardTorusParam_eval (p : S1 × S1) (z : ℂ) :
    inwardTorusParam p z = ((show Circle from p.1) * Circle.exp z.re,(show Circle from p.2) * Circle.exp z.im) := rfl

theorem inwardTorusParam_center (p : S1 × S1) : p ∈ (inwardTorusParam p).target :=
  ⟨torusAngle_center _,torusAngle_center _⟩

theorem inwardTorusParam_symm_zero (p : S1 × S1) :
    (inwardTorusParam p).symm p = 0 := by
  rcases p with ⟨u,v⟩
  let p : S1 × S1 := (u,v)
  change (inwardTorusParam p).symm p = 0
  have h : (0 : ℂ) ∈ (inwardTorusParam p).source := by
    rw [inwardTorusParam_source]
    exact ⟨⟨by simpa using (by linarith [Real.pi_pos] : -(Real.pi / 2) < 0),
        by simpa using (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2)⟩,
      ⟨by simpa using (by linarith [Real.pi_pos] : -(Real.pi / 2) < 0),
        by simpa using (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2)⟩⟩
  have he := (inwardTorusParam p).left_inv h
  have hzero : inwardTorusParam p 0 = p := by
    rw [inwardTorusParam_angle]
    apply Prod.ext
    · change torusAngle u 0 = u
      exact torusAngle_zero u
    · change torusAngle v 0 = v
      exact torusAngle_zero v
  rw [hzero] at he
  exact he

private def overlap (p q : S1 × S1) : Set ℂ :=
  (inwardTorusParam p).source ∩ inwardTorusParam p ⁻¹' (inwardTorusParam q).target

private def transition (p q : S1 × S1) : ℂ → ℂ :=
  (inwardTorusParam q).symm ∘ inwardTorusParam p

private theorem transition_difference (p q : S1 × S1) {z w : ℂ}
    (hz : z ∈ overlap p q) (hw : w ∈ overlap p q) :
    transition p q z - z = transition p q w - w := by
  have hz₁ : z.re ∈ torusAngleInterval ∧ z.im ∈ torusAngleInterval := hz.1
  have hw₁ : w.re ∈ torusAngleInterval ∧ w.im ∈ torusAngleInterval := hw.1
  have hz₂ : torusAngle p.1 z.re ∈ (torusAngle q.1).target ∧
      torusAngle p.2 z.im ∈ (torusAngle q.2).target := hz.2
  have hw₂ : torusAngle p.1 w.re ∈ (torusAngle q.1).target ∧
      torusAngle p.2 w.im ∈ (torusAngle q.2).target := hw.2
  apply Complex.ext
  · change (torusAngle q.1).symm (torusAngle p.1 z.re) - z.re =
      (torusAngle q.1).symm (torusAngle p.1 w.re) - w.re
    exact torusAngle_transition p.1 q.1 hz₁.1 hw₁.1 hz₂.1 hw₂.1
  · change (torusAngle q.2).symm (torusAngle p.2 z.im) - z.im =
      (torusAngle q.2).symm (torusAngle p.2 w.im) - w.im
    exact torusAngle_transition p.2 q.2 hz₁.2 hw₁.2 hz₂.2 hw₂.2

private theorem transition_translation (p q : S1 × S1) {z : ℂ} (hz : z ∈ overlap p q) :
    transition p q =ᶠ[𝓝 z] (fun w => w + (transition p q z - z)) := by
  have ho : IsOpen (overlap p q) := ((inwardTorusParam p).trans (inwardTorusParam q).symm).open_source
  refine Filter.eventuallyEq_of_mem (ho.mem_nhds hz) ?_
  intro w hw
  have h := transition_difference p q hw hz
  change transition p q w = w + (transition p q z - z)
  rw [add_comm,← h,sub_add_cancel]

/-- The oriented charts of the actual product of circles. Every transition
has identity derivative on its open domain. -/
def inwardTorusSource : OrientedCharts ℂ (S1 × S1) where
  regular := univ
  open_regular := isOpen_univ
  chart p := (inwardTorusParam p).symm
  source_subset _ := subset_univ _
  mem_source p _ := inwardTorusParam_center p
  smooth_transition p q := by
    intro z hz
    have h := transition_translation p q hz
    exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq h).contDiffWithinAt
  positive_transition p q v hp hq := by
    have ht : (inwardTorusParam p).symm v ∈ overlap p q := by
      refine ⟨(inwardTorusParam p).map_target hp,?_⟩
      change inwardTorusParam p ((inwardTorusParam p).symm v) ∈ (inwardTorusParam q).target
      rwa [(inwardTorusParam p).right_inv hp]
    have he := transition_translation p q ht
    change 0 < (fderiv ℝ (transition p q) ((inwardTorusParam p).symm v)).toLinearMap.det
    let z := (inwardTorusParam p).symm v
    have hd : HasFDerivAt (fun w => w + (transition p q z - z))
        (ContinuousLinearMap.id ℝ ℂ) z := (hasFDerivAt_id z).add_const _
    rw [he.fderiv_eq,hd.fderiv]
    change 0 < (LinearMap.id : ℂ →ₗ[ℝ] ℂ).det
    simp

end Poincare4D.A9X
