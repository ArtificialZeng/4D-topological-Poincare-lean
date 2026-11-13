import PCSSmoothRegularity

noncomputable section
set_option autoImplicit false
open Set Metric Topology Filter
open scoped ContDiff
namespace Poincare4D.ParentCollarLead

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Inverse function theorem on an open set, with a single smooth inverse under injectivity. -/
theorem pcs_ift_on {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hinv : ∀ a ∈ U, (fderiv ℝ f a).IsInvertible) :
    (∀ V ⊆ U, IsOpen V → IsOpen (f '' V)) ∧
    (InjOn f U → ∃ Q : F → E, ContDiffOn ℝ ∞ Q (f '' U) ∧ ∀ q ∈ U, Q (f q) = q) := by
  have hcda : ∀ a ∈ U, ContDiffAt ℝ ∞ f a := fun a ha => hf.contDiffAt (hU.mem_nhds ha)
  have hstrict : ∀ a ∈ U, ∃ e : E ≃L[ℝ] F,
      HasStrictFDerivAt f (e : E →L[ℝ] F) a ∧ HasFDerivAt f (e : E →L[ℝ] F) a := by
    intro a ha
    obtain ⟨e,he⟩ := hinv a ha
    have hd := ((hcda a ha).differentiableAt (by simp)).hasFDerivAt
    rw [← he] at hd
    exact ⟨e,(hcda a ha).hasStrictFDerivAt' hd (by simp),hd⟩
  refine ⟨fun V hVU hV => ?_,fun hinj => ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨e,hs,-⟩ := hstrict a (hVU ha)
    rw [← hs.map_nhds_eq_of_equiv]
    exact Filter.image_mem_map (hV.mem_nhds ha)
  · refine ⟨Function.invFunOn f U,?_,fun q hq => hinj.leftInvOn_invFunOn hq⟩
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨e,hs,hd⟩ := hstrict a ha
    have hg := ContDiffAt.to_localInverse (hcda a ha) hd (by simp)
    have hev : Function.invFunOn f U =ᶠ[𝓝 (f a)] hs.localInverse f e a := by
      have hU' : ∀ᶠ y in 𝓝 (f a), hs.localInverse f e a y ∈ U := by
        have hh := hs.localInverse_continuousAt
        rw [ContinuousAt,hs.localInverse_apply_image] at hh
        exact hh (hU.mem_nhds ha)
      filter_upwards [hs.eventually_right_inverse,hU'] with y hy hyU
      conv_lhs => rw [← hy]
      exact hinj.leftInvOn_invFunOn hyU
    exact (hg.congr_of_eventuallyEq hev).contDiffWithinAt

/-- A globally smooth map with invertible derivative at a point has a smooth local inverse package. -/
theorem pcs_ift_local {f : E → F} (hf : ContDiff ℝ ∞ f) {a : E}
    (ha : (fderiv ℝ f a).IsInvertible) :
    ∃ U : Set E, IsOpen U ∧ a ∈ U ∧ ContDiffOn ℝ ∞ f U ∧ InjOn f U ∧ IsOpen (f '' U) ∧
      ∃ Q : F → E, ContDiffOn ℝ ∞ Q (f '' U) ∧ ∀ q ∈ U, Q (f q) = q := by
  let O : Set E := {x | (fderiv ℝ f x).IsInvertible}
  have hO : IsOpen O := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (hf.continuous_fderiv (by simp))
  have haO : a ∈ O := ha
  obtain ⟨e,he⟩ := ha
  have hd := (hf.differentiable (by simp) a).hasFDerivAt
  rw [← he] at hd
  let p := hf.contDiffAt.toOpenPartialHomeomorph f hd (by simp)
  let U := O ∩ p.source
  have hU : IsOpen U := hO.inter p.open_source
  have hinj : InjOn f U := p.injOn.mono inter_subset_right
  have hi := pcs_ift_on hU (hf.contDiffOn (s := U)) (fun x hx => hx.1)
  exact ⟨U,hU,⟨haO,hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp)⟩,
    hf.contDiffOn,hinj,hi.1 U (Subset.rfl) hU,hi.2 hinj⟩

end Poincare4D.ParentCollarLead
