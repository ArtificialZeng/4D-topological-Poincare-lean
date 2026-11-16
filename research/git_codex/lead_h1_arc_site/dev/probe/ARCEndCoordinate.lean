import ARCCutoff
noncomputable section
open Set Function Metric Filter
open scoped Topology ContDiff
set_option linter.unusedSectionVars false
namespace ARC
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A regular endpoint has a scalar coordinate with a smooth local inverse.
Smoothness is proved on one open neighbourhood, not merely at its centre. -/
theorem endpoint_coordinate {γ : ℝ → E} {q w : E} (hγ : ContDiff ℝ ∞ γ)
    (hγ1 : γ 1 = q) (hw : deriv γ 1 = w) (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ w = 1) :
    ∃ (η : ℝ → ℝ) (ε : ℝ), 0 < ε ∧
      ContDiffOn ℝ ∞ η (ball 0 ε) ∧ η 0 = 1 ∧ deriv η 0 = 1 ∧
      (∀ s ∈ ball 0 ε, ℓ (γ (η s) - q) = s) ∧
      (∀ᶠ t in 𝓝 (1:ℝ), η (ℓ (γ t - q)) = t) := by
  let f : ℝ → ℝ := fun t => ℓ (γ t - q)
  have hfs : ContDiff ℝ ∞ f := ℓ.contDiff.comp (hγ.sub contDiff_const)
  have hf0 : f 1 = 0 := by simp [f, hγ1]
  have hfd : HasDerivAt f 1 1 := by
    have hh := ℓ.hasFDerivAt.comp_hasDerivAt 1
      (((hγ.differentiable (by simp)) 1).hasDerivAt.sub_const q)
    rw [hw, hℓ] at hh
    convert hh using 1 <;> (ext t; rfl)
  have hfd' : HasFDerivAt f (ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ) 1 := by
    convert hfd.hasFDerivAt using 1 <;> (ext t; simp)
  let e := hfs.contDiffAt.toOpenPartialHomeomorph f hfd' (by simp)
  have hs : (1:ℝ) ∈ e.source := ContDiffAt.mem_toOpenPartialHomeomorph_source ..
  have ht : (0:ℝ) ∈ e.target := by
    simpa only [hf0] using (hfs.contDiffAt.image_mem_toOpenPartialHomeomorph_target hfd' (by simp))
  have he1 : e.symm 0 = 1 := by
    have hh := e.left_inv hs
    change e.symm (f 1) = 1 at hh
    simpa only [hf0] using hh
  have hreg : {t | deriv f t ≠ 0} ∈ 𝓝 (1:ℝ) := by
    have hn : ({0}ᶜ : Set ℝ) ∈ 𝓝 (deriv f 1) :=
      isClosed_singleton.isOpen_compl.mem_nhds (by rw [hfd.deriv]; norm_num)
    exact (hfs.continuous_deriv (by simp)).continuousAt.preimage_mem_nhds hn
  have hηreg : {s | deriv f (e.symm s) ≠ 0} ∈ 𝓝 (0:ℝ) := by
    have hh := (e.symm.continuousAt ht).preimage_mem_nhds (he1 ▸ hreg)
    exact hh
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds ht) hηreg)
  refine ⟨e.symm, ε, hε, ?_, he1, ?_, ?_, ?_⟩
  · intro s hsball
    have hsn := (hεsub hsball).2
    have hsd : HasDerivAt (e : ℝ → ℝ) (deriv f (e.symm s)) (e.symm s) :=
      ((hfs.differentiable (by simp)) (e.symm s)).hasDerivAt
    exact (e.contDiffAt_symm_deriv hsn (hεsub hsball).1 hsd hfs.contDiffAt).contDiffWithinAt
  · have hh : HasDerivAt (e : ℝ → ℝ) 1 (e.symm 0) := by rw [he1]; exact hfd
    simpa only [inv_one] using (e.hasDerivAt_symm ht one_ne_zero hh).deriv
  · intro s hsball
    exact e.right_inv (hεsub hsball).1
  · exact e.eventually_left_inverse hs
end ARC
