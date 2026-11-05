import ComplexTwoOpenInverseTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualComplexTwoOpenInverse
open ManifoldRelativeImmersion

/-- Actual real-two normed inverse at arbitrary x. The derivative is invertible
on a genuine open neighborhood, so the inverse is smooth at EVERY target point.
The original open-domain source bound is retained by restriction. -/
theorem complexTwoOpenInverseTarget_holds : complexTwoOpenInverseTarget := by
  intro F V x hV hx hF hD
  obtain ⟨A,hA⟩ := hD
  have hf : ContDiffAt ℝ ∞ F x := (hF x hx).contDiffAt (hV.mem_nhds hx)
  have hd : HasFDerivAt F (A : ℂ →L[ℝ] ℂ) x := by
    rw [hA]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  have he : {z | ∃ B : ℂ ≃L[ℝ] ℂ, (B : ℂ →L[ℝ] ℂ)=fderiv ℝ F z} ∈ 𝓝 x := by
    have hn := A.nhds
    rw [hA] at hn
    exact (hf.continuousAt_fderiv (by simp)).preimage_mem_nhds hn
  obtain ⟨U,hU,ho,hUx⟩ := _root_.mem_nhds_iff.mp he
  let E := hf.toOpenPartialHomeomorph F hd (by simp)
  let R := E.restr (V∩U)
  have hR : x∈R.source := by
    change x∈E.source ∩ interior (V∩U)
    exact ⟨hf.mem_toOpenPartialHomeomorph_source hd (by simp),
      by rw [(hV.inter ho).interior_eq]; exact ⟨hx,hUx⟩⟩
  have hs : R.source⊆V∩U := fun z hz => interior_subset hz.2
  have hc : ContDiffOn ℝ ∞ (R : ℂ → ℂ) R.source :=
    hF.mono (fun z hz => (hs hz).1)
  have hi : ContDiffOn ℝ ∞ (R.symm : ℂ → ℂ) R.target := by
    intro z hz
    have hw := R.map_target hz
    obtain ⟨B,hB⟩ := hU (hs hw).2
    apply (R.contDiffAt_symm (f₀' := B) hz ?_ ?_).contDiffWithinAt
    · change HasFDerivAt F (B : ℂ →L[ℝ] ℂ) (R.symm z)
      rw [hB]
      exact (((hF _ (hs hw).1).contDiffAt (hV.mem_nhds (hs hw).1)).differentiableAt
        (by simp)).hasFDerivAt
    · exact (hc _ hw).contDiffAt (R.open_source.mem_nhds hw)
  let P : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞ := {
    toPartialEquiv := R.toPartialEquiv
    open_source := R.open_source
    open_target := R.open_target
    contMDiffOn_toFun := hc.contMDiffOn
    contMDiffOn_invFun := hi.contMDiffOn }
  exact ⟨P,hR,(fun z hz => (hs hz).1),fun _ => rfl⟩

#print axioms complexTwoOpenInverseTarget_holds
end Poincare4D.ActualComplexTwoOpenInverse
